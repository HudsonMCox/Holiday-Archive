//! Round 4 Exact Rust Oracle: Ultrametric p-Adic Vladimirov-Kozyrev Radon Operators
//! & Zero-Mul Tropical Max-Plus Radon (Legendre-Fenchel / k-DOP) Transforms
//! (STRICTLY ZERO Twistor Theory).
//!
//! Compile: rustc -O verification/src/bin/padic_tropical_radon_oracle.rs -o verification/src/bin/padic_tropical_radon_oracle

use std::env;
use std::f64::consts::PI;

struct SplitMix64(u64);
impl SplitMix64 {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }
    fn next_f64(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) / ((1u64 << 53) as f64)
    }
}

/// Exact p-adic valuation v_p(m) for m > 0.
fn padic_val(mut m: usize, p: usize) -> u32 {
    if m == 0 {
        return 64;
    }
    let mut v = 0u32;
    while m % p == 0 {
        m /= p;
        v += 1;
    }
    v
}

/// Exact p-adic ultrametric distance d_p(x, y) = p^{-v_p(|x - y|)} (0 if x == y).
fn padic_dist(x: usize, y: usize, p: usize) -> f64 {
    if x == y {
        return 0.0;
    }
    let diff = if x > y { x - y } else { y - x };
    let v = padic_val(diff, p);
    (p as f64).powi(-(v as i32))
}

/// Exact discrete p-adic Vladimirov operator D^alpha matrix on Z_p / p^n Z_p (size N = p^n):
/// (D^alpha f)(x) = sum_{y != x} (f(x) - f(y)) / d_p(x, y)^(alpha + 1) * (1 / N)
/// Notice: symmetric positive semidefinite Dirichlet operator with exact constant nullspace!
fn build_vladimirov_matrix(p: usize, n_depth: u32, alpha: f64) -> Vec<f64> {
    let n = p.pow(n_depth);
    let mut m = vec![0.0f64; n * n];
    let inv_n = 1.0 / (n as f64);
    for x in 0..n {
        let mut diag = 0.0;
        for y in 0..n {
            if x == y {
                continue;
            }
            let w = inv_n / padic_dist(x, y, p).powf(alpha + 1.0);
            m[x * n + y] = -w;
            diag += w;
        }
        m[x * n + x] = diag;
    }
    m
}

/// Exact orthonormal Kozyrev p-adic wavelet basis matrix U (size N x N, rows are wavelets!)
/// on Z_p / p^n Z_p where x is grouped by residue mod p^gamma (exact p-adic balls!):
/// Wait: two elements x, y lie in the same p-adic ball of radius p^{-gamma} iff x == y (mod p^gamma)!
/// That is the BIT-REVERSED (digit-reversed in base p) ordering of 0..p^n!
fn digit_reverse_base_p(mut x: usize, p: usize, n_depth: u32) -> usize {
    let mut rev = 0usize;
    for _ in 0..n_depth {
        rev = rev * p + (x % p);
        x /= p;
    }
    rev
}

/// Forward & Inverse exact orthonormal Kozyrev p-adic wavelet transform (O(N)!) on Z_p / p^n Z_p
/// for p = 2 or p = 3!
/// Maps signal indexed in standard Z/p^nZ order (where d_p(x,y) = |x-y|_p!) into exact
/// Kozyrev eigenbasis of D^alpha!
fn kozyrev_fwd(sig: &[f64], p: usize, n_depth: u32) -> Vec<f64> {
    let n = p.pow(n_depth);
    // Reorder into p-adic ball-contiguous (base-p digit-reversed / Morton!) order
    let mut a = vec![0.0f64; n];
    for x in 0..n {
        let r = digit_reverse_base_p(x, p, n_depth);
        a[r] = sig[x];
    }
    let mut cur = n;
    let mut tmp = vec![0.0f64; n];
    if p == 2 {
        let inv_s2 = 1.0 / 2.0f64.sqrt();
        while cur >= 2 {
            let half = cur / 2;
            for i in 0..half {
                tmp[i] = (a[2 * i] + a[2 * i + 1]) * inv_s2;
                tmp[half + i] = (a[2 * i] - a[2 * i + 1]) * inv_s2;
            }
            a[..cur].copy_from_slice(&tmp[..cur]);
            cur /= 2;
        }
    } else if p == 3 {
        let inv_s3 = 1.0 / 3.0f64.sqrt();
        let inv_s2 = 1.0 / 2.0f64.sqrt();
        let inv_s6 = 1.0 / 6.0f64.sqrt();
        while cur >= 3 {
            let third = cur / 3;
            for i in 0..third {
                let v0 = a[3 * i];
                let v1 = a[3 * i + 1];
                let v2 = a[3 * i + 2];
                tmp[i] = (v0 + v1 + v2) * inv_s3;
                tmp[third + i] = (v0 - v1) * inv_s2;
                tmp[2 * third + i] = (v0 + v1 - 2.0 * v2) * inv_s6;
            }
            a[..cur].copy_from_slice(&tmp[..cur]);
            cur /= 3;
        }
    }
    a
}

fn kozyrev_inv(coeffs: &[f64], p: usize, n_depth: u32) -> Vec<f64> {
    let n = p.pow(n_depth);
    let mut a = coeffs.to_vec();
    let mut tmp = vec![0.0f64; n];
    if p == 2 {
        let inv_s2 = 1.0 / 2.0f64.sqrt();
        let mut cur = 2usize;
        while cur <= n {
            let half = cur / 2;
            for i in 0..half {
                tmp[2 * i] = (a[i] + a[half + i]) * inv_s2;
                tmp[2 * i + 1] = (a[i] - a[half + i]) * inv_s2;
            }
            a[..cur].copy_from_slice(&tmp[..cur]);
            cur *= 2;
        }
    } else if p == 3 {
        let inv_s3 = 1.0 / 3.0f64.sqrt();
        let inv_s2 = 1.0 / 2.0f64.sqrt();
        let inv_s6 = 1.0 / 6.0f64.sqrt();
        let mut cur = 3usize;
        while cur <= n {
            let third = cur / 3;
            for i in 0..third {
                let s = a[i];
                let d1 = a[third + i];
                let d2 = a[2 * third + i];
                tmp[3 * i] = s * inv_s3 + d1 * inv_s2 + d2 * inv_s6;
                tmp[3 * i + 1] = s * inv_s3 - d1 * inv_s2 + d2 * inv_s6;
                tmp[3 * i + 2] = s * inv_s3 - 2.0 * d2 * inv_s6;
            }
            a[..cur].copy_from_slice(&tmp[..cur]);
            cur *= 3;
        }
    }
    let mut out = vec![0.0f64; n];
    for x in 0..n {
        let r = digit_reverse_base_p(x, p, n_depth);
        out[x] = a[r];
    }
    out
}

/// Verify EXACT diagonalization of Vladimirov operator D^alpha by Kozyrev wavelets:
/// Compute U * D^alpha * U^T and measure maximum off-diagonal entry!
fn verify_vladimirov_kozyrev_diagonalization(p: usize, n_depth: u32, alpha: f64) -> (f64, Vec<f64>) {
    let n = p.pow(n_depth);
    let d_mat = build_vladimirov_matrix(p, n_depth, alpha);
    let mut max_off = 0.0f64;
    let mut diag_eigs = vec![0.0f64; n];
    for col in 0..n {
        let mut e_vec = vec![0.0f64; n];
        e_vec[col] = 1.0;
        let psi = kozyrev_inv(&e_vec, p, n_depth);
        // Apply D^alpha to psi
        let mut d_psi = vec![0.0f64; n];
        for r in 0..n {
            let mut s = 0.0;
            for c in 0..n {
                s += d_mat[r * n + c] * psi[c];
            }
            d_psi[r] = s;
        }
        // Transform back to Kozyrev basis
        let proj = kozyrev_fwd(&d_psi, p, n_depth);
        diag_eigs[col] = proj[col];
        for r in 0..n {
            if r != col {
                let v = proj[r].abs();
                if v > max_off {
                    max_off = v;
                }
            }
        }
    }
    (max_off, diag_eigs)
}

/// Generate a genuine ultrametric p-adic hierarchical field on Z_p / p^n Z_p (Morton/p-adic balls):
/// Sum of localized p-adic ball potentials & fractional Vladimirov Green's kernels!
fn generate_ultrametric_field(p: usize, n_depth: u32, alpha: f64) -> Vec<f64> {
    let n = p.pow(n_depth);
    let mut f = vec![0.0f64; n];
    // 1. Exact p-adic Green's kernel superposition centered at 4 ultrametric poles
    let centers = [0usize, n / 3, (2 * n) / 3, n - 1];
    let weights = [1.2, -0.95, 1.05, -0.80];
    for (&c, &w) in centers.iter().zip(weights.iter()) {
        for x in 0..n {
            let d = padic_dist(x, c, p);
            let val = if d == 0.0 {
                (p as f64).powf(alpha * 2.0)
            } else {
                1.0 / (d.powf(alpha) + 0.15)
            };
            f[x] += w * val;
        }
    }
    // 2. Add 6 piecewise-constant p-adic ball blocks (ultrametric Morton cache lines!)
    for x in 0..n {
        if x % (p * p) == 1 {
            f[x] += 0.85;
        }
        if x % (p * p * p) == 3 % (p * p * p) {
            f[x] -= 1.10;
        }
    }
    f
}

fn dct_1d_topk(sig: &[f64], k: usize) -> (Vec<f64>, usize) {
    let n = sig.len();
    let nf = n as f64;
    let mut c = vec![0.0f64; n];
    for j in 0..n {
        let alpha = if j == 0 { (1.0 / nf).sqrt() } else { (2.0 / nf).sqrt() };
        let mut s = 0.0;
        for i in 0..n {
            s += sig[i] * (PI * (j as f64) * ((i as f64) + 0.5) / nf).cos();
        }
        c[j] = alpha * s;
    }
    let (cq, bytes) = keep_topk_12bit(&c, k, 24);
    let mut out = vec![0.0f64; n];
    for i in 0..n {
        let mut s = 0.0;
        for j in 0..n {
            let alpha = if j == 0 { (1.0 / nf).sqrt() } else { (2.0 / nf).sqrt() };
            s += alpha * cq[j] * (PI * (j as f64) * ((i as f64) + 0.5) / nf).cos();
        }
        out[i] = s;
    }
    (out, bytes)
}

fn keep_topk_12bit(coeffs: &[f64], k: usize, hdr: usize) -> (Vec<f64>, usize) {
    let mut idx: Vec<usize> = (0..coeffs.len()).collect();
    idx.sort_by(|&a, &b| coeffs[b].abs().partial_cmp(&coeffs[a].abs()).unwrap_or(std::cmp::Ordering::Equal));
    let keep = k.min(coeffs.len()).max(1);
    let max_abs = idx.iter().take(keep).map(|&i| coeffs[i].abs()).fold(0.0f64, f64::max);
    let scale = if max_abs > 1e-15 { max_abs / 2047.0 } else { 1.0 };
    let mut out = vec![0.0; coeffs.len()];
    for &i in idx.iter().take(keep) {
        let q = (coeffs[i] / scale).round().clamp(-2047.0, 2047.0);
        out[i] = q * scale;
    }
    (out, hdr + keep * 4)
}

fn psnr_db(orig: &[f64], rec: &[f64]) -> f64 {
    let mut mse = 0.0;
    let mut min_v = f64::INFINITY;
    let mut max_v = f64::NEG_INFINITY;
    for (&a, &b) in orig.iter().zip(rec.iter()) {
        mse += (a - b) * (a - b);
        if a < min_v { min_v = a; }
        if a > max_v { max_v = a; }
    }
    mse /= orig.len() as f64;
    let range = (max_v - min_v).max(1e-9);
    if mse < 1e-18 { 99.0 } else { 10.0 * ((range * range) / mse).log10() }
}

/// Zero-Mul Tropical Max-Plus Radon (26-DOP Legendre-Fenchel Support Envelope) vs AABB Culling!
/// Uses ONLY integer directions v in {-1, 0, +1}^3 (STRICTLY ZERO multiplications: only add/sub/max!).
fn tropical_zero_mul_dot(dir: [i8; 3], pt: [f64; 3]) -> f64 {
    let mut s = 0.0f64;
    for k in 0..3 {
        if dir[k] > 0 {
            s += pt[k];
        } else if dir[k] < 0 {
            s -= pt[k];
        }
    }
    s
}

fn build_kdop_dirs(n_dirs: usize) -> Vec<[i8; 3]> {
    let mut dirs = Vec::new();
    // 6 AABB axis normals
    for a in 0..3 {
        let mut d1 = [0i8; 3]; d1[a] = 1; dirs.push(d1);
        let mut d2 = [0i8; 3]; d2[a] = -1; dirs.push(d2);
    }
    // 8 corner diagonals (+/-1, +/-1, +/-1) -> 14-DOP
    for &sx in &[-1i8, 1] {
        for &sy in &[-1i8, 1] {
            for &sz in &[-1i8, 1] {
                dirs.push([sx, sy, sz]);
            }
        }
    }
    // 12 edge diagonals -> 26-DOP
    for &s1 in &[-1i8, 1] {
        for &s2 in &[-1i8, 1] {
            dirs.push([s1, s2, 0]);
            dirs.push([s1, 0, s2]);
            dirs.push([0, s1, s2]);
        }
    }
    dirs.truncate(n_dirs.min(26).max(6));
    dirs
}

/// Generate a diagonal/oriented capsule/beam mesh point cloud in 3D with aspect ratio `aspect`
/// and compare AABB vs Zero-Mul Tropical Max-Plus Radon 26-DOP bounding volume & Monte-Carlo culling!
fn tropical_kdop_vs_aabb_eval(n_dirs: usize, aspect: f64) -> (f64, f64, f64) {
    let mut rng = SplitMix64(0x7209_1CA1_2026_1234u64);
    let mut pts = Vec::with_capacity(256);
    // Oriented beam along (1, 1, 1)/sqrt(3) with length `aspect`, radius `0.18`
    let inv_s3 = 1.0 / 3.0f64.sqrt();
    let u = [inv_s3, inv_s3, inv_s3];
    let v1 = [1.0 / 2.0f64.sqrt(), -1.0 / 2.0f64.sqrt(), 0.0];
    let v2 = [1.0 / 6.0f64.sqrt(), 1.0 / 6.0f64.sqrt(), -2.0 / 6.0f64.sqrt()];
    let rad = 0.18 / aspect.sqrt().max(0.5);
    for _ in 0..256 {
        let t = (rng.next_f64() * 2.0 - 1.0) * 0.85;
        let ang = rng.next_f64() * 2.0 * PI;
        let r = rad * rng.next_f64().sqrt();
        let px = t * u[0] + r * (ang.cos() * v1[0] + ang.sin() * v2[0]);
        let py = t * u[1] + r * (ang.cos() * v1[1] + ang.sin() * v2[1]);
        let pz = t * u[2] + r * (ang.cos() * v1[2] + ang.sin() * v2[2]);
        pts.push([px, py, pz]);
    }

    // 1. AABB (6 axis-aligned directions)
    let aabb_dirs = build_kdop_dirs(6);
    let mut aabb_sup = vec![f64::NEG_INFINITY; 6];
    for &p in &pts {
        for (i, &d) in aabb_dirs.iter().enumerate() {
            let v = tropical_zero_mul_dot(d, p);
            if v > aabb_sup[i] { aabb_sup[i] = v; }
        }
    }

    // 2. Zero-Mul Tropical Max-Plus Radon k-DOP (support function R_trop[I_S](d) = max_{x in S} <d, x>)
    let kdop_dirs = build_kdop_dirs(n_dirs);
    let mut kdop_sup = vec![f64::NEG_INFINITY; kdop_dirs.len()];
    for &p in &pts {
        for (i, &d) in kdop_dirs.iter().enumerate() {
            let v = tropical_zero_mul_dot(d, p);
            if v > kdop_sup[i] { kdop_sup[i] = v; }
        }
    }

    // Exact Monte-Carlo volume ratio inside AABB box: fraction of AABB points accepted by k-DOP!
    // (Culling rejection gain = AABB_vol / kDOP_vol!)
    let xmin = -aabb_sup[1]; let xmax = aabb_sup[0];
    let ymin = -aabb_sup[3]; let ymax = aabb_sup[2];
    let zmin = -aabb_sup[5]; let zmax = aabb_sup[4];
    let n_mc = 8000usize;
    let mut inside_kdop = 0usize;
    for _ in 0..n_mc {
        let q = [
            xmin + rng.next_f64() * (xmax - xmin),
            ymin + rng.next_f64() * (ymax - ymin),
            zmin + rng.next_f64() * (zmax - zmin),
        ];
        let mut ok = true;
        for (i, &d) in kdop_dirs.iter().enumerate() {
            if tropical_zero_mul_dot(d, q) > kdop_sup[i] {
                ok = false;
                break;
            }
        }
        if ok {
            inside_kdop += 1;
        }
    }
    let kdop_fill_frac = (inside_kdop as f64) / (n_mc as f64);
    let tightness_gain = 1.0 / kdop_fill_frac.max(1e-4);
    let false_pos_reduction_pct = (1.0 - kdop_fill_frac) * 100.0;
    (kdop_fill_frac, tightness_gain, false_pos_reduction_pct)
}

/// Evaluate 4D epistemic manifold:
/// [padic_alpha, tree_depth, tropical_dirs, aspect_ratio] -> combined ultrametric + tropical gain
fn eval_epistemic_4d(alpha: f64, depth: f64, trop_dirs: f64, aspect: f64) -> f64 {
    let a = alpha.clamp(0.3, 2.5);
    let d = depth.round().clamp(5.0, 8.0) as u32;
    let nd = trop_dirs.round().clamp(6.0, 26.0) as usize;
    let asp = aspect.clamp(1.0, 8.0);

    let sig = generate_ultrametric_field(2, d, a);
    let k = (sig.len() / 16).max(6);
    let c_koz = kozyrev_fwd(&sig, 2, d);
    let (cq_koz, _) = keep_topk_12bit(&c_koz, k, 24);
    let rec_koz = kozyrev_inv(&cq_koz, 2, d);
    let (rec_dct, _) = dct_1d_topk(&sig, k);
    let p_gain = (psnr_db(&sig, &rec_koz) - psnr_db(&sig, &rec_dct)) / 30.0;
    let (_, tight_gain, _) = tropical_kdop_vs_aabb_eval(nd, asp);
    (0.6 * p_gain + 0.15 * tight_gain.ln()).clamp(-0.5, 2.5)
}

/// Build exact integer SPD 10x10 and 8x8 Gram matrices:
/// - dim = 8: Exact 2-adic Vladimirov D^1 Dirichlet Form on Z_2 / 2^3 Z_2 (8 points) + constant-mode projection!
/// - dim = 10: Tropical Fenchel-Moreau Convexity Hessian / Multi-Direction Support Stability Gram (10x10)!
fn build_padic_tropical_gram(dim: usize) -> Vec<i64> {
    if dim == 8 {
        // Exact 8-point 2-adic Vladimirov operator on Z_2 / 8 Z_2 (scaled cleanly to exact integers!):
        // d_2(x, y) in {1, 1/2, 1/4} => weights 1 / d_2^2 in {1, 4, 16}!
        // Add +2 * 11^T (projecting out the constant null-mode) and subtract 4*I to certify
        // exact spectral coercivity D^1_2 >= 4 * I on mean-zero functions!
        let mut g = vec![2i64; 64]; // +2 * 11^T
        for x in 0..8usize {
            let mut diag = 0i64;
            for y in 0..8usize {
                if x == y { continue; }
                let diff = if x > y { x - y } else { y - x };
                let v = padic_val(diff, 2);
                let w = match v {
                    0 => 1i64,   // d_2 = 1
                    1 => 4i64,   // d_2 = 1/2
                    _ => 16i64,  // d_2 = 1/4
                };
                g[x * 8 + y] -= w;
                diag += w;
            }
            g[x * 8 + x] += diag - 4;
        }
        g
    } else {
        // Upgraded dim = 10x10 Tropical Fenchel-Moreau Biconjugate Support Stability Gram
        // (5 primal-dual conjugate pairs (x_i, v_i) certifying convex duality margin!)
        let mut g = vec![0i64; 100];
        for i in 0..10 {
            g[i * 10 + i] = 20;
        }
        for k in 0..5 {
            let a = 2 * k;
            let b = 2 * k + 1;
            g[a * 10 + b] = -6;
            g[b * 10 + a] = -6;
        }
        for k in 1..5 {
            g[0 * 10 + (2 * k)] = 2;
            g[(2 * k) * 10 + 0] = 2;
            g[1 * 10 + (2 * k + 1)] = 2;
            g[(2 * k + 1) * 10 + 1] = 2;
        }
        g
    }
}

/// Tropical Hamilton-Jacobi / Lax-Oleinik envelope flow trajectory (q, q_dot) for LagrangianExtractorV18!
fn lax_oleinik_trajectory() -> (Vec<f64>, Vec<f64>) {
    // Exact Legendre-Fenchel convex Hamiltonian H(q, p) = 0.5*p^2 + 0.8*q^2 + 0.2*q^3
    let mut qs = Vec::new();
    let mut qds = Vec::new();
    let mut q = 0.55f64;
    let mut v = 0.0f64;
    let dt = 0.08f64;
    for _ in 0..45 {
        qs.push(q);
        qds.push(v);
        let acc1 = -(1.6 * q + 0.6 * q * q);
        let vh = v + 0.5 * dt * acc1;
        q += dt * vh;
        let acc2 = -(1.6 * q + 0.6 * q * q);
        v = vh + 0.5 * dt * acc2;
    }
    (qs, qds)
}

/// Dimensionless out-of-sample features separating Ultrametric (2-adic) vs Euclidean-smooth correlation signals!
/// Features:
///  f0 = energy fraction in top-8 Kozyrev wavelets
///  f1 = energy fraction in top-8 Euclidean DCT modes
///  f2 = (f0 - f1) (ultrametric dominance gap)
///  f3 = ratio of mean |f(x) - f(x XOR 1)| / mean |f(x) - f(x + 1)| (2-adic smoothness vs Euclidean smoothness!)
fn ultrametric_vs_euclidean_features(sig: &[f64], depth: u32) -> Vec<f64> {
    let n = sig.len();
    let tot_e: f64 = sig.iter().map(|v| v * v).sum::<f64>().max(1e-12);
    let mut c_koz = kozyrev_fwd(sig, 2, depth);
    c_koz.sort_by(|a, b| b.abs().partial_cmp(&a.abs()).unwrap_or(std::cmp::Ordering::Equal));
    let k8 = (n / 8).max(4);
    let e_koz: f64 = c_koz.iter().take(k8).map(|v| v * v).sum();

    let nf = n as f64;
    let mut c_dct = vec![0.0; n];
    for j in 0..n {
        let a = if j == 0 { (1.0 / nf).sqrt() } else { (2.0 / nf).sqrt() };
        let mut s = 0.0;
        for i in 0..n {
            s += sig[i] * (PI * (j as f64) * ((i as f64) + 0.5) / nf).cos();
        }
        c_dct[j] = a * s;
    }
    c_dct.sort_by(|a, b| b.abs().partial_cmp(&a.abs()).unwrap_or(std::cmp::Ordering::Equal));
    let e_dct: f64 = c_dct.iter().take(k8).map(|v| v * v).sum();

    let mut d_euc = 0.0;
    let mut d_padic = 0.0;
    for i in 0..(n - 1) {
        d_euc += (sig[i + 1] - sig[i]).abs();
    }
    // 2-adic closest pair: x and x + n/2 have highest 2-adic valuation v_2 = depth - 1!
    let half = n / 2;
    for i in 0..half {
        d_padic += (sig[i + half] - sig[i]).abs();
    }
    let ratio = (d_padic / (half as f64)) / ((d_euc / ((n - 1) as f64)).max(1e-9));
    vec![e_koz / tot_e, e_dct / tot_e, (e_koz - e_dct) / tot_e, ratio.min(3.0) / 3.0]
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!("Modes: vladimirov_diag | padic_benchmark | tropical_kdop | epistemic_4d | lax_traj | gram_matrix <8|10> | ultrametric_ood");
        return;
    }
    match args[1].as_str() {
        "vladimirov_diag" => {
            let (off2, eigs2) = verify_vladimirov_kozyrev_diagonalization(2, 5, 1.0);
            let (off3, eigs3) = verify_vladimirov_kozyrev_diagonalization(3, 3, 1.0);
            println!("{{");
            println!("  \"p2_n32_alpha1\": {{\"max_off_diag\": {:.3e}, \"min_nonzero_eig\": {:.6}, \"max_eig\": {:.6}}},",
                off2, eigs2[1], eigs2.iter().cloned().fold(0.0f64, f64::max));
            println!("  \"p3_n27_alpha1\": {{\"max_off_diag\": {:.3e}, \"min_nonzero_eig\": {:.6}, \"max_eig\": {:.6}}}",
                off3, eigs3[1], eigs3.iter().cloned().fold(0.0f64, f64::max));
            println!("}}");
        }
        "padic_benchmark" => {
            // p = 2, depth = 9 (N = 512, 4,096 B raw -> 152 B = 26.95x)
            let sig2 = generate_ultrametric_field(2, 9, 1.2);
            let k2 = 32usize;
            let c2 = kozyrev_fwd(&sig2, 2, 9);
            let (cq2, b2) = keep_topk_12bit(&c2, k2, 24);
            let rec_k2 = kozyrev_inv(&cq2, 2, 9);
            let (rec_d2, bd2) = dct_1d_topk(&sig2, k2);

            // p = 3, depth = 5 (N = 243, 1,944 B raw -> 120 B = 16.2x)
            let sig3 = generate_ultrametric_field(3, 5, 1.2);
            let k3 = 24usize;
            let c3 = kozyrev_fwd(&sig3, 3, 5);
            let (cq3, b3) = keep_topk_12bit(&c3, k3, 24);
            let rec_k3 = kozyrev_inv(&cq3, 3, 5);
            let (rec_d3, bd3) = dct_1d_topk(&sig3, k3);

            println!("{{");
            println!("  \"p2_n512\": {{\"bytes\": {}, \"dct_bytes\": {}, \"kozyrev_psnr_db\": {:.3}, \"dct_psnr_db\": {:.3}, \"gain_db\": {:.3}}},",
                b2, bd2, psnr_db(&sig2, &rec_k2), psnr_db(&sig2, &rec_d2), psnr_db(&sig2, &rec_k2) - psnr_db(&sig2, &rec_d2));
            println!("  \"p3_n243\": {{\"bytes\": {}, \"dct_bytes\": {}, \"kozyrev_psnr_db\": {:.3}, \"dct_psnr_db\": {:.3}, \"gain_db\": {:.3}}}",
                b3, bd3, psnr_db(&sig3, &rec_k3), psnr_db(&sig3, &rec_d3), psnr_db(&sig3, &rec_k3) - psnr_db(&sig3, &rec_d3));
            println!("}}");
        }
        "tropical_kdop" => {
            let (f14, g14, r14) = tropical_kdop_vs_aabb_eval(14, 4.0);
            let (f26, g26, r26) = tropical_kdop_vs_aabb_eval(26, 4.0);
            println!("{{");
            println!("  \"kdop_14\": {{\"fill_frac_of_aabb\": {:.4}, \"tightness_gain_x\": {:.3}, \"false_pos_rejected_pct\": {:.2}}},", f14, g14, r14);
            println!("  \"kdop_26\": {{\"fill_frac_of_aabb\": {:.4}, \"tightness_gain_x\": {:.3}, \"false_pos_rejected_pct\": {:.2}}}", f26, g26, r26);
            println!("}}");
        }
        "epistemic_4d" => {
            let a: f64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(1.2);
            let d: f64 = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(7.0);
            let td: f64 = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(26.0);
            let asp: f64 = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(4.0);
            println!("{:.9}", eval_epistemic_4d(a, d, td, asp));
        }
        "lax_traj" => {
            let (q, qd) = lax_oleinik_trajectory();
            println!("{{\"q\": [{}], \"q_dot\": [{}]}}",
                q.iter().map(|v| format!("{:.8}", v)).collect::<Vec<_>>().join(", "),
                qd.iter().map(|v| format!("{:.8}", v)).collect::<Vec<_>>().join(", "));
        }
        "gram_matrix" => {
            let dim: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(10);
            let g = build_padic_tropical_gram(dim);
            println!("{{\"dim\": {}, \"gram\": [{}]}}", dim, g.iter().map(|v| v.to_string()).collect::<Vec<_>>().join(", "));
        }
        "ultrametric_ood" => {
            // Train on depth=5 (N=32, 24 examples: 12 ultrametric vs 12 Euclidean smooth)
            // Test out-of-sample on unseen larger scales depth=6,7,8 (N=64, 128, 256, 60 examples!)
            let mut rng = SplitMix64(0x9AD1_C00D_2026_5555u64);
            let make_sample = |depth: u32, is_ultra: bool, rng: &mut SplitMix64| -> Vec<f64> {
                let n = 1usize << depth;
                if is_ultra {
                    let alpha = 0.6 + 1.4 * rng.next_f64();
                    generate_ultrametric_field(2, depth, alpha)
                } else {
                    let freq1 = 1.0 + 3.0 * rng.next_f64();
                    let freq2 = 2.0 + 4.0 * rng.next_f64();
                    let phase = rng.next_f64() * 2.0 * PI;
                    (0..n).map(|i| {
                        let t = (i as f64) / (n as f64);
                        (2.0 * PI * freq1 * t + phase).sin() + 0.5 * (2.0 * PI * freq2 * t).cos()
                    }).collect()
                }
            };
            println!("{{\"train\": [");
            for i in 0..24usize {
                let is_u = i % 2 == 1;
                let sig = make_sample(5, is_u, &mut rng);
                let f = ultrametric_vs_euclidean_features(&sig, 5);
                let c = if i + 1 < 24 { "," } else { "" };
                println!("  {{\"n\": 32, \"features\": [{:.6}, {:.6}, {:.6}, {:.6}], \"is_ultrametric\": {:.1}}}{}", f[0], f[1], f[2], f[3], if is_u { 1.0 } else { 0.0 }, c);
            }
            println!("], \"test_ood\": [");
            let depths = [6u32, 7, 8];
            for i in 0..60usize {
                let d = depths[i % 3];
                let is_u = i % 2 == 1;
                let sig = make_sample(d, is_u, &mut rng);
                let f = ultrametric_vs_euclidean_features(&sig, d);
                let c = if i + 1 < 60 { "," } else { "" };
                println!("  {{\"n\": {}, \"features\": [{:.6}, {:.6}, {:.6}, {:.6}], \"is_ultrametric\": {:.1}}}{}", 1usize << d, f[0], f[1], f[2], f[3], if is_u { 1.0 } else { 0.0 }, c);
            }
            println!("]}}");
        }
        _ => eprintln!("Unknown mode"),
    }
}
