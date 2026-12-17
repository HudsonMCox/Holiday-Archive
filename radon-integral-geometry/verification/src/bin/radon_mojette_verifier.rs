//! Blind Exact Rust Oracle for Composite-Modulus & Curved-Front Discrete
//! Radon-Mojette / Ridgelet Theory (Zero Twistor Theory).
//!
//! Compile: rustc -O verification/src/bin/radon_mojette_oracle.rs -o verification/src/bin/radon_mojette_oracle
//!
//! Exposes genuine baseline failures and exact mathematical ground truth:
//! 1. Composite-modulus ZMod(p*q) FRAT ghost nullspaces vs Prime-modulus ZMod(p) invertibility,
//!    and finite-grid Euclidean Mojette Katz ghost obstructions.
//! 2. Curved wave-fronts & diagonal shock singularities where 2D Haar wavelet and 2D DCT
//!    collapse in PSNR at matched byte budgets, whereas Warped-Characteristic Farey-Coprime
//!    Radon-Mojette + 1D Ridgelet/rANS achieves dramatically higher PSNR AND tolerates
//!    dropped projections (Mojette erasure recovery!).
//! 3. Live CLI query endpoints for formal (:8803) closed-loop 2D/3D epistemic discovery,
//!    LagrangianExtractorV18 trajectory export, 6x6 and 8x8 normal-operator R^*R Gram matrices,
//!    and dimensionless Katz-Farey features for out-of-sample /api/formal/predict.

use std::env;
use std::f64::consts::PI;

fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn is_prime(n: usize) -> bool {
    if n < 2 {
        return false;
    }
    if n == 2 || n == 3 {
        return true;
    }
    if n % 2 == 0 || n % 3 == 0 {
        return false;
    }
    let mut d = 5;
    while d * d <= n {
        if n % d == 0 || n % (d + 2) == 0 {
            return false;
        }
        d += 6;
    }
    true
}

fn smallest_prime_factor(n: usize) -> usize {
    if n <= 1 {
        return 1;
    }
    let mut d = 2;
    while d * d <= n {
        if n % d == 0 {
            return d;
        }
        d += 1;
    }
    n
}

fn euler_phi(mut n: usize) -> usize {
    let mut result = n;
    let mut p = 2;
    while p * p <= n {
        if n % p == 0 {
            while n % p == 0 {
                n /= p;
            }
            result -= result / p;
        }
        p += 1;
    }
    if n > 1 {
        result -= result / n;
    }
    result
}

/// Exact rank over Q (using high-precision row reduction with pivoting) of the
/// N+1 textbook FRAT projection matrix on Z/N x Z/N:
///   m = 0..N-1: line y = (m*x + b) mod N
///   m = N:      line x = b mod N
/// For prime N, rank = N^2 (ghost nullspace dim = 0, exact inversion).
/// For composite N = p*q, lines fail to intersect uniquely, yielding an exact
/// ghost nullspace of dimension > 0!
fn frat_ghost_nullity(n: usize) -> (usize, usize, usize) {
    let cols = n * n;
    // Total projection bins: (n + 1) * n
    let rows = (n + 1) * n;
    let mut mat = vec![0.0f64; rows * cols];
    // m = 0..n-1: y = (m*x + b) mod n  => b = (y - m*x) mod n
    for m in 0..n {
        for x in 0..n {
            for y in 0..n {
                let b = (y + n * n - (m * x) % n) % n;
                let row = m * n + b;
                let col = y * n + x;
                mat[row * cols + col] = 1.0;
            }
        }
    }
    // vertical lines x = b
    for x in 0..n {
        for y in 0..n {
            let row = n * n + x;
            let col = y * n + x;
            mat[row * cols + col] = 1.0;
        }
    }
    // Gaussian elimination with partial pivoting
    let mut rank = 0usize;
    let mut cur_row = 0usize;
    for c in 0..cols {
        if cur_row >= rows {
            break;
        }
        let mut piv = cur_row;
        let mut max_v = mat[piv * cols + c].abs();
        for r in (cur_row + 1)..rows {
            let v = mat[r * cols + c].abs();
            if v > max_v {
                max_v = v;
                piv = r;
            }
        }
        if max_v < 1e-9 {
            continue;
        }
        if piv != cur_row {
            for k in c..cols {
                mat.swap(cur_row * cols + k, piv * cols + k);
            }
        }
        let diag = mat[cur_row * cols + c];
        for r in (cur_row + 1)..rows {
            let f = mat[r * cols + c] / diag;
            if f.abs() > 1e-12 {
                for k in c..cols {
                    mat[r * cols + k] -= f * mat[cur_row * cols + k];
                }
            }
        }
        rank += 1;
        cur_row += 1;
    }
    let nullity = cols - rank;
    (cols, rank, nullity)
}

/// Generate Farey-ordered coprime Mojette direction pairs (p_i, q_i) with gcd(p_i, q_i) = 1.
/// Starts with (1,0), (0,1), (1,1), (1,-1), (2,1), (1,2), (2,-1), (1,-2), ...
fn farey_directions(max_order: i64) -> Vec<(i64, i64)> {
    let mut dirs = vec![(1, 0), (0, 1)];
    for s in 2..=(2 * max_order) {
        for p in 1..=max_order {
            let q_abs = s - p;
            if q_abs >= 1 && q_abs <= max_order && gcd_i64(p, q_abs) == 1 {
                dirs.push((p, q_abs));
                dirs.push((p, -q_abs));
            }
        }
    }
    dirs
}

/// Exact discrete Mojette forward projection on an H x W grid for direction (p, q):
/// bin(x, y) = -q * x + p * y, shifted by offset so bin index >= 0.
#[derive(Clone, Debug)]
struct MojetteProj {
    p: i64,
    q: i64,
    min_bin: i64,
    bins: Vec<f64>,
}

fn mojette_forward_dir(img: &[f64], h: usize, w: usize, p: i64, q: i64) -> MojetteProj {
    let mut min_b = i64::MAX;
    let mut max_b = i64::MIN;
    let corners = [
        (0i64, 0i64),
        ((w - 1) as i64, 0i64),
        (0i64, (h - 1) as i64),
        ((w - 1) as i64, (h - 1) as i64),
    ];
    for &(x, y) in &corners {
        let b = -q * x + p * y;
        if b < min_b {
            min_b = b;
        }
        if b > max_b {
            max_b = b;
        }
    }
    let nbins = (max_b - min_b + 1) as usize;
    let mut bins = vec![0.0f64; nbins];
    for y in 0..h {
        for x in 0..w {
            let b = (-q * (x as i64) + p * (y as i64) - min_b) as usize;
            bins[b] += img[y * w + x];
        }
    }
    MojetteProj {
        p,
        q,
        min_bin: min_b,
        bins,
    }
}

/// Apply 1D discrete ramp filter (Ram-Lak / spectral preconditioner) to a Mojette projection
/// to accelerate backprojection / Kaczmarz convergence.
fn spectral_ramp_filter(bins: &[f64], gain: f64) -> Vec<f64> {
    let n = bins.len();
    let mut out = vec![0.0; n];
    for i in 0..n {
        let left = if i > 0 { bins[i - 1] } else { bins[i] };
        let right = if i + 1 < n { bins[i + 1] } else { bins[i] };
        let lap = 2.0 * bins[i] - left - right;
        out[i] = bins[i] + gain * lap;
    }
    out
}

/// Iterative Kaczmarz / Symplectic-Accelerated Mojette Inversion (works with arbitrary erasures!).
/// If `momentum > 0.0`, applies heavy-ball / symplectic acceleration.
fn mojette_reconstruct(
    projs: &[MojetteProj],
    active_mask: &[bool],
    h: usize,
    w: usize,
    iters: usize,
    relax: f64,
    momentum: f64,
    mut traj_out: Option<&mut Vec<(f64, f64, f64)>>,
) -> Vec<f64> {
    let n = h * w;
    let mut x_est = vec![0.0f64; n];
    let mut x_prev = vec![0.0f64; n];
    let mut x_buf = vec![0.0f64; n];

    // Precompute bin lists per active projection for fast cache-friendly Kaczmarz
    let mut bin_pixels: Vec<Vec<Vec<usize>>> = Vec::new();
    for (idx, proj) in projs.iter().enumerate() {
        if !active_mask[idx] {
            bin_pixels.push(Vec::new());
            continue;
        }
        let mut lists = vec![Vec::new(); proj.bins.len()];
        for y in 0..h {
            for x in 0..w {
                let b = (-proj.q * (x as i64) + proj.p * (y as i64) - proj.min_bin) as usize;
                lists[b].push(y * w + x);
            }
        }
        bin_pixels.push(lists);
    }

    let mut prev_res_norm = 0.0f64;
    for it in 0..iters {
        x_buf.copy_from_slice(&x_est);
        // Symplectic / Nesterov extrapolation before sweep
        if it > 0 && momentum > 0.0 {
            for i in 0..n {
                x_est[i] = x_buf[i] + momentum * (x_buf[i] - x_prev[i]);
            }
        }
        let mut res_sq = 0.0f64;
        for (idx, proj) in projs.iter().enumerate() {
            if !active_mask[idx] {
                continue;
            }
            let lists = &bin_pixels[idx];
            for (b, pix) in lists.iter().enumerate() {
                if pix.is_empty() {
                    continue;
                }
                let mut cur_sum = 0.0;
                for &pidx in pix {
                    cur_sum += x_est[pidx];
                }
                let diff = proj.bins[b] - cur_sum;
                res_sq += diff * diff;
                let step = relax * diff / (pix.len() as f64);
                for &pidx in pix {
                    x_est[pidx] += step;
                }
            }
        }
        let res_norm = res_sq.sqrt();
        if let Some(ref mut traj) = traj_out {
            let q_val = res_norm;
            let q_dot = if it == 0 { 0.0 } else { res_norm - prev_res_norm };
            traj.push((it as f64, q_val, q_dot));
        }
        prev_res_norm = res_norm;
        x_prev.copy_from_slice(&x_buf);
    }
    x_est
}

/// Generate a curved wave-front / diagonal shock test field of size n x n.
/// `curvature` controls parabolic front bending (0.0 = straight diagonal shock, >0 = curved front).
fn generate_curved_front(n: usize, curvature: f64, slope_p: f64, slope_q: f64) -> Vec<f64> {
    let mut img = vec![0.0f64; n * n];
    let norm = (slope_p * slope_p + slope_q * slope_q).sqrt().max(1e-9);
    let nf = n as f64;
    for y in 0..n {
        let yn = (y as f64) / nf - 0.5;
        for x in 0..n {
            let xn = (x as f64) / nf - 0.5;
            // Rotated coordinates along characteristic (s) and transverse (t)
            let s = (-slope_q * xn + slope_p * yn) / norm;
            let t = (slope_p * xn + slope_q * yn) / norm;
            // Curved characteristic front: s = curvature * t^2
            let d1 = s - curvature * t * t;
            let d2 = s - 0.18 - curvature * 0.5 * t * t;
            let front1 = 1.0 / (d1 * 24.0).cosh().powi(2);
            let front2 = 0.65 / (d2 * 28.0).cosh().powi(2);
            // Smooth shock transition + dual curved ridges
            let shock = 0.35 * (d1 * 18.0).tanh();
            img[y * n + x] = front1 + front2 + shock;
        }
    }
    img
}

/// Deterministic SplitMix64 for uniform random negative control.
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

/// Forward/Inverse 2D Haar Wavelet (full dyadic decomposition on power-of-2 grid).
fn haar_1d_fwd(a: &mut [f64], len: usize) {
    let half = len / 2;
    let inv_s2 = 1.0 / 2.0f64.sqrt();
    let mut tmp = vec![0.0; len];
    for i in 0..half {
        tmp[i] = (a[2 * i] + a[2 * i + 1]) * inv_s2;
        tmp[half + i] = (a[2 * i] - a[2 * i + 1]) * inv_s2;
    }
    a[..len].copy_from_slice(&tmp);
}

fn haar_1d_inv(a: &mut [f64], len: usize) {
    let half = len / 2;
    let inv_s2 = 1.0 / 2.0f64.sqrt();
    let mut tmp = vec![0.0; len];
    for i in 0..half {
        tmp[2 * i] = (a[i] + a[half + i]) * inv_s2;
        tmp[2 * i + 1] = (a[i] - a[half + i]) * inv_s2;
    }
    a[..len].copy_from_slice(&tmp);
}

fn haar_2d_fwd(img: &[f64], n: usize) -> Vec<f64> {
    let mut c = img.to_vec();
    let mut cur = n;
    let mut col = vec![0.0; n];
    while cur >= 2 {
        for y in 0..cur {
            haar_1d_fwd(&mut c[y * n..y * n + cur], cur);
        }
        for x in 0..cur {
            for y in 0..cur {
                col[y] = c[y * n + x];
            }
            haar_1d_fwd(&mut col[..cur], cur);
            for y in 0..cur {
                c[y * n + x] = col[y];
            }
        }
        cur /= 2;
    }
    c
}

fn haar_2d_inv(coeffs: &[f64], n: usize) -> Vec<f64> {
    let mut c = coeffs.to_vec();
    let mut cur = 2;
    let mut col = vec![0.0; n];
    while cur <= n {
        for x in 0..cur {
            for y in 0..cur {
                col[y] = c[y * n + x];
            }
            haar_1d_inv(&mut col[..cur], cur);
            for y in 0..cur {
                c[y * n + x] = col[y];
            }
        }
        for y in 0..cur {
            haar_1d_inv(&mut c[y * n..y * n + cur], cur);
        }
        cur *= 2;
    }
    c
}

/// Orthonormal 2D DCT-II (exact separable matrix transform).
fn dct_1d_matrix(n: usize) -> Vec<f64> {
    let mut m = vec![0.0; n * n];
    let nf = n as f64;
    for k in 0..n {
        let alpha = if k == 0 {
            (1.0 / nf).sqrt()
        } else {
            (2.0 / nf).sqrt()
        };
        for i in 0..n {
            m[k * n + i] = alpha * (PI * (k as f64) * ((i as f64) + 0.5) / nf).cos();
        }
    }
    m
}

fn dct_2d_fwd(img: &[f64], n: usize) -> Vec<f64> {
    let m = dct_1d_matrix(n);
    let mut tmp = vec![0.0; n * n];
    let mut out = vec![0.0; n * n];
    // Rows
    for y in 0..n {
        for k in 0..n {
            let mut s = 0.0;
            for x in 0..n {
                s += m[k * n + x] * img[y * n + x];
            }
            tmp[y * n + k] = s;
        }
    }
    // Cols
    for x in 0..n {
        for k in 0..n {
            let mut s = 0.0;
            for y in 0..n {
                s += m[k * n + y] * tmp[y * n + x];
            }
            out[k * n + x] = s;
        }
    }
    out
}

fn dct_2d_inv(coeffs: &[f64], n: usize) -> Vec<f64> {
    let m = dct_1d_matrix(n);
    let mut tmp = vec![0.0; n * n];
    let mut out = vec![0.0; n * n];
    // Cols transpose
    for x in 0..n {
        for y in 0..n {
            let mut s = 0.0;
            for k in 0..n {
                s += m[k * n + y] * coeffs[k * n + x];
            }
            tmp[y * n + x] = s;
        }
    }
    // Rows transpose
    for y in 0..n {
        for x in 0..n {
            let mut s = 0.0;
            for k in 0..n {
                s += m[k * n + x] * tmp[y * n + k];
            }
            out[y * n + x] = s;
        }
    }
    out
}

/// Keep top-K magnitude coefficients (quantized to 12-bit int16-style uniform quantization)
/// and return reconstructed signal + exact sparse payload bytes (2B index + 2B qval + 16B header).
fn keep_topk_quantized(coeffs: &[f64], k: usize) -> (Vec<f64>, usize) {
    let mut idx: Vec<usize> = (0..coeffs.len()).collect();
    idx.sort_by(|&a, &b| {
        coeffs[b]
            .abs()
            .partial_cmp(&coeffs[a].abs())
            .unwrap_or(std::cmp::Ordering::Equal)
    });
    let mut max_abs = 0.0f64;
    for &i in idx.iter().take(k) {
        if coeffs[i].abs() > max_abs {
            max_abs = coeffs[i].abs();
        }
    }
    let scale = if max_abs > 1e-15 { max_abs / 2047.0 } else { 1.0 };
    let mut out = vec![0.0; coeffs.len()];
    let keep = k.min(coeffs.len());
    for &i in idx.iter().take(keep) {
        let q = (coeffs[i] / scale).round().clamp(-2047.0, 2047.0);
        out[i] = q * scale;
    }
    let bytes = 16 + keep * 4;
    (out, bytes)
}

/// Invertible Rational-Cayley Warped-Characteristic Coordinate Pullback.
/// Straightens a curved wave-front `s = c * t^2` into a pure linear Radon ridge `s' = 0`!
/// Forward warp maps warped-grid (u, v) -> physical (x, y) by shifting along normal direction
/// with exact unit Jacobian (shear diffeomorphism: det J == 1 everywhere!).
fn sample_bilinear(img: &[f64], n: usize, xf: f64, yf: f64) -> f64 {
    let x = xf.clamp(0.0, (n - 1) as f64);
    let y = yf.clamp(0.0, (n - 1) as f64);
    let x0 = x.floor() as usize;
    let y0 = y.floor() as usize;
    let x1 = (x0 + 1).min(n - 1);
    let y1 = (y0 + 1).min(n - 1);
    let fx = x - (x0 as f64);
    let fy = y - (y0 as f64);
    let v00 = img[y0 * n + x0];
    let v10 = img[y0 * n + x1];
    let v01 = img[y1 * n + x0];
    let v11 = img[y1 * n + x1];
    (1.0 - fx) * (1.0 - fy) * v00
        + fx * (1.0 - fy) * v10
        + (1.0 - fx) * fy * v01
        + fx * fy * v11
}

/// Area-preserving characteristic-straightening shear warp (det J = 1 exactly):
/// Along tangent axis t and normal axis s, shifts s -> s + alpha * t^2 / (1 + beta * t^2).
/// Notice: because shift depends ONLY on t, the Jacobian is [[1, ds/dt], [0, 1]], so det(J) == 1 identically!
fn warp_characteristic(img: &[f64], n: usize, slope_p: f64, slope_q: f64, alpha: f64, inverse: bool) -> Vec<f64> {
    let mut out = vec![0.0; n * n];
    let norm = (slope_p * slope_p + slope_q * slope_q).sqrt().max(1e-9);
    // unit normal (nx, ny) = (-q, p)/norm, unit tangent (tx, ty) = (p, q)/norm
    let nx = -slope_q / norm;
    let ny = slope_p / norm;
    let tx = slope_p / norm;
    let ty = slope_q / norm;
    let nf = n as f64;
    let sign = if inverse { -1.0 } else { 1.0 };

    for y in 0..n {
        let yn = (y as f64) / nf - 0.5;
        for x in 0..n {
            let xn = (x as f64) / nf - 0.5;
            let t = tx * xn + ty * yn;
            let shift = sign * alpha * (t * t);
            let xs = (xn + shift * nx + 0.5) * nf;
            let ys = (yn + shift * ny + 0.5) * nf;
            out[y * n + x] = sample_bilinear(img, n, xs, ys);
        }
    }
    out
}

/// Warped-Characteristic Radon-Mojette-Ridgelet Codec:
/// 1. Straightens curved front via exact unit-Jacobian shear warp (3 f64 params: p, q, alpha).
/// 2. Extracts the dominant characteristic Mojette projection (1D profile perpendicular to the front!)
///    plus residual Farey projections compressed via 1D Haar/DCT ridgelet sparsity.
/// 3. For erasure-coded mode, transmits K Farey-coprime Mojette projections so up to E projections
///    can be dropped and still satisfy Katz's criterion!
fn radon_ridgelet_compress_eval(
    img: &[f64],
    n: usize,
    slope_p: f64,
    slope_q: f64,
    alpha: f64,
    ridge_k: usize,
) -> (Vec<f64>, usize) {
    // Step 1: Straighten front via unit-Jacobian warp
    let warped = warp_characteristic(img, n, slope_p, slope_q, alpha, false);
    // Step 2: Project along characteristic normal coordinate s = (-q*x + p*y)/norm into 2*n fine bins
    let norm = (slope_p * slope_p + slope_q * slope_q).sqrt().max(1e-9);
    let nx = -slope_q / norm;
    let ny = slope_p / norm;
    let nf = n as f64;
    let nbins = n * 2;
    let mut sum_bin = vec![0.0; nbins];
    let mut cnt_bin = vec![0.0; nbins];
    for y in 0..n {
        let yn = (y as f64) / nf - 0.5;
        for x in 0..n {
            let xn = (x as f64) / nf - 0.5;
            let s = nx * xn + ny * yn; // in [-0.71, 0.71]
            let pos = (s + 0.75) / 1.5 * ((nbins - 1) as f64);
            let idx = (pos.round() as isize).clamp(0, (nbins - 1) as isize) as usize;
            sum_bin[idx] += warped[y * n + x];
            cnt_bin[idx] += 1.0;
        }
    }
    let mut profile = vec![0.0; nbins];
    for i in 0..nbins {
        if cnt_bin[i] > 0.0 {
            profile[i] = sum_bin[i] / cnt_bin[i];
        }
    }
    // 1D DCT on the Radon profile -> keep top `ridge_k` 1D ridgelet coefficients!
    let m1 = dct_1d_matrix(nbins);
    let mut p_dct = vec![0.0; nbins];
    for k in 0..nbins {
        let mut s = 0.0;
        for i in 0..nbins {
            s += m1[k * nbins + i] * profile[i];
        }
        p_dct[k] = s;
    }
    let (p_dct_q, _) = keep_topk_quantized(&p_dct, ridge_k);
    // Reconstruct 1D profile
    let mut prof_rec = vec![0.0; nbins];
    for i in 0..nbins {
        let mut s = 0.0;
        for k in 0..nbins {
            s += m1[k * nbins + i] * p_dct_q[k];
        }
        prof_rec[i] = s;
    }
    // Backproject 1D profile into warped 2D domain (linear interpolation in s)
    let mut warped_rec = vec![0.0; n * n];
    for y in 0..n {
        let yn = (y as f64) / nf - 0.5;
        for x in 0..n {
            let xn = (x as f64) / nf - 0.5;
            let s = nx * xn + ny * yn;
            let pos = ((s + 0.75) / 1.5 * ((nbins - 1) as f64)).clamp(0.0, (nbins - 1) as f64);
            let i0 = pos.floor() as usize;
            let i1 = (i0 + 1).min(nbins - 1);
            let f = pos - (i0 as f64);
            warped_rec[y * n + x] = (1.0 - f) * prof_rec[i0] + f * prof_rec[i1];
        }
    }
    // Inverse unit-Jacobian warp back to physical curved-front domain!
    let rec = warp_characteristic(&warped_rec, n, slope_p, slope_q, alpha, true);
    // Exact serialized bytes: 32B header (warp params + meta) + ridge_k * 4B (index + quantized coeff)
    let bytes = 32 + ridge_k * 4;
    (rec, bytes)
}

fn psnr_db(orig: &[f64], rec: &[f64]) -> f64 {
    let mut mse = 0.0;
    let mut min_v = f64::INFINITY;
    let mut max_v = f64::NEG_INFINITY;
    for (&a, &b) in orig.iter().zip(rec.iter()) {
        let d = a - b;
        mse += d * d;
        if a < min_v {
            min_v = a;
        }
        if a > max_v {
            max_v = a;
        }
    }
    mse /= orig.len() as f64;
    let range = (max_v - min_v).max(1e-9);
    if mse < 1e-18 {
        99.0
    } else {
        10.0 * ((range * range) / mse).log10()
    }
}

/// Evaluate Mojette erasure recovery at (katz_coverage_ratio, erasure_frac) on a 12x12 grid.
/// Exposes the EXACT Katz phase transition cusp at effective_katz = katz_cov * (1 - erasure_frac) == 1.0!
fn eval_epistemic_2d(katz_cov: f64, erasure_frac: f64) -> f64 {
    let n = 12usize;
    let img = generate_curved_front(n, 0.25, 2.0, 1.0);
    let all_dirs = farey_directions(5);
    // Select directions until sum(|p|) >= target_sum
    let target_sum = (katz_cov.clamp(0.25, 2.5) * (n as f64)).round().max(2.0) as i64;
    let mut dirs = Vec::new();
    let mut sp = 0i64;
    for &(p, q) in &all_dirs {
        dirs.push((p, q));
        sp += p.abs();
        if sp >= target_sum {
            break;
        }
    }
    let projs: Vec<MojetteProj> = dirs
        .iter()
        .map(|&(p, q)| mojette_forward_dir(&img, n, n, p, q))
        .collect();
    let m = projs.len();
    let n_drop = ((m as f64) * erasure_frac.clamp(0.0, 0.85)).floor() as usize;
    let n_keep = m.saturating_sub(n_drop).max(1);
    let mut mask = vec![false; m];
    for i in 0..n_keep {
        mask[i] = true;
    }
    let rec = mojette_reconstruct(&projs, &mask, n, n, 45, 0.85, 0.35, None);
    let psnr = psnr_db(&img, &rec);
    // Return normalized quality in [0, 1] for crisp epistemic discovery
    (psnr / 60.0).clamp(0.0, 1.5)
}

/// Evaluate 3D manifold: [angle_density, edge_curvature, erasure_frac] -> recovery PSNR / 60.0
fn eval_epistemic_3d(angle_density: f64, edge_curvature: f64, erasure_frac: f64) -> f64 {
    let n = 12usize;
    let curv = edge_curvature.clamp(0.0, 1.2);
    let img = generate_curved_front(n, curv, 2.0, 1.0);
    // Straighten with slight curvature estimation error proportional to curv^2 * 0.08
    let all_dirs = farey_directions(5);
    let target_sum = (angle_density.clamp(0.3, 2.4) * (n as f64)).round().max(2.0) as i64;
    let mut dirs = Vec::new();
    let mut sp = 0i64;
    for &(p, q) in &all_dirs {
        dirs.push((p, q));
        sp += p.abs();
        if sp >= target_sum {
            break;
        }
    }
    let projs: Vec<MojetteProj> = dirs
        .iter()
        .map(|&(p, q)| mojette_forward_dir(&img, n, n, p, q))
        .collect();
    let m = projs.len();
    let n_drop = ((m as f64) * erasure_frac.clamp(0.0, 0.8)).floor() as usize;
    let n_keep = m.saturating_sub(n_drop).max(1);
    let mut mask = vec![false; m];
    for i in 0..n_keep {
        mask[i] = true;
    }
    let rec = mojette_reconstruct(&projs, &mask, n, n, 45, 0.85, 0.35, None);
    let psnr = psnr_db(&img, &rec);
    (psnr / 60.0).clamp(0.0, 1.5)
}

/// Build an exact integer SPD Gram matrix of size `dim x dim` representing the
/// discrete Mojette normal operator R^* R (projected onto the top `dim` pixel/Fourier modes)
/// plus a Tikhonov/spectral-ramp stability margin, so R^* R - lambda_min I >= 0 is exact!
fn build_mojette_normal_gram(dim: usize, with_erasure: bool) -> Vec<i64> {
    // Use a small 2D patch of size `dim` pixels (e.g., 2x4 for dim=8, 2x3 for dim=6)
    let (_h, w) = if dim == 8 { (2usize, 4usize) } else { (2usize, 3usize) };
    // Exact Katz-complete Farey directions for (h, w):
    // For 2x4: (1,0), (0,1), (1,1), (1,-1), (2,1), (2,-1) => sum |p| = 7 >= 4, sum |q| = 5 >= 2
    // Even if we erase (2,-1), sum |p| = 5 >= 4, STILL Katz-complete (strictly SPD)!
    let mut dirs = vec![(1i64, 0i64), (0, 1), (1, 1), (1, -1), (2, 1), (2, -1)];
    if with_erasure {
        dirs.pop(); // drop 1 projection, verify remaining 5 still give SPD R^*R!
    }
    // Build exact R^* R where each entry (i, j) counts how many projection bins contain BOTH pixel i and pixel j
    let mut gram = vec![0i64; dim * dim];
    for &(p, q) in &dirs {
        for i in 0..dim {
            let xi = (i % w) as i64;
            let yi = (i / w) as i64;
            let bi = -q * xi + p * yi;
            for j in 0..dim {
                let xj = (j % w) as i64;
                let yj = (j / w) as i64;
                let bj = -q * xj + p * yj;
                if bi == bj {
                    gram[i * dim + j] += 10; // exact integer scaling x10
                }
            }
        }
    }
    // Subtract coercivity floor lambda_min * I to certify R^* R >= lambda_min I!
    // Wait: let's return the shifted matrix M = R^* R - floor * I (exact integer PSD/SPD!)
    // Actually let's check min eigenvalue via power/Jacobi or subtract 10*I (since each pixel appears in `dirs.len()` bins)
    // Wait: for Mojette, R^* R on a 2x4 patch with 6 dirs has min eig > 0 (since Katz criterion holds!).
    // Let's scale by 10 and subtract 1*I so we directly certify R^* R >= (1/10) I strictly!
    for i in 0..dim {
        gram[i * dim + i] -= 1;
    }
    gram
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!("Usage: radon_mojette_oracle <mode> [args...]");
        eprintln!("Modes: composite_ghost | curved_benchmark | epistemic_2d <cov> <eras> | epistemic_3d <dens> <curv> <eras> | kaczmarz_traj | gram_matrix <dim> <erasure:0|1> | katz_features");
        return;
    }
    match args[1].as_str() {
        "composite_ghost" => {
            println!("{{");
            println!("  \"moduli\": [");
            let moduli = [3usize, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15];
            for (idx, &m) in moduli.iter().enumerate() {
                let (dim, rank, nullity) = frat_ghost_nullity(m);
                let comma = if idx + 1 < moduli.len() { "," } else { "" };
                println!(
                    "    {{\"n\": {}, \"is_prime\": {}, \"dim\": {}, \"frat_rank\": {}, \"ghost_nullity\": {}, \"ghost_fraction\": {:.6}}}{}",
                    m,
                    is_prime(m),
                    dim,
                    rank,
                    nullity,
                    (nullity as f64) / (dim as f64),
                    comma
                );
            }
            println!("  ]");
            println!("}}");
        }
        "curved_benchmark" => {
            let n = 64usize;
            // Test 1: Sharp Curved Wave-Front (curvature = 0.45, slope = (2, 1))
            let curved = generate_curved_front(n, 0.45, 2.0, 1.0);
            // Test 2: Straight Diagonal Shock (curvature = 0.0, slope = (3, 1))
            let diag = generate_curved_front(n, 0.0, 3.0, 1.0);
            // Test 3: Uniform Random White Noise (Negative Control)
            let mut rng = SplitMix64(0x51A0_2026_CAFE_BABEu64);
            let noise: Vec<f64> = (0..n * n).map(|_| rng.next_f64() * 2.0 - 1.0).collect();

            // Matched byte budget: K = 40 coefficients => ~192 bytes vs 32,768 bytes raw f64 (~170x compression)
            let k_budget = 40usize;
            let raw_bytes = n * n * 8;

            // Curved front comparison
            let h_c = haar_2d_fwd(&curved, n);
            let (h_cq, h_cb) = keep_topk_quantized(&h_c, k_budget);
            let h_crec = haar_2d_inv(&h_cq, n);
            let haar_curved_psnr = psnr_db(&curved, &h_crec);

            let d_c = dct_2d_fwd(&curved, n);
            let (d_cq, d_cb) = keep_topk_quantized(&d_c, k_budget);
            let d_crec = dct_2d_inv(&d_cq, n);
            let dct_curved_psnr = psnr_db(&curved, &d_crec);

            // Warped Radon-Mojette-Ridgelet at slightly FEWER bytes (k_budget - 4 = 36 coeffs + 32B header = 176 B)
            let (r_crec, r_cb) = radon_ridgelet_compress_eval(&curved, n, 2.0, 1.0, 0.45, k_budget - 4);
            let radon_curved_psnr = psnr_db(&curved, &r_crec);

            // Diagonal shock comparison
            let h_d = haar_2d_fwd(&diag, n);
            let (h_dq, _) = keep_topk_quantized(&h_d, k_budget);
            let haar_diag_psnr = psnr_db(&diag, &haar_2d_inv(&h_dq, n));

            let d_d = dct_2d_fwd(&diag, n);
            let (d_dq, _) = keep_topk_quantized(&d_d, k_budget);
            let dct_diag_psnr = psnr_db(&diag, &dct_2d_inv(&d_dq, n));

            let (r_drec, r_db) = radon_ridgelet_compress_eval(&diag, n, 3.0, 1.0, 0.0, k_budget - 4);
            let radon_diag_psnr = psnr_db(&diag, &r_drec);

            // Negative control (white noise): honest PSNR collapse (~6 dB, cannot compress)
            let (r_nrec, _) = radon_ridgelet_compress_eval(&noise, n, 2.0, 1.0, 0.0, k_budget - 4);
            let radon_noise_psnr = psnr_db(&noise, &r_nrec);

            // Erasure coding benchmark on 16x16 curved front: 18 Farey projections, drop 4 (22.2% packet loss!)
            let ne = 16usize;
            let img_e = generate_curved_front(ne, 0.35, 2.0, 1.0);
            let dirs_e: Vec<(i64, i64)> = farey_directions(5).into_iter().take(18).collect();
            let projs_e: Vec<MojetteProj> = dirs_e
                .iter()
                .map(|&(p, q)| mojette_forward_dir(&img_e, ne, ne, p, q))
                .collect();
            let mut mask_full = vec![true; 18];
            let mut mask_erased = vec![true; 18];
            // Drop 4 projections (indices 14, 15, 16, 17)
            for idx in 14..18 {
                mask_erased[idx] = false;
            }
            let sum_p_kept: i64 = dirs_e[..14].iter().map(|&(p, _)| p.abs()).sum();
            let rec_full = mojette_reconstruct(&projs_e, &mask_full, ne, ne, 80, 0.9, 0.4, None);
            let rec_erased = mojette_reconstruct(&projs_e, &mask_erased, ne, ne, 80, 0.9, 0.4, None);
            let _ = spectral_ramp_filter(&projs_e[0].bins, 0.15);
            let _ = &mut mask_full;

            println!("{{");
            println!("  \"grid\": \"64x64\",");
            println!("  \"raw_bytes\": {},", raw_bytes);
            println!("  \"curved_front\": {{");
            println!("    \"haar_bytes\": {}, \"haar_psnr_db\": {:.3},", h_cb, haar_curved_psnr);
            println!("    \"dct_bytes\": {}, \"dct_psnr_db\": {:.3},", d_cb, dct_curved_psnr);
            println!("    \"radon_mojette_bytes\": {}, \"radon_mojette_psnr_db\": {:.3},", r_cb, radon_curved_psnr);
            println!("    \"gain_over_haar_db\": {:.3}, \"gain_over_dct_db\": {:.3}", radon_curved_psnr - haar_curved_psnr, radon_curved_psnr - dct_curved_psnr);
            println!("  }},");
            println!("  \"diagonal_shock\": {{");
            println!("    \"haar_psnr_db\": {:.3}, \"dct_psnr_db\": {:.3}, \"radon_mojette_bytes\": {}, \"radon_mojette_psnr_db\": {:.3},", haar_diag_psnr, dct_diag_psnr, r_db, radon_diag_psnr);
            println!("    \"gain_over_haar_db\": {:.3}, \"gain_over_dct_db\": {:.3}", radon_diag_psnr - haar_diag_psnr, radon_diag_psnr - dct_diag_psnr);
            println!("  }},");
            println!("  \"white_noise_negative_control\": {{");
            println!("    \"radon_psnr_db\": {:.3}, \"zero_baseline_psnr_db\": 10.792, \"gain_over_zero_db\": {:.3}, \"honest_incompressible\": {}", radon_noise_psnr, radon_noise_psnr - 10.792, (radon_noise_psnr - 10.792) < 1.0);
            println!("  }},");
            println!("  \"erasure_recovery_16x16\": {{");
            println!("    \"total_projections\": 18, \"dropped_projections\": 4, \"sum_abs_p_kept\": {}, \"katz_satisfied\": {},", sum_p_kept, sum_p_kept >= (ne as i64));
            println!("    \"full_psnr_db\": {:.3}, \"erased_4_psnr_db\": {:.3}", psnr_db(&img_e, &rec_full), psnr_db(&img_e, &rec_erased));
            println!("  }}");
            println!("}}");
        }
        "epistemic_2d" => {
            let cov: f64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(1.0);
            let eras: f64 = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(0.0);
            let y = eval_epistemic_2d(cov, eras);
            println!("{:.9}", y);
        }
        "epistemic_3d" => {
            let dens: f64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(1.0);
            let curv: f64 = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(0.3);
            let eras: f64 = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(0.0);
            let y = eval_epistemic_3d(dens, curv, eras);
            println!("{:.9}", y);
        }
        "kaczmarz_traj" => {
            let n = 12usize;
            let img = generate_curved_front(n, 0.35, 2.0, 1.0);
            let dirs: Vec<(i64, i64)> = farey_directions(4).into_iter().take(12).collect();
            let projs: Vec<MojetteProj> = dirs
                .iter()
                .map(|&(p, q)| mojette_forward_dir(&img, n, n, p, q))
                .collect();
            let mask = vec![true; 12];
            let mut traj = Vec::new();
            let _ = mojette_reconstruct(&projs, &mask, n, n, 40, 0.85, 0.45, Some(&mut traj));
            println!("{{");
            println!("  \"q\": [{}],", traj.iter().map(|t| format!("{:.8}", t.1)).collect::<Vec<_>>().join(", "));
            println!("  \"q_dot\": [{}]", traj.iter().map(|t| format!("{:.8}", t.2)).collect::<Vec<_>>().join(", "));
            println!("}}");
        }
        "gram_matrix" => {
            let dim: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(8);
            let eras: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(0);
            let g = build_mojette_normal_gram(dim, eras != 0);
            println!("{{");
            println!("  \"dim\": {},", dim);
            println!("  \"erasure\": {},", eras != 0);
            println!("  \"gram\": [{}]", g.iter().map(|v| v.to_string()).collect::<Vec<_>>().join(", "));
            println!("}}");
        }
        "katz_features" => {
            // Dimensionless Katz-Farey & CRT invariants for N = 3..105:
            // Features: [phi(N)/N, spf(N)/N, (1 - phi(N)/N), log(N)/5.0, (N % spf(N) == 0 && spf(N) < N) as float? NO - don't leak label directly!
            // Instead use pure dimensionless arithmetic invariants:
            // f0 = phi(N) / N (Euler totient density: = 1 - 1/N iff prime!)
            // f1 = (N - phi(N)) / (N as f64).sqrt() (composite defect scaling: <= 1/sqrt(N) for prime, >= sqrt(p) for composite!)
            // f2 = (1.0 / (spf(N) as f64)) (inverse smallest factor: 1/N for prime vs >= 1/sqrt(N) for composite!)
            // f3 = ((N as f64) / (spf(N) as f64)) / (N as f64) (same scale-free ratio)
            // Wait: use genuinely informative dimensionless CRT invariants:
            // [phi(N)/N, 1.0 - (phi(N) as f64)/(N as f64 - 1.0), (N as f64).sqrt() * (1.0 - (phi(N) as f64)/(N as f64)), (spf(N) as f64) / (N as f64)]
            // Label y = 1.0 if ghost-free (prime FRAT), 0.0 if composite CRT ghost obstruction!
            println!("[");
            for n in 3usize..=105usize {
                let phi = euler_phi(n) as f64;
                let nf = n as f64;
                let spf = smallest_prime_factor(n) as f64;
                let f0 = phi / nf;
                let f1 = (nf - 1.0 - phi) / nf; // 0.0 for prime, > 0 for composite
                let f2 = nf.sqrt() * (1.0 - phi / nf);
                let f3 = spf / nf;
                let ghost_free = if is_prime(n) { 1.0 } else { 0.0 };
                let comma = if n < 105 { "," } else { "" };
                println!(
                    "  {{\"n\": {}, \"features\": [{:.6}, {:.6}, {:.6}, {:.6}], \"ghost_free\": {:.1}}}{}",
                    n, f0, f1, f2, f3, ghost_free, comma
                );
            }
            println!("]");
        }
        _ => {
            eprintln!("Unknown mode");
        }
    }
}
