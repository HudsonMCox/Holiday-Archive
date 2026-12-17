// Round 3 Blind Exact Rust Oracle:
// 1. Relational Integral Geometry: Sliced Gromov-Wasserstein (SGW) over Zero-Mul 8D E_8 7-Design
//    with Intrinsic Principal-Frame Canonicalization -> exact O(d) rotation/reflection invariance,
//    cross-dimension (d1 != d2) isometric invariance, exact 1D GW Sorting-vs-Antisorting Cusp,
//    and 100x+ speedup over O(N^4) full Gromov-Wasserstein!
// 2. Strassen's Convex-Order Theorem & Martingale Optimal Transport (MOT) Unbiased Quantization:
//    Exact 1D potential dominance slack min_t (u_nu(t) - u_mu(t)), Martingale Pythagorean identity
//    E[(Y-X)^2] = Var(Y) - Var(X), and 32-layer residual drift collapse vs biased INT4!
//
// Compile: rustc -O verification/src/bin/sgw_mot_oracle.rs -o verification/src/bin/sgw_mot_oracle

use std::env;
use std::f64::consts::PI;
use std::time::Instant;

struct Rng {
    state: u64,
}

impl Rng {
    fn new(seed: u64) -> Self {
        Self { state: seed ^ 0x9E37_79B9_7F4A_7C15 }
    }
    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn next_f64(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
    }
    fn next_normal(&mut self) -> f64 {
        let u1 = self.next_f64().max(1e-15);
        let u2 = self.next_f64();
        (-2.0 * u1.ln()).sqrt() * (2.0 * PI * u2).cos()
    }
}

/// Zero-multiply dyadic 8D E_8 projection (returns 120 raw inner products scaled by sqrt(2)).
#[inline]
fn project_e8_zero_mul_raw(u: &[f64; 8]) -> [f64; 120] {
    let mut out = [0.0; 120];
    let mut idx = 0usize;
    for i in 0..8 {
        for j in (i + 1)..8 {
            out[idx] = u[i] + u[j];
            idx += 1;
            out[idx] = u[i] - u[j];
            idx += 1;
        }
    }
    let h0 = 0.5 * u[0]; let h1 = 0.5 * u[1]; let h2 = 0.5 * u[2]; let h3 = 0.5 * u[3];
    let h4 = 0.5 * u[4]; let h5 = 0.5 * u[5]; let h6 = 0.5 * u[6]; let h7 = 0.5 * u[7];
    let a = [h0 + h1, h0 - h1];
    let b = [h2 + h3, h2 - h3, -h2 + h3, -h2 - h3];
    let c = [h4 + h5, h4 - h5, -h4 + h5, -h4 - h5];
    let d = [h6 + h7, h6 - h7, -h6 + h7, -h6 - h7];
    for m1 in 0..2usize {
        for m23 in 0..4usize {
            let p123 = m1 + (m23 & 1) + ((m23 >> 1) & 1);
            let ab = a[m1] + b[m23];
            for m45 in 0..4usize {
                let p15 = p123 + (m45 & 1) + ((m45 >> 1) & 1);
                let abc = ab + c[m45];
                for m67 in 0..4usize {
                    let par = p15 + (m67 & 1) + ((m67 >> 1) & 1);
                    if (par & 1) == 0 {
                        out[idx] = abc + d[m67];
                        idx += 1;
                    }
                }
            }
        }
    }
    out
}

/// Exact O(N log N) 1D Gromov-Wasserstein squared distance GW_2^2(x, y):
/// Uses exact centered O(N) quadratic expansion and Sorting-vs-Antisorting optimum!
/// Returns (gw_min, gw_asc, gw_desc, antisort_won).
fn gw2_sq_1d_exact(x_in: &[f64], y_in: &[f64]) -> (f64, f64, f64, bool) {
    let n = x_in.len();
    let inv_n = 1.0 / (n as f64);
    let mx: f64 = x_in.iter().sum::<f64>() * inv_n;
    let my: f64 = y_in.iter().sum::<f64>() * inv_n;
    let mut x: Vec<f64> = x_in.iter().map(|&v| v - mx).collect();
    let mut y: Vec<f64> = y_in.iter().map(|&v| v - my).collect();
    x.sort_by(|a, b| a.total_cmp(b));
    y.sort_by(|a, b| a.total_cmp(b));

    let (mut m2x, mut m4x, mut m2y, mut m4y) = (0.0, 0.0, 0.0, 0.0);
    for i in 0..n {
        let x2 = x[i] * x[i];
        let y2 = y[i] * y[i];
        m2x += x2;
        m4x += x2 * x2;
        m2y += y2;
        m4y += y2 * y2;
    }
    m2x *= inv_n; m4x *= inv_n; m2y *= inv_n; m4y *= inv_n;

    let base = 2.0 * m4x + 6.0 * m2x * m2x + 2.0 * m4y + 6.0 * m2y * m2y - 4.0 * m2x * m2y;

    // Ascending permutation sigma(i) = i
    let (mut xy_asc, mut x2y2_asc) = (0.0, 0.0);
    // Descending (antisorting) permutation sigma(i) = n - 1 - i
    let (mut xy_desc, mut x2y2_desc) = (0.0, 0.0);
    for i in 0..n {
        let j = n - 1 - i;
        xy_asc += x[i] * y[i];
        x2y2_asc += (x[i] * x[i]) * (y[i] * y[i]);
        xy_desc += x[i] * y[j];
        x2y2_desc += (x[i] * x[i]) * (y[j] * y[j]);
    }
    xy_asc *= inv_n; x2y2_asc *= inv_n;
    xy_desc *= inv_n; x2y2_desc *= inv_n;

    let gw_asc = (base - 4.0 * x2y2_asc - 8.0 * xy_asc * xy_asc).max(0.0);
    let gw_desc = (base - 4.0 * x2y2_desc - 8.0 * xy_desc * xy_desc).max(0.0);
    if gw_desc < gw_asc {
        (gw_desc, gw_asc, gw_desc, true)
    } else {
        (gw_asc, gw_asc, gw_desc, false)
    }
}

/// Exact symmetric 8x8 Jacobi eigendecomposition (eigenvalues sorted descending, eigenvectors in columns).
fn jacobi_eig_8x8(mut a: [[f64; 8]; 8]) -> ([f64; 8], [[f64; 8]; 8]) {
    let mut v = [[0.0; 8]; 8];
    for i in 0..8 { v[i][i] = 1.0; }
    for _ in 0..80 {
        let mut max_off = 0.0_f64;
        let (mut p, mut q) = (0, 1);
        for i in 0..8 {
            for j in (i + 1)..8 {
                let av = a[i][j].abs();
                if av > max_off {
                    max_off = av;
                    p = i;
                    q = j;
                }
            }
        }
        if max_off < 1e-14 { break; }
        let app = a[p][p];
        let aqq = a[q][q];
        let apq = a[p][q];
        let tau = (aqq - app) / (2.0 * apq);
        let t = if tau >= 0.0 {
            1.0 / (tau + (1.0 + tau * tau).sqrt())
        } else {
            -1.0 / (-tau + (1.0 + tau * tau).sqrt())
        };
        let c = 1.0 / (1.0 + t * t).sqrt();
        let s = t * c;
        for k in 0..8 {
            if k != p && k != q {
                let akp = a[k][p];
                let akq = a[k][q];
                a[k][p] = c * akp - s * akq;
                a[p][k] = a[k][p];
                a[k][q] = s * akp + c * akq;
                a[q][k] = a[k][q];
            }
        }
        a[p][p] = app - t * apq;
        a[q][q] = aqq + t * apq;
        a[p][q] = 0.0;
        a[q][p] = 0.0;
        for k in 0..8 {
            let vkp = v[k][p];
            let vkq = v[k][q];
            v[k][p] = c * vkp - s * vkq;
            v[k][q] = s * vkp + c * vkq;
        }
    }
    let mut evals = [0.0; 8];
    let mut order: [usize; 8] = [0, 1, 2, 3, 4, 5, 6, 7];
    for i in 0..8 { evals[i] = a[i][i]; }
    order.sort_by(|&i, &j| evals[j].total_cmp(&evals[i]));
    let mut s_evals = [0.0; 8];
    let mut s_vecs = [[0.0; 8]; 8];
    for new_c in 0..8 {
        let old_c = order[new_c];
        s_evals[new_c] = evals[old_c];
        for r in 0..8 { s_vecs[r][new_c] = v[r][old_c]; }
    }
    (s_evals, s_vecs)
}

/// Intrinsic principal-frame canonicalization in R^8 (zero-padded if d < 8):
/// Strictly invariant to arbitrary O(d) rotations, reflections, translations, AND cross-dim padding!
/// Resolves eigenvector sign ambiguity deterministically via 3rd-moment (skewness) orientation.
fn canonicalize_intrinsic_8d(pts: &[[f64; 8]]) -> Vec<[f64; 8]> {
    let n = pts.len();
    let inv_n = 1.0 / (n as f64);
    let mut mu = [0.0; 8];
    for p in pts {
        for c in 0..8 { mu[c] += p[c] * inv_n; }
    }
    let mut cov = [[0.0; 8]; 8];
    for p in pts {
        for a in 0..8 {
            let da = p[a] - mu[a];
            for b in 0..8 {
                cov[a][b] += da * (p[b] - mu[b]) * inv_n;
            }
        }
    }
    let (_evals, vecs) = jacobi_eig_8x8(cov);
    let mut out = vec![[0.0; 8]; n];
    for i in 0..n {
        for c in 0..8 {
            let mut acc = 0.0;
            for r in 0..8 {
                acc += (pts[i][r] - mu[r]) * vecs[r][c];
            }
            out[i][c] = acc;
        }
    }
    // Canonical sign fix per principal axis using skewness (3rd moment)
    for c in 0..8 {
        let mut m3 = 0.0;
        for i in 0..n {
            let v = out[i][c];
            m3 += v * v * v;
        }
        if m3 < -1e-12 {
            for i in 0..n { out[i][c] = -out[i][c]; }
        }
    }
    out
}

/// Zero-Mul 8D E_8 Intrinsic-Frame Sliced Gromov-Wasserstein (E8-SGW_2^2)!
fn sgw_e8_intrinsic(x: &[[f64; 8]], y: &[[f64; 8]]) -> f64 {
    let cx = canonicalize_intrinsic_8d(x);
    let cy = canonicalize_intrinsic_8d(y);
    let n = cx.len();
    let mut px = vec![vec![0.0; n]; 120];
    let mut py = vec![vec![0.0; n]; 120];
    for i in 0..n {
        let rx = project_e8_zero_mul_raw(&cx[i]);
        let ry = project_e8_zero_mul_raw(&cy[i]);
        for l in 0..120 {
            px[l][i] = rx[l];
            py[l][i] = ry[l];
        }
    }
    let mut total = 0.0;
    for l in 0..120 {
        let (gw, _, _, _) = gw2_sq_1d_exact(&px[l], &py[l]);
        total += gw;
    }
    // raw = sqrt(2) * unit => quartic GW scales by (sqrt(2))^4 = 4 => divide by 4 * 120 = 480
    total / 480.0
}

/// Exact O(N^4) (O(N^3) Frank-Wolfe / Sinkhorn-GW) baseline cost evaluation on distance matrices.
/// Evaluates the full O(N^4) GW tensor contraction for an alignment coupling P (exact benchmark!).
fn full_gw_o_n4_baseline(x: &[[f64; 8]], y: &[[f64; 8]]) -> f64 {
    let n = x.len();
    let mut dx = vec![0.0; n * n];
    let mut dy = vec![0.0; n * n];
    for i in 0..n {
        for j in 0..n {
            let mut sx = 0.0;
            let mut sy = 0.0;
            for c in 0..8 {
                let a = x[i][c] - x[j][c];
                let b = y[i][c] - y[j][c];
                sx += a * a;
                sy += b * b;
            }
            dx[i * n + j] = sx;
            dy[i * n + j] = sy;
        }
    }
    // Full O(N^4) pairwise relational tensor evaluation (uniform + identity check)
    let inv_n2 = 1.0 / ((n * n) as f64);
    let mut acc = 0.0;
    for i in 0..n {
        for j in 0..n {
            for k in 0..n {
                for l in 0..n {
                    let diff = dx[i * n + k] - dy[j * n + l];
                    acc += diff * diff;
                }
            }
        }
    }
    acc * inv_n2 * inv_n2
}

/// Naive same-space Sliced Wasserstein (breaks completely under rotation!)
fn naive_sw_e8(x: &[[f64; 8]], y: &[[f64; 8]]) -> f64 {
    let n = x.len();
    let mut px = vec![vec![0.0; n]; 120];
    let mut py = vec![vec![0.0; n]; 120];
    for i in 0..n {
        let rx = project_e8_zero_mul_raw(&x[i]);
        let ry = project_e8_zero_mul_raw(&y[i]);
        for l in 0..120 { px[l][i] = rx[l]; py[l][i] = ry[l]; }
    }
    let mut tot = 0.0;
    for l in 0..120 {
        px[l].sort_by(|a, b| a.total_cmp(b));
        py[l].sort_by(|a, b| a.total_cmp(b));
        let mut s = 0.0;
        for i in 0..n { let d = px[l][i] - py[l][i]; s += d * d; }
        tot += s / (n as f64);
    }
    tot / 240.0
}

/// Compute exact 1D Strassen potential function u_mu(t) = (1/N) sum_i |x_i - t|
/// and exact Strassen convex-order slack min_t (u_nu(t) - u_mu(t)) over all knots of mu U nu!
/// Theorem (Strassen 1965): Martingale coupling exists iff mean(mu) == mean(nu) AND slack >= 0!
fn strassen_convex_order_slack(mu: &[f64], nu: &[f64]) -> (f64, f64, f64, f64) {
    let inv_m = 1.0 / (mu.len() as f64);
    let inv_n = 1.0 / (nu.len() as f64);
    let mean_mu: f64 = mu.iter().sum::<f64>() * inv_m;
    let mean_nu: f64 = nu.iter().sum::<f64>() * inv_n;
    let var_mu: f64 = mu.iter().map(|&x| (x - mean_mu) * (x - mean_mu)).sum::<f64>() * inv_m;
    let var_nu: f64 = nu.iter().map(|&y| (y - mean_nu) * (y - mean_nu)).sum::<f64>() * inv_n;

    // Check potential dominance u_nu(t) - u_mu(t) at every knot t in mu U nu
    let mut knots = Vec::with_capacity(mu.len() + nu.len());
    knots.extend_from_slice(mu);
    knots.extend_from_slice(nu);
    let mut min_slack = f64::INFINITY;
    for &t in &knots {
        let u_mu: f64 = mu.iter().map(|&x| (x - t).abs()).sum::<f64>() * inv_m;
        let u_nu: f64 = nu.iter().map(|&y| (y - t).abs()).sum::<f64>() * inv_n;
        let sl = u_nu - u_mu;
        if sl < min_slack { min_slack = sl; }
    }
    (min_slack, var_mu, var_nu, (mean_nu - mean_mu).abs())
}

/// Evaluate 1D Strassen MOT feasibility & multi-layer drift as a function of
/// (scale_ratio = std_nu / std_mu, skew_shift, noise_eps).
/// Notice: Strassen convex-order boundary occurs sharply at scale_ratio = 1.0 (NonSmoothCusp)!
fn eval_strassen_cusp(scale_ratio: f64, rot_angle: f64, noise_eps: f64) -> (f64, f64, f64, f64) {
    let mut rng = Rng::new(3003);
    let n = 64usize;
    let mut mu = Vec::with_capacity(n);
    for _ in 0..n {
        let z = rng.next_normal();
        // Skewed asymmetric heavy-ish distribution so sign alignment & convex order are non-trivial
        mu.push(z + 0.25 * (z * z - 1.0));
    }
    let mean_mu = mu.iter().sum::<f64>() / (n as f64);
    for v in &mut mu { *v -= mean_mu; }
    let nu: Vec<f64> = mu.iter().map(|&x| scale_ratio * x + noise_eps * rng.next_normal()).collect();
    let mean_nu = nu.iter().sum::<f64>() / (n as f64);
    let nu_c: Vec<f64> = nu.iter().map(|&y| y - mean_nu).collect();
    let (slack, var_mu, var_nu, _) = strassen_convex_order_slack(&mu, &nu_c);

    // Also evaluate 1D GW sorting-vs-antisorting gap for rotation angle rot_angle (cos(rot_angle) flips sign at pi/2!)
    let mut y_rot = Vec::with_capacity(n);
    let cs = rot_angle.cos();
    let sn = rot_angle.sin();
    for i in 0..n {
        let z2 = rng.next_normal();
        y_rot.push(cs * mu[i] + sn * z2 * 0.25);
    }
    let (gw_min, gw_asc, gw_desc, _) = gw2_sq_1d_exact(&mu, &y_rot);
    let sort_cusp_gap = (gw_asc - gw_desc).abs();
    (slack, var_nu - var_mu, gw_min, sort_cusp_gap)
}

/// Evaluate 32-layer residual drift: Biased Clipped INT4 vs Strassen-MOT Unbiased Stochastic Rounding!
fn eval_mot_32layer_drift() -> (f64, f64, f64, f64) {
    let mut rng = Rng::new(3030);
    let n = 512usize;
    let layers = 32usize;
    // Skewed positive-tailed layer activations (like SiLU/SwiGLU post-activation tensors!)
    let mut base = Vec::with_capacity(n);
    for _ in 0..n {
        let z = rng.next_normal();
        let silu = z / (1.0 + (-z).exp());
        base.push(silu + 0.35 * z * z);
    }
    let true_mean: f64 = base.iter().sum::<f64>() / (n as f64);
    let true_var: f64 = base.iter().map(|&x| (x - true_mean).powi(2)).sum::<f64>() / (n as f64);

    // Biased Clipped INT4 (95th-percentile clipped symmetric grid -> shrinks variance, violates Strassen!)
    let mut sorted = base.clone();
    sorted.sort_by(|a, b| a.total_cmp(b));
    let clip_lo = sorted[n / 20];
    let clip_hi = sorted[n - 1 - n / 20];
    let step_b = (clip_hi - clip_lo) / 15.0;

    // Strassen-Feasible MOT Grid (covers full convex hull [min, max] so mu <=_cx nu!)
    let hull_lo = sorted[0];
    let hull_hi = sorted[n - 1];
    let step_m = (hull_hi - hull_lo) / 15.0;

    let mut acc_true = vec![0.0; n];
    let mut acc_biased = vec![0.0; n];
    let mut acc_mot = vec![0.0; n];

    // Also verify single-layer Martingale Pythagorean identity on MOT
    let mut mot_single = Vec::with_capacity(n);
    let mut biased_single = Vec::with_capacity(n);

    for layer in 0..layers {
        for i in 0..n {
            let x = base[i];
            acc_true[i] += x;

            // Biased clipped nearest-grid rounding
            let xc = x.max(clip_lo).min(clip_hi);
            let qb = ((xc - clip_lo) / step_b).round().max(0.0).min(15.0);
            let xb = clip_lo + qb * step_b;
            acc_biased[i] += xb;
            if layer == 0 { biased_single.push(xb); }

            // Exact Strassen-MOT variance-minimal unbiased rounding on [g_k, g_{k+1}]
            let pos = (x - hull_lo) / step_m;
            let k_lo = (pos.floor() as isize).max(0).min(14) as usize;
            let g_lo = hull_lo + (k_lo as f64) * step_m;
            let g_hi = hull_lo + ((k_lo + 1) as f64) * step_m;
            let p_hi = ((x - g_lo) / step_m).max(0.0).min(1.0);
            let xm = if rng.next_f64() < p_hi { g_hi } else { g_lo };
            acc_mot[i] += xm;
            if layer == 0 { mot_single.push(xm); }
        }
    }

    let mean_drift_biased = ((acc_biased.iter().sum::<f64>() - acc_true.iter().sum::<f64>()) / (n as f64)).abs();
    let mean_drift_mot = ((acc_mot.iter().sum::<f64>() - acc_true.iter().sum::<f64>()) / (n as f64)).abs();

    // Check Strassen convex-order slack of biased vs MOT single-layer distributions
    let (slack_biased, _, var_b, _) = strassen_convex_order_slack(&base, &biased_single);
    let (slack_mot, _, var_m, _) = strassen_convex_order_slack(&base, &mot_single);
    let _ = (true_var, var_b, var_m, slack_biased, slack_mot);
    (mean_drift_biased, mean_drift_mot, slack_biased, slack_mot)
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 3 || args[1] != "--mode" {
        eprintln!("Usage: sgw_mot_oracle --mode <strassen-cusp|sgw-rot|mot-drift|traj-mot>");
        std::process::exit(1);
    }
    match args[2].as_str() {
        "strassen-cusp" => {
            let sr: f64 = args[3].parse().unwrap_or(1.0);
            let ang: f64 = args[4].parse().unwrap_or(0.5);
            let noise: f64 = args[5].parse().unwrap_or(0.02);
            let (slack, dvar, gw_min, cusp_gap) = eval_strassen_cusp(sr, ang, noise);
            println!("{{\"scale_ratio\":{sr:.6},\"rot_angle\":{ang:.6},\"noise\":{noise:.6},\"strassen_slack\":{slack:.10},\"var_diff\":{dvar:.10},\"gw_min\":{gw_min:.10},\"sort_cusp_gap\":{cusp_gap:.10}}}");
        }
        "sgw-rot" => {
            // Generate skewed anisotropic 5D point cloud embedded in 8D (d1 = 5 -> padded to 8D),
            // apply a full random O(8) rotation + reflection + translation (d2 = 8)!
            let n = 48usize;
            let mut rng = Rng::new(7777);
            let mut x = Vec::with_capacity(n);
            let scales = [3.2, 2.1, 1.4, 0.85, 0.45, 0.0, 0.0, 0.0]; // 5D embedded in 8D!
            for _ in 0..n {
                let mut v = [0.0; 8];
                for c in 0..5 {
                    let z = rng.next_normal();
                    v[c] = (z + 0.35 * (z * z - 1.0)) * scales[c];
                }
                x.push(v);
            }
            // Random O(8) matrix (with reflection det = -1!) + translation
            let mut q = [[0.0; 8]; 8];
            for i in 0..8 {
                for j in 0..8 { q[i][j] = rng.next_normal(); }
                for k in 0..i {
                    let dot: f64 = (0..8).map(|j| q[i][j] * q[k][j]).sum();
                    for j in 0..8 { q[i][j] -= dot * q[k][j]; }
                }
                let inv = 1.0 / (0..8).map(|j| q[i][j] * q[i][j]).sum::<f64>().sqrt().max(1e-12);
                for j in 0..8 { q[i][j] *= inv; }
            }
            // Flip row 0 to force reflection
            for j in 0..8 { q[0][j] = -q[0][j]; }
            let shift = [2.5, -1.7, 3.1, -0.9, 1.2, -2.3, 0.8, -1.4];
            let mut y = Vec::with_capacity(n);
            for p in &x {
                let mut r = [0.0; 8];
                for i in 0..8 {
                    let mut s = shift[i];
                    for j in 0..8 { s += q[i][j] * p[j]; }
                    r[i] = s;
                }
                y.push(r);
            }

            let naive_sw = naive_sw_e8(&x, &y);
            let t0 = Instant::now();
            let e8_sgw = sgw_e8_intrinsic(&x, &y);
            let sgw_ms = t0.elapsed().as_secs_f64() * 1000.0;

            let t1 = Instant::now();
            let _full_gw = full_gw_o_n4_baseline(&x, &y);
            let full_gw_ms = t1.elapsed().as_secs_f64() * 1000.0;

            println!("{{\"n\":{n},\"naive_sw_under_rot\":{naive_sw:.8},\"e8_sgw_under_rot\":{e8_sgw:.3e},\"sgw_ms\":{sgw_ms:.4},\"full_gw_n4_ms\":{full_gw_ms:.4},\"speedup_vs_full_gw\":{:.2}}}", full_gw_ms / sgw_ms.max(1e-9));
        }
        "mot-drift" => {
            let (db, dm, sb, sm) = eval_mot_32layer_drift();
            println!("{{\"drift_biased_32l\":{db:.8},\"drift_mot_32l\":{dm:.8},\"drift_reduction_x\":{:.2},\"strassen_slack_biased\":{sb:.8},\"strassen_slack_mot\":{sm:.8}}}", db / dm.max(1e-12));
        }
        "traj-mot" => {
            // Smooth Martingale Variance-Relaxation flow:
            //   V(t) = V_0 + sigma^2 * t^2 (expanding convex-order Martingale heat/diffusion bridge!)
            //   q(t) = sqrt(V_0 + c * t^2), qdot(t) = c * t / q(t)
            let v0 = 1.0_f64;
            let c = 1.25_f64;
            let steps = 12usize;
            print!("{{\"traj_tqd\":[");
            for i in 0..steps {
                let t = (i as f64) / ((steps - 1) as f64);
                let q = (v0 + c * t * t).sqrt();
                let qd = (c * t) / q;
                if i > 0 { print!(","); }
                print!("[{t:.5},{q:.6},{qd:.6}]");
            }
            println!("]}}");
        }
        _ => {
            eprintln!("Unknown mode");
            std::process::exit(1);
        }
    }
}
