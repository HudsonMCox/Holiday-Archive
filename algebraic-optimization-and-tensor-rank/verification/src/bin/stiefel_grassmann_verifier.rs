//! Stage 1 Blind Exact Rust Oracle (Round 3):
//! Stiefel & Grassmannian Manifold Optimization (St(n,p) / Gr(n,p)),
//! Exact Wen-Yin 2p x 2p Sherman-Morrison-Woodbury Cayley Retraction,
//! Grassmannian Geodesic Karcher Mean & Streaming Subspace Tracking.
//! STRICTLY ZERO Twistor Theory.

use std::cmp::Ordering;
use std::f64::consts::PI;
use std::time::Instant;

struct Rng(u64);
impl Rng {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn f64(&mut self) -> f64 {
        (self.next_u64() >> 11) as f64 / ((1u64 << 53) as f64)
    }
    fn gauss(&mut self) -> f64 {
        let u1 = self.f64().max(1e-12);
        let u2 = self.f64();
        (-2.0 * u1.ln()).sqrt() * (2.0 * PI * u2).cos()
    }
}

// =========================================================================
// Core Dense Linear Algebra (Thin QR, Small Linear Solve, Small SVD)
// =========================================================================

fn thin_qr(a: &[f64], m: usize, k: usize) -> Vec<f64> {
    let mut q = a.to_vec();
    for j in 0..k {
        for _pass in 0..2 {
            for i in 0..j {
                let mut dot = 0.0;
                for row in 0..m {
                    dot += q[row * k + i] * q[row * k + j];
                }
                for row in 0..m {
                    q[row * k + j] -= dot * q[row * k + i];
                }
            }
        }
        let mut nrm2 = 0.0;
        for row in 0..m {
            let v = q[row * k + j];
            nrm2 += v * v;
        }
        let nrm = nrm2.sqrt();
        if nrm > 1e-15 {
            let inv = 1.0 / nrm;
            for row in 0..m {
                q[row * k + j] *= inv;
            }
        }
    }
    q
}

/// Gaussian elimination with partial pivoting solving `A [d x d] * X [d x rhs_cols] = B [d x rhs_cols]`.
fn solve_linear_multi(a_in: &[f64], b_in: &[f64], d: usize, rhs_cols: usize) -> Option<Vec<f64>> {
    let mut a = a_in.to_vec();
    let mut b = b_in.to_vec();
    for col in 0..d {
        let mut piv = col;
        let mut max_v = a[col * d + col].abs();
        for row in (col + 1)..d {
            let v = a[row * d + col].abs();
            if v > max_v {
                max_v = v;
                piv = row;
            }
        }
        if max_v < 1e-14 {
            return None;
        }
        if piv != col {
            for j in col..d {
                a.swap(col * d + j, piv * d + j);
            }
            for j in 0..rhs_cols {
                b.swap(col * rhs_cols + j, piv * rhs_cols + j);
            }
        }
        let diag = a[col * d + col];
        for row in (col + 1)..d {
            let factor = a[row * d + col] / diag;
            a[row * d + col] = 0.0;
            for j in (col + 1)..d {
                a[row * d + j] -= factor * a[col * d + j];
            }
            for j in 0..rhs_cols {
                b[row * rhs_cols + j] -= factor * b[col * rhs_cols + j];
            }
        }
    }
    let mut x = vec![0.0; d * rhs_cols];
    for row in (0..d).rev() {
        let diag = a[row * d + row];
        for c in 0..rhs_cols {
            let mut s = b[row * rhs_cols + c];
            for j in (row + 1)..d {
                s -= a[row * d + j] * x[j * rhs_cols + c];
            }
            x[row * rhs_cols + c] = s / diag;
        }
    }
    Some(x)
}

/// One-sided Jacobi thin SVD on `A [m x p]` (`m >= p`): returns `(U [m x p], S [p], V [p x p])`.
fn thin_svd(a_in: &[f64], m: usize, p: usize) -> (Vec<f64>, Vec<f64>, Vec<f64>) {
    let mut u = a_in.to_vec();
    let mut v = vec![0.0; p * p];
    for i in 0..p {
        v[i * p + i] = 1.0;
    }
    for _sweep in 0..60 {
        let mut converged = true;
        for c1 in 0..p {
            for c2 in (c1 + 1)..p {
                let mut alpha = 0.0;
                let mut beta = 0.0;
                let mut gamma = 0.0;
                for i in 0..m {
                    let u1 = u[i * p + c1];
                    let u2 = u[i * p + c2];
                    alpha += u1 * u1;
                    beta += u2 * u2;
                    gamma += u1 * u2;
                }
                let scale = (alpha * beta).sqrt().max(1e-30);
                if gamma.abs() <= 1e-15 * scale {
                    continue;
                }
                converged = false;
                let zeta = (beta - alpha) / (2.0 * gamma);
                let t = if zeta >= 0.0 {
                    1.0 / (zeta + (1.0 + zeta * zeta).sqrt())
                } else {
                    -1.0 / (-zeta + (1.0 + zeta * zeta).sqrt())
                };
                let c = 1.0 / (1.0 + t * t).sqrt();
                let s = t * c;
                for i in 0..m {
                    let u1 = u[i * p + c1];
                    let u2 = u[i * p + c2];
                    u[i * p + c1] = c * u1 - s * u2;
                    u[i * p + c2] = s * u1 + c * u2;
                }
                for i in 0..p {
                    let v1 = v[i * p + c1];
                    let v2 = v[i * p + c2];
                    v[i * p + c1] = c * v1 - s * v2;
                    v[i * p + c2] = s * v1 + c * v2;
                }
            }
        }
        if converged {
            break;
        }
    }
    let mut sigma = vec![0.0; p];
    for j in 0..p {
        let mut nrm2 = 0.0;
        for i in 0..m {
            nrm2 += u[i * p + j] * u[i * p + j];
        }
        sigma[j] = nrm2.sqrt();
        if sigma[j] > 1e-15 {
            let inv = 1.0 / sigma[j];
            for i in 0..m {
                u[i * p + j] *= inv;
            }
        }
    }
    let mut order: Vec<usize> = (0..p).collect();
    order.sort_by(|&i, &j| sigma[j].partial_cmp(&sigma[i]).unwrap_or(Ordering::Equal));
    let mut u_s = vec![0.0; m * p];
    let mut v_s = vec![0.0; p * p];
    let mut s_s = vec![0.0; p];
    for (col, &idx) in order.iter().enumerate() {
        s_s[col] = sigma[idx];
        for row in 0..m {
            u_s[row * p + col] = u[row * p + idx];
        }
        for row in 0..p {
            v_s[row * p + col] = v[row * p + idx];
        }
    }
    (u_s, s_s, v_s)
}

/// Computes orthogonality drift `||X^T X - I_p||_F`.
fn orthog_drift(x: &[f64], n: usize, p: usize) -> f64 {
    let mut err2 = 0.0;
    for i in 0..p {
        for j in 0..p {
            let mut dot = 0.0;
            for r in 0..n {
                dot += x[r * p + i] * x[r * p + j];
            }
            let target = if i == j { 1.0 } else { 0.0 };
            err2 += (dot - target) * (dot - target);
        }
    }
    err2.sqrt()
}

// =========================================================================
// Exact Wen-Yin (2013) 2p x 2p Sherman-Morrison-Woodbury Cayley Retraction
// =========================================================================

/// Given `X in St(n,p)` and Euclidean gradient `G [n x p]`, takes an exact Cayley step
/// along `W = G X^T - X G^T = U V^T` (`U = [G, X]`, `V = [X, -G]`):
///   `Y(tau) = X - tau * U * (I_{2p} + (tau/2) * V^T U)^{-1} * (V^T X)`
/// using ONLY a tiny `2p x 2p` linear solve (ZERO `n x n` matrix inversion, ZERO QR/SVD!).
fn wen_yin_cayley_step(x: &[f64], g: &[f64], n: usize, p: usize, tau: f64) -> Vec<f64> {
    let p2 = 2 * p;
    // Build U = [G, X] and V = [X, -G] implicitly via inner products:
    // G^T G, X^T G, G^T X, X^T X (= I_p):
    let mut xtg = vec![0.0; p * p];
    let mut gtg = vec![0.0; p * p];
    let mut xtx = vec![0.0; p * p];
    for a in 0..p {
        for b in 0..p {
            let mut sg = 0.0;
            let mut sgg = 0.0;
            let mut sx = 0.0;
            for i in 0..n {
                let xia = x[i * p + a];
                let gia = g[i * p + a];
                let xib = x[i * p + b];
                let gib = g[i * p + b];
                sg += xia * gib;
                sgg += gia * gib;
                sx += xia * xib;
            }
            xtg[a * p + b] = sg;
            gtg[a * p + b] = sgg;
            xtx[a * p + b] = sx;
        }
    }
    // V^T U = [[X^T G, X^T X], [-G^T G, -G^T X]] (2p x 2p)
    let mut mat = vec![0.0; p2 * p2];
    for a in 0..p2 {
        mat[a * p2 + a] = 1.0;
    }
    let half_tau = 0.5 * tau;
    for a in 0..p {
        for b in 0..p {
            mat[a * p2 + b] += half_tau * xtg[a * p + b];
            mat[a * p2 + (p + b)] += half_tau * xtx[a * p + b];
            mat[(p + a) * p2 + b] += half_tau * (-gtg[a * p + b]);
            mat[(p + a) * p2 + (p + b)] += half_tau * (-xtg[b * p + a]);
        }
    }
    // RHS = V^T X = [X^T X; -G^T X] (2p x p)
    let mut rhs = vec![0.0; p2 * p];
    for a in 0..p {
        for b in 0..p {
            rhs[a * p + b] = xtx[a * p + b];
            rhs[(p + a) * p + b] = -xtg[b * p + a];
        }
    }
    let sol = solve_linear_multi(&mat, &rhs, p2, p).unwrap_or_else(|| vec![0.0; p2 * p]);
    // Y = X - tau * (G * sol[0..p, :] + X * sol[p..2p, :])
    let mut y = vec![0.0; n * p];
    for i in 0..n {
        for j in 0..p {
            let mut acc = 0.0;
            for l in 0..p {
                acc += g[i * p + l] * sol[l * p + j] + x[i * p + l] * sol[(p + l) * p + j];
            }
            y[i * p + j] = x[i * p + j] - tau * acc;
        }
    }
    y
}

// =========================================================================
// Grassmannian Principal Angles, Geodesic Log/Exp & Karcher Mean on Gr(n, p)
// =========================================================================

/// Principal angles `theta_i = arccos(sigma_i(U^T V))` and chordal distance `sqrt(sum sin^2(theta_i))`.
fn grassmann_angles_and_dist(u: &[f64], v: &[f64], n: usize, p: usize) -> (Vec<f64>, f64, f64) {
    let mut utv = vec![0.0; p * p];
    for a in 0..p {
        for b in 0..p {
            let mut s = 0.0;
            for i in 0..n {
                s += u[i * p + a] * v[i * p + b];
            }
            utv[a * p + b] = s;
        }
    }
    let (_, sigmas, _) = thin_svd(&utv, p, p);
    let mut angles = vec![0.0; p];
    let mut geo2 = 0.0;
    let mut proj2 = 0.0;
    for i in 0..p {
        let s = sigmas[i].clamp(0.0, 1.0);
        let th = s.acos();
        angles[i] = th;
        geo2 += th * th;
        proj2 += 1.0 - s * s;
    }
    (angles, geo2.sqrt(), proj2.max(0.0).sqrt())
}

/// Exact Grassmannian Logarithm `Log_{[U]}([V]) in H_U` (`U^T Delta = 0`).
/// Returns `None` if `[V]` is on/near the cut-locus (`sigma_min(U^T V) < 1e-6`).
fn grassmann_log(u: &[f64], v: &[f64], n: usize, p: usize) -> Option<Vec<f64>> {
    let mut utv = vec![0.0; p * p];
    for a in 0..p {
        for b in 0..p {
            let mut s = 0.0;
            for i in 0..n {
                s += u[i * p + a] * v[i * p + b];
            }
            utv[a * p + b] = s;
        }
    }
    // Check cut-locus via SVD of U^T V
    let (_, sigmas, _) = thin_svd(&utv, p, p);
    if sigmas[p - 1] < 1e-6 {
        return None;
    }
    // Solve (U^T V) * Z = I_p -> Z = (U^T V)^{-1}
    let mut eye = vec![0.0; p * p];
    for i in 0..p {
        eye[i * p + i] = 1.0;
    }
    let utv_inv = solve_linear_multi(&utv, &eye, p, p)?;
    // L = (I - U U^T) V (U^T V)^{-1} = V * utv_inv - U
    let mut l_mat = vec![0.0; n * p];
    for i in 0..n {
        for j in 0..p {
            let mut s = 0.0;
            for l in 0..p {
                s += v[i * p + l] * utv_inv[l * p + j];
            }
            l_mat[i * p + j] = s - u[i * p + j];
        }
    }
    let (q, s_tan, w) = thin_svd(&l_mat, n, p);
    // Delta = Q * diag(atan(s_tan)) * W^T
    let mut delta = vec![0.0; n * p];
    for i in 0..n {
        for j in 0..p {
            let mut acc = 0.0;
            for l in 0..p {
                acc += q[i * p + l] * s_tan[l].atan() * w[j * p + l];
            }
            delta[i * p + j] = acc;
        }
    }
    Some(delta)
}

/// Exact Grassmannian Exponential Map `Exp_{[U]}(t * Delta)`.
fn grassmann_exp(u: &[f64], delta: &[f64], n: usize, p: usize, t: f64) -> Vec<f64> {
    let (q, theta, w) = thin_svd(delta, n, p);
    // UW = U * W (n x p)
    let mut uw = vec![0.0; n * p];
    for i in 0..n {
        for j in 0..p {
            let mut s = 0.0;
            for l in 0..p {
                s += u[i * p + l] * w[l * p + j];
            }
            uw[i * p + j] = s;
        }
    }
    // Y = (UW * cos(t*theta) + Q * sin(t*theta)) * W^T
    let mut y = vec![0.0; n * p];
    for i in 0..n {
        for j in 0..p {
            let mut acc = 0.0;
            for l in 0..p {
                let ang = t * theta[l];
                acc += (uw[i * p + l] * ang.cos() + q[i * p + l] * ang.sin()) * w[j * p + l];
            }
            y[i * p + j] = acc;
        }
    }
    y
}

fn main() {
    println!("=== ROUND 3 STAGE 1 RUST ORACLE: STIEFEL & GRASSMANNIAN MANIFOLD OPTIMIZATION ===\n");
    let mut rng = Rng(0x2026_03_09);

    // -----------------------------------------------------------------
    // Experiment 1: Stiefel Brockett / Trace Maximization on St(128, 8)
    //   min_{X in St(n,p)} -0.5 * tr(X^T A X N)   (N = diag(8,7,...,1))
    //   Compare: (a) Wen-Yin 2p x 2p Cayley-BB vs (b) Naive Euclidean GD vs (c) Euclidean + Periodic QR
    // -----------------------------------------------------------------
    {
        let (n, p) = (128usize, 8usize);
        // Symmetric SPD matrix A = Q diag(lambda) Q^T with clear top-8 eigenvalues
        let mut a = vec![0.0; n * n];
        let mut eigs = vec![0.0; n];
        for i in 0..n {
            eigs[i] = if i < p { 10.0 - 0.8 * (i as f64) } else { 0.5 / (1.0 + 0.1 * ((i - p) as f64)) };
        }
        // Build sparse orthogonal-rotated A via 24 Givens rotations so it's non-diagonal
        for i in 0..n {
            a[i * n + i] = eigs[i];
        }
        for rot in 0..48 {
            let i1 = (rot * 7) % n;
            let i2 = (rot * 13 + 5) % n;
            if i1 == i2 { continue; }
            let ang = 0.37 * ((rot + 1) as f64);
            let c = ang.cos();
            let s = ang.sin();
            // Apply R^T A R
            for k in 0..n {
                let a1 = a[i1 * n + k];
                let a2 = a[i2 * n + k];
                a[i1 * n + k] = c * a1 + s * a2;
                a[i2 * n + k] = -s * a1 + c * a2;
            }
            for k in 0..n {
                let a1 = a[k * n + i1];
                let a2 = a[k * n + i2];
                a[k * n + i1] = c * a1 + s * a2;
                a[k * n + i2] = -s * a1 + c * a2;
            }
        }
        let n_weights: Vec<f64> = (0..p).map(|k| (p - k) as f64).collect();
        let opt_val: f64 = (0..p).map(|k| -0.5 * eigs[k] * n_weights[k]).sum();

        let eval_f_g = |x: &[f64]| -> (f64, Vec<f64>) {
            let mut ax = vec![0.0; n * p];
            for i in 0..n {
                for j in 0..p {
                    let mut s = 0.0;
                    for k in 0..n {
                        s += a[i * n + k] * x[k * p + j];
                    }
                    ax[i * p + j] = s;
                }
            }
            let mut f = 0.0;
            let mut g = vec![0.0; n * p];
            for i in 0..n {
                for j in 0..p {
                    let w = n_weights[j];
                    f -= 0.5 * x[i * p + j] * ax[i * p + j] * w;
                    g[i * p + j] = -ax[i * p + j] * w;
                }
            }
            (f, g)
        };

        let x0_raw: Vec<f64> = (0..n * p).map(|_| rng.gauss()).collect();
        let x0 = thin_qr(&x0_raw, n, p);

        // (A) Wen-Yin 2p x 2p Cayley with Barzilai-Borwein step size
        let t0 = Instant::now();
        let mut x_wy = x0.clone();
        let mut prev_x = x_wy.clone();
        let mut prev_g = vec![0.0; n * p];
        let mut tau = 0.02;
        let mut max_drift_wy = 0.0f64;
        for it in 0..80 {
            let (f_curr, g) = eval_f_g(&x_wy);
            if it > 0 {
                let mut s_dot_s = 0.0;
                let mut s_dot_y = 0.0;
                for idx in 0..(n * p) {
                    let s = x_wy[idx] - prev_x[idx];
                    let y = g[idx] - prev_g[idx];
                    s_dot_s += s * s;
                    s_dot_y += s * y;
                }
                if s_dot_y > 1e-12 {
                    tau = (s_dot_s / s_dot_y).clamp(1e-4, 0.5);
                }
            }
            prev_x.copy_from_slice(&x_wy);
            prev_g.copy_from_slice(&g);
            // Backtracking along exact Cayley curve
            let mut step = tau;
            let mut x_next = wen_yin_cayley_step(&x_wy, &g, n, p, step);
            for _bt in 0..6 {
                let (f_try, _) = eval_f_g(&x_next);
                if f_try <= f_curr {
                    break;
                }
                step *= 0.5;
                x_next = wen_yin_cayley_step(&x_wy, &g, n, p, step);
            }
            x_wy = x_next;
            max_drift_wy = max_drift_wy.max(orthog_drift(&x_wy, n, p));
        }
        let wy_ms = t0.elapsed().as_secs_f64() * 1e3;
        let (f_wy, _) = eval_f_g(&x_wy);

        // (B) Naive Euclidean Gradient Descent (no retraction — drifts completely off St(n,p)!)
        let mut x_euc = x0.clone();
        for _ in 0..80 {
            let (_, g) = eval_f_g(&x_euc);
            for idx in 0..(n * p) {
                x_euc[idx] -= 0.01 * g[idx];
            }
        }
        let drift_euc = orthog_drift(&x_euc, n, p);

        // (C) Euclidean Tangent GD + Periodic QR every 10 steps
        let t1 = Instant::now();
        let mut x_pqr = x0.clone();
        let mut max_drift_pqr = 0.0f64;
        for it in 0..80 {
            let (_, g) = eval_f_g(&x_pqr);
            // Project G to tangent space G - X sym(X^T G)
            let mut xtg = vec![0.0; p * p];
            for a in 0..p {
                for b in 0..p {
                    let mut s = 0.0;
                    for i in 0..n {
                        s += x_pqr[i * p + a] * g[i * p + b];
                    }
                    xtg[a * p + b] = s;
                }
            }
            for i in 0..n {
                for j in 0..p {
                    let mut s = 0.0;
                    for l in 0..p {
                        s += x_pqr[i * p + l] * 0.5 * (xtg[l * p + j] + xtg[j * p + l]);
                    }
                    x_pqr[i * p + j] -= 0.01 * (g[i * p + j] - s);
                }
            }
            max_drift_pqr = max_drift_pqr.max(orthog_drift(&x_pqr, n, p));
            if (it + 1) % 10 == 0 {
                x_pqr = thin_qr(&x_pqr, n, p);
            }
        }
        let pqr_ms = t1.elapsed().as_secs_f64() * 1e3;
        let (f_pqr, _) = eval_f_g(&x_pqr);

        println!("--- Exp 1: Brockett Trace Maximization on St(128, 8) (opt f* = {:.4}) ---", opt_val);
        println!("  Naive Euclidean GD    : max ||X^T X - I||_F = {:.3e} (UNCONSTRAINED BLOWUP!)", drift_euc);
        println!("  Periodic-QR Tangent GD: f={:8.4} (gap={:.3e}), max_drift={:.3e}, time={:.2} ms",
            f_pqr, (f_pqr - opt_val).abs(), max_drift_pqr, pqr_ms);
        println!("  Wen-Yin 2p x 2p Cayley: f={:8.4} (gap={:.3e}), max_drift={:.3e}, time={:.2} ms",
            f_wy, (f_wy - opt_val).abs(), max_drift_wy, wy_ms);
        println!("  => Drift reduction vs Periodic-QR: {:.2e}x | Gap reduction: {:.1}x\n",
            max_drift_pqr / max_drift_wy.max(1e-16), (f_pqr - opt_val).abs() / (f_wy - opt_val).abs().max(1e-15));
    }

    // -----------------------------------------------------------------
    // Experiment 2: Grassmannian Karcher Mean on Gr(64, 4) under Random O(4) Basis Gauges
    // -----------------------------------------------------------------
    {
        let (n, p, k_obs) = (64usize, 4usize, 16usize);
        let u_true = thin_qr(&(0..n * p).map(|_| rng.gauss()).collect::<Vec<_>>(), n, p);
        let mut samples = Vec::with_capacity(k_obs);
        for _ in 0..k_obs {
            // Random orthogonal O(p) basis rotation + small tangent perturbation
            let q_rot = thin_qr(&(0..p * p).map(|_| rng.gauss()).collect::<Vec<_>>(), p, p);
            let mut v = vec![0.0; n * p];
            for i in 0..n {
                for j in 0..p {
                    let mut s = 0.0;
                    for l in 0..p {
                        s += u_true[i * p + l] * q_rot[l * p + j];
                    }
                    v[i * p + j] = s + 0.04 * rng.gauss();
                }
            }
            samples.push(thin_qr(&v, n, p));
        }

        // Naive Euclidean frame average (catastrophically suffers O(p) gauge cancellation!)
        let mut euc_avg = vec![0.0; n * p];
        for s in &samples {
            for idx in 0..(n * p) {
                euc_avg[idx] += s[idx] / (k_obs as f64);
            }
        }
        let euc_q = thin_qr(&euc_avg, n, p);
        let (_, euc_geo, euc_proj) = grassmann_angles_and_dist(&euc_q, &u_true, n, p);

        // Exact Grassmannian Karcher Mean via Log/Exp iterations
        let mut u_k = samples[0].clone();
        for _it in 0..12 {
            let mut mean_tan = vec![0.0; n * p];
            let mut valid = 0usize;
            for s in &samples {
                if let Some(d) = grassmann_log(&u_k, s, n, p) {
                    for idx in 0..(n * p) {
                        mean_tan[idx] += d[idx];
                    }
                    valid += 1;
                }
            }
            if valid == 0 { break; }
            for v in mean_tan.iter_mut() {
                *v /= valid as f64;
            }
            u_k = grassmann_exp(&u_k, &mean_tan, n, p, 1.0);
        }
        let (_, kar_geo, kar_proj) = grassmann_angles_and_dist(&u_k, &u_true, n, p);
        println!("--- Exp 2: Grassmannian Karcher Mean on Gr(64, 4) (16 O(4)-rotated noisy frames) ---");
        println!("  Naive Euclidean Avg + QR: geo_dist={:.4e}  proj_dist={:.4e}", euc_geo, euc_proj);
        println!("  Grassmann Karcher Mean  : geo_dist={:.4e}  proj_dist={:.4e}  orthog_drift={:.3e}",
            kar_geo, kar_proj, orthog_drift(&u_k, n, p));
        println!("  => Geodesic error reduction: {:.1}x\n", euc_geo / kar_geo.max(1e-12));

        // Cut-locus verification: orthogonal subspace gives None from grassmann_log!
        let mut u_orth = vec![0.0; n * p];
        for i in 0..p {
            u_orth[(p + i) * p + i] = 1.0;
        }
        let mut u_base = vec![0.0; n * p];
        for i in 0..p {
            u_base[i * p + i] = 1.0;
        }
        let (ang_cut, _, _) = grassmann_angles_and_dist(&u_base, &u_orth, n, p);
        let log_cut = grassmann_log(&u_base, &u_orth, n, p);
        println!("--- Exp 3: Grassmannian Cut-Locus Obstruction (theta_max = pi/2 = {:.4}) ---", PI / 2.0);
        println!("  Orthogonal subspaces: theta_max={:.4}, grassmann_log.is_none()={}", ang_cut[p - 1], log_cut.is_none());
    }
}
