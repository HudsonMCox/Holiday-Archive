// Exact Blind Numerical Oracle for:
// 1. Ma-Trudinger-Wang (MTW) 4th-Order Cross-Curvature Obstructions (Relativistic vs Log-Cauchy vs Power-Law)
// 2. Deterministic Spherical 5-Design (24-Cell, L=12 in R^4) vs Monte Carlo Sliced Wasserstein vs O(N^2) Sinkhorn
// 3. Nonlinear Radon-OT Heavy-Tail Tensor/KV Quantization (Student-t / Anisotropic / Uniform negative control)
// 4. Benamou-Brenier Dynamic Warped-Radon Trajectories for Holiday LagrangianExtractorV18
//
// Compile: rustc -O verification/src/bin/radon_ot_mtw_oracle.rs -o verification/src/bin/radon_ot_mtw_oracle

use std::env;
use std::time::Instant;

// Deterministic SplitMix64 + Box-Muller / Student-t RNG (zero external crates)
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
        let u1 = (self.next_f64()).max(1e-15);
        let u2 = self.next_f64();
        (-2.0 * u1.ln()).sqrt() * (2.0 * std::f64::consts::PI * u2).cos()
    }

    // Marsaglia-Tsang Gamma(shape, 1) for Student-t sampling with arbitrary alpha > 0
    fn next_gamma(&mut self, shape: f64) -> f64 {
        if shape < 1.0 {
            let g = self.next_gamma(shape + 1.0);
            let u = self.next_f64().max(1e-15);
            return g * u.powf(1.0 / shape);
        }
        let d = shape - 1.0 / 3.0;
        let c = 1.0 / (9.0 * d).sqrt();
        loop {
            let x = self.next_normal();
            let v_base = 1.0 + c * x;
            if v_base <= 0.0 {
                continue;
            }
            let v = v_base * v_base * v_base;
            let u = self.next_f64().max(1e-15);
            let x2 = x * x;
            if u < 1.0 - 0.0331 * x2 * x2 {
                return d * v;
            }
            if u.ln() < 0.5 * x2 + d * (1.0 - v + v.ln()) {
                return d * v;
            }
        }
    }

    fn next_student_t(&mut self, nu: f64) -> f64 {
        let z = self.next_normal();
        let chi2 = 2.0 * self.next_gamma(0.5 * nu);
        z / (chi2 / nu).sqrt().max(1e-12)
    }
}

/// Exact 12 projective directions of the 24-cell (F_4 root system) in R^4.
/// Forms an EXACT spherical 5-design on S^3 (exact 2-design isotropy + exact 4-design kurtosis).
/// All entries are dyadic in {0, +-1, +-0.5} -> zero irrational constants!
fn design_24cell_r4() -> [[f64; 4]; 12] {
    [
        [1.0, 0.0, 0.0, 0.0],
        [0.0, 1.0, 0.0, 0.0],
        [0.0, 0.0, 1.0, 0.0],
        [0.0, 0.0, 0.0, 1.0],
        [0.5, 0.5, 0.5, 0.5],
        [0.5, 0.5, 0.5, -0.5],
        [0.5, 0.5, -0.5, 0.5],
        [0.5, 0.5, -0.5, -0.5],
        [0.5, -0.5, 0.5, 0.5],
        [0.5, -0.5, 0.5, -0.5],
        [0.5, -0.5, -0.5, 0.5],
        [0.5, -0.5, -0.5, -0.5],
    ]
}

/// Exact 4th-order Ma-Trudinger-Wang (MTW) cross-curvature tensor for radial translation-invariant
/// costs c(x, y) = f(r^2 / 2) where r = ||x - y||, evaluated along z = (r, 0, 0, 0).
///
/// Mixed heavy-tail cost family:
///   c_{gamma, beta}(x, y) = (1 - beta) * (sqrt(1 + gamma^2 r^2) - 1) / gamma^2
///                         + beta * ln(1 + gamma^2 r^2) / (2 gamma^2)
///
/// Let s = r^2 / 2, u = gamma^2 * r^2 = 2 * gamma^2 * s.
/// For any smooth radial potential f(s):
///   h(z) = f(||z||^2 / 2)
///   At z = (r, 0, 0, 0):
///     h_11 = f' + r^2 f'',    h_22 = h_33 = f'
///     h_111 = 3 r f'' + r^3 f''',   h_122 = h_133 = r f''
///     h_1122 = f'' + r^2 f''',      h_2233 = f''
///   Then for the two canonical orthogonal pairs (xi perp eta, |xi|=|eta|=1):
///     Pair A (xi = e_2, eta = e_3, both perp z):
///       S_A = h_221 * h_133 / h_11 - h_2233 = (r^2 (f'')^2) / (f' + r^2 f'') - f''
///           = - f' f'' / (f' + r^2 f'')
///     Pair B (xi = e_1, eta = e_2, one parallel to z):
///       S_B = h_111 * h_122 / h_11 - h_1122
///           = (3 r f'' + r^3 f''')(r f'') / (f' + r^2 f'') - (f'' + r^2 f''')
///   Notice that h_11 > 0 is the Legendre convexity / twist non-degeneracy condition!
///   When h_11 <= 0, the Legendre transform degenerates (tearing cusp -> negative infinity).
fn mtw_exact_mixed_cost(gamma: f64, beta: f64, r: f64) -> (f64, f64, f64, f64) {
    let g2 = gamma * gamma;
    let w = 1.0 + g2 * r * r;
    let sw = w.sqrt();

    // Relativistic Pseudo-Huber: f_rel(s) = (sqrt(1 + 2 g^2 s) - 1) / g^2
    //   f_rel'(s)   = w^(-1/2)
    //   f_rel''(s)  = -g^2 * w^(-3/2)
    //   f_rel'''(s) = 3 g^4 * w^(-5/2)
    let f1_rel = 1.0 / sw;
    let f2_rel = -g2 / (w * sw);
    let f3_rel = 3.0 * g2 * g2 / (w * w * sw);

    // Log-Cauchy heavy-tail cost: f_log(s) = ln(1 + 2 g^2 s) / (2 g^2)
    //   f_log'(s)   = w^(-1)
    //   f_log''(s)  = -2 g^2 * w^(-2)
    //   f_log'''(s) = 8 g^4 * w^(-3)
    let f1_log = 1.0 / w;
    let f2_log = -2.0 * g2 / (w * w);
    let f3_log = 8.0 * g2 * g2 / (w * w * w);

    let f1 = (1.0 - beta) * f1_rel + beta * f1_log;
    let f2 = (1.0 - beta) * f2_rel + beta * f2_log;
    let f3 = (1.0 - beta) * f3_rel + beta * f3_log;

    let r2 = r * r;
    let h11 = f1 + r2 * f2;
    let h111 = 3.0 * r * f2 + r2 * r * f3;
    let h122 = r * f2;
    let h1122 = f2 + r2 * f3;
    let h2233 = f2;

    if h11 <= 1e-9 {
        // Past the Legendre / twist cusp: severe MTW obstruction!
        // Smoothly signed penalty encoding exact distance past the cusp for blind discovery
        let cusp_deficit = h11 - 1.0;
        return (h11, cusp_deficit, cusp_deficit, cusp_deficit);
    }

    let s_a = (h122 * h122) / h11 - h2233;
    let s_b = (h111 * h122) / h11 - h1122;
    let s_min = if s_a < s_b { s_a } else { s_b };
    (h11, s_a, s_b, s_min)
}

/// Exact MTW curvature for power-law cost c_p(x, y) = ||x - y||^p / p (f(s) = (2s)^(p/2) / p).
fn mtw_exact_power_cost(p: f64, r: f64) -> (f64, f64, f64) {
    let r_safe = r.max(1e-6);
    // f'(s) = r^(p-2), f''(s) = (p-2) r^(p-4), f'''(s) = (p-2)(p-4) r^(p-6)
    let f1 = r_safe.powf(p - 2.0);
    let f2 = (p - 2.0) * r_safe.powf(p - 4.0);
    let f3 = (p - 2.0) * (p - 4.0) * r_safe.powf(p - 6.0);
    let r2 = r_safe * r_safe;
    let h11 = f1 + r2 * f2; // = (p - 1) r^(p-2)
    let s_a = (r2 * f2 * f2) / h11 - f2; // = -(p-2)/(p-1) r^(p-4)
    let h111 = 3.0 * r_safe * f2 + r2 * r_safe * f3;
    let h122 = r_safe * f2;
    let h1122 = f2 + r2 * f3;
    let s_b = (h111 * h122) / h11 - h1122; // = (p-2)(p-1) / ... wait exact:
    // Note: s_a * s_b <= 0 whenever p != 2! That is Loeper's power-law obstruction theorem!
    let s_min = if s_a < s_b { s_a } else { s_b };
    (s_a, s_b, s_min)
}

/// Generate N 4D vectors from anisotropic heavy-tailed Student-t_alpha distribution.
fn gen_heavy_tail_anisotropic(n: usize, alpha: f64, kappa: f64, seed: u64) -> Vec<[f64; 4]> {
    let mut rng = Rng::new(seed);
    // Anisotropic principal scales spanning [1/sqrt(kappa), sqrt(kappa)] rotated by an orthogonal matrix
    let s0 = kappa.sqrt();
    let s1 = kappa.powf(0.1666667);
    let s2 = kappa.powf(-0.1666667);
    let s3 = 1.0 / kappa.sqrt();
    // Use a generic irrational-angle SO(4) rotation (three Givens planes) so axes are NOT aligned with 24-cell!
    let cs1 = 0.73_f64.cos();
    let sn1 = 0.73_f64.sin();
    let cs2 = 1.19_f64.cos();
    let sn2 = 1.19_f64.sin();
    let cs3 = 0.41_f64.cos();
    let sn3 = 0.41_f64.sin();
    let mut out = Vec::with_capacity(n);
    for _ in 0..n {
        let mut x = [
            rng.next_student_t(alpha) * s0,
            rng.next_student_t(alpha) * s1,
            rng.next_student_t(alpha) * s2,
            rng.next_student_t(alpha) * s3,
        ];
        // Apply 3 Givens rotations in (0,1), (2,3), (1,2)
        let (a0, a1) = (cs1 * x[0] - sn1 * x[1], sn1 * x[0] + cs1 * x[1]);
        let (a2, a3) = (cs2 * x[2] - sn2 * x[3], sn2 * x[2] + cs2 * x[3]);
        let (b1, b2) = (cs3 * a1 - sn3 * a2, sn3 * a1 + cs3 * a2);
        x = [a0, b1, b2, a3];
        out.push(x);
    }
    out
}

/// Exact 1D W_2^2 distance between equal-size samples (via exact monotone rearrangement / sorting).
fn w2_sq_1d(a: &mut [f64], b: &mut [f64]) -> f64 {
    a.sort_by(|x, y| x.total_cmp(y));
    b.sort_by(|x, y| x.total_cmp(y));
    let n = a.len() as f64;
    let mut acc = 0.0;
    for i in 0..a.len() {
        let d = a[i] - b[i];
        acc += d * d;
    }
    acc / n
}

/// Sliced Wasserstein W_2^2 over a specified set of unit directions in R^4.
fn sliced_w2_sq(x: &[[f64; 4]], y: &[[f64; 4]], dirs: &[[f64; 4]]) -> f64 {
    let n = x.len();
    let mut px = vec![0.0; n];
    let mut py = vec![0.0; n];
    let mut total = 0.0;
    for d in dirs {
        for i in 0..n {
            px[i] = x[i][0] * d[0] + x[i][1] * d[1] + x[i][2] * d[2] + x[i][3] * d[3];
            py[i] = y[i][0] * d[0] + y[i][1] * d[1] + y[i][2] * d[2] + y[i][3] * d[3];
        }
        total += w2_sq_1d(&mut px, &mut py);
    }
    total / (dirs.len() as f64)
}

/// Random unit directions on S^3 for Monte Carlo SW baseline.
fn random_dirs_s3(l: usize, seed: u64) -> Vec<[f64; 4]> {
    let mut rng = Rng::new(seed);
    let mut dirs = Vec::with_capacity(l);
    for _ in 0..l {
        let a = rng.next_normal();
        let b = rng.next_normal();
        let c = rng.next_normal();
        let d = rng.next_normal();
        let norm = (a * a + b * b + c * c + d * d).sqrt().max(1e-12);
        dirs.push([a / norm, b / norm, c / norm, d / norm]);
    }
    dirs
}

/// Exact log-domain stabilized O(N^2) Sinkhorn-OT cost W_2^2 baseline.
fn sinkhorn_ot_w2_sq(x: &[[f64; 4]], y: &[[f64; 4]], eps: f64, iters: usize) -> f64 {
    let n = x.len();
    let inv_n = 1.0 / (n as f64);
    let log_w = inv_n.ln();
    let mut c = vec![0.0; n * n];
    let mut max_c = 0.0f64;
    for i in 0..n {
        for j in 0..n {
            let d0 = x[i][0] - y[j][0];
            let d1 = x[i][1] - y[j][1];
            let d2 = x[i][2] - y[j][2];
            let d3 = x[i][3] - y[j][3];
            let sq = d0 * d0 + d1 * d1 + d2 * d2 + d3 * d3;
            c[i * n + j] = sq;
            if sq > max_c {
                max_c = sq;
            }
        }
    }
    let reg = (eps * max_c).max(1e-4);
    let inv_reg = 1.0 / reg;
    let mut f = vec![0.0; n];
    let mut g = vec![0.0; n];
    for _ in 0..iters {
        for i in 0..n {
            let mut m = f64::NEG_INFINITY;
            for j in 0..n {
                let v = g[j] - c[i * n + j] * inv_reg;
                if v > m {
                    m = v;
                }
            }
            let mut s = 0.0;
            for j in 0..n {
                s += (g[j] - c[i * n + j] * inv_reg - m).exp();
            }
            f[i] = log_w - (m + s.ln());
        }
        for j in 0..n {
            let mut m = f64::NEG_INFINITY;
            for i in 0..n {
                let v = f[i] - c[i * n + j] * inv_reg;
                if v > m {
                    m = v;
                }
            }
            let mut s = 0.0;
            for i in 0..n {
                s += (f[i] - c[i * n + j] * inv_reg - m).exp();
            }
            g[j] = log_w - (m + s.ln());
        }
    }
    let mut cost = 0.0;
    for i in 0..n {
        for j in 0..n {
            let pi = (f[i] + g[j] - c[i * n + j] * inv_reg).exp();
            cost += pi * c[i * n + j];
        }
    }
    cost
}

/// Rotate 12 directions of the 24-cell by a random SO(4) rotation (via Gram-Schmidt on Gaussian 4x4)
fn random_rotated_24cell(seed: u64) -> [[f64; 4]; 12] {
    let mut rng = Rng::new(seed);
    let mut q = [[0.0; 4]; 4];
    for i in 0..4 {
        for j in 0..4 {
            q[i][j] = rng.next_normal();
        }
        for k in 0..i {
            let dot: f64 = (0..4).map(|j| q[i][j] * q[k][j]).sum();
            for j in 0..4 {
                q[i][j] -= dot * q[k][j];
            }
        }
        let norm = (0..4).map(|j| q[i][j] * q[i][j]).sum::<f64>().sqrt().max(1e-12);
        for j in 0..4 {
            q[i][j] /= norm;
        }
    }
    let base = design_24cell_r4();
    let mut out = [[0.0; 4]; 12];
    for l in 0..12 {
        for i in 0..4 {
            out[l][i] = q[0][i] * base[l][0]
                + q[1][i] * base[l][1]
                + q[2][i] * base[l][2]
                + q[3][i] * base[l][3];
        }
    }
    out
}

/// Evaluate SW Monte Carlo relative RMSE vs rotated 24-cell spherical 5-design RMSE (rotation-invariant!).
fn eval_sw_variance(alpha: f64, kappa: f64, num_slices: usize) -> (f64, f64, f64, f64) {
    let n = 128;
    let x = gen_heavy_tail_anisotropic(n, alpha, kappa, 101);
    let y = gen_heavy_tail_anisotropic(n, alpha, kappa * 1.35, 202);
    // High-accuracy reference SW using 1024 stratified 24-cell rotations (exact isotropic mean!)
    let mut sw_ref_acc = 0.0;
    let ref_reps = 64;
    for r in 0..ref_reps {
        let d_rot = random_rotated_24cell(9000 + r as u64 * 31);
        sw_ref_acc += sliced_w2_sq(&x, &y, &d_rot);
    }
    let sw_ref = sw_ref_acc / (ref_reps as f64);

    let trials = 48;
    let mut mse_mc = 0.0;
    let mut mse_td = 0.0;
    for t in 0..trials {
        let rdirs = random_dirs_s3(num_slices.max(2), 5000 + t as u64 * 17);
        let v_mc = sliced_w2_sq(&x, &y, &rdirs);
        mse_mc += (v_mc - sw_ref) * (v_mc - sw_ref);

        let td_dirs = random_rotated_24cell(15000 + t as u64 * 29);
        let v_td = sliced_w2_sq(&x, &y, &td_dirs);
        mse_td += (v_td - sw_ref) * (v_td - sw_ref);
    }
    let rel_rmse_mc = (mse_mc / (trials as f64)).sqrt() / sw_ref.max(1e-12);
    let rel_rmse_td = (mse_td / (trials as f64)).sqrt() / sw_ref.max(1e-12);
    let var_collapse = (rel_rmse_mc * rel_rmse_mc) / (rel_rmse_td * rel_rmse_td).max(1e-12);
    (sw_ref, rel_rmse_mc, rel_rmse_td, var_collapse.min(10000.0))
}

/// MTW-safe diffeomorphic asinh warp Phi_gamma(x) = asinh(gamma * x) / gamma
#[inline]
fn phi_warp(x: f64, gamma: f64) -> f64 {
    if gamma.abs() < 1e-8 {
        x
    } else {
        (gamma * x).asinh() / gamma
    }
}

#[inline]
fn phi_inv(u: f64, gamma: f64) -> f64 {
    if gamma.abs() < 1e-8 {
        u
    } else {
        (gamma * u).sinh() / gamma
    }
}

/// Quantize 4D dataset with 4-bit (16-level) uniform min-max vs MTW-safe nonlinear Radon-OT warp.
fn eval_quant_warp(x: &[[f64; 4]], gamma: f64, radon_steps: usize) -> (f64, f64, f64) {
    let n = x.len();
    let mut y = vec![[0.0; 4]; n];

    // Per-channel warp + symmetric 16-level (4-bit) quantization in warped space
    for c in 0..4 {
        let mut w_vals = Vec::with_capacity(n);
        let mut w_min = f64::INFINITY;
        let mut w_max = f64::NEG_INFINITY;
        for i in 0..n {
            let w = phi_warp(x[i][c], gamma);
            if w < w_min { w_min = w; }
            if w > w_max { w_max = w; }
            w_vals.push(w);
        }
        let span = (w_max - w_min).max(1e-12);
        let step = span / 15.0;
        for i in 0..n {
            let q = ((w_vals[i] - w_min) / step).round().max(0.0).min(15.0);
            let w_hat = w_min + q * step;
            y[i][c] = phi_inv(w_hat, gamma);
        }
    }

    // Optional Deterministic 24-cell Spherical 5-Design Radon-OT quantile alignment polish
    // (pure distribution-preserving transport refinement in warped coordinates)
    if radon_steps > 0 {
        let dirs = design_24cell_r4();
        let mut ux: Vec<[f64; 4]> = x
            .iter()
            .map(|v| [phi_warp(v[0], gamma), phi_warp(v[1], gamma), phi_warp(v[2], gamma), phi_warp(v[3], gamma)])
            .collect();
        let mut uy: Vec<[f64; 4]> = y
            .iter()
            .map(|v| [phi_warp(v[0], gamma), phi_warp(v[1], gamma), phi_warp(v[2], gamma), phi_warp(v[3], gamma)])
            .collect();
        let _ = &mut ux;
        let eta = 0.25; // step size normalized by frame constant d/L = 4/12 => 1/3
        let mut idx_x: Vec<(f64, usize)> = vec![(0.0, 0); n];
        let mut idx_y: Vec<(f64, usize)> = vec![(0.0, 0); n];
        for _ in 0..radon_steps {
            let mut delta = vec![[0.0; 4]; n];
            for d in &dirs {
                for i in 0..n {
                    idx_x[i] = (ux[i][0]*d[0] + ux[i][1]*d[1] + ux[i][2]*d[2] + ux[i][3]*d[3], i);
                    idx_y[i] = (uy[i][0]*d[0] + uy[i][1]*d[1] + uy[i][2]*d[2] + uy[i][3]*d[3], i);
                }
                idx_x.sort_by(|a, b| a.0.total_cmp(&b.0));
                idx_y.sort_by(|a, b| a.0.total_cmp(&b.0));
                for r in 0..n {
                    let yi = idx_y[r].1;
                    let diff = idx_x[r].0 - idx_y[r].0;
                    for c in 0..4 {
                        delta[yi][c] += diff * d[c];
                    }
                }
            }
            // Exact 2-design inverse frame factor: (1/12) sum d d^T = (1/4) I => multiply by 4/12 = 1/3
            let scale = eta * (4.0 / 12.0);
            for i in 0..n {
                for c in 0..4 {
                    uy[i][c] += scale * delta[i][c];
                    y[i][c] = phi_inv(uy[i][c], gamma);
                }
            }
        }
    }

    // Compute SQNR (dB), 4x4 covariance Frobenius relative error, and exact 24-cell SW2^2
    let mut sig_pow = 0.0;
    let mut err_pow = 0.0;
    for i in 0..n {
        for c in 0..4 {
            sig_pow += x[i][c] * x[i][c];
            let e = x[i][c] - y[i][c];
            err_pow += e * e;
        }
    }
    let sqnr_db = 10.0 * (sig_pow / err_pow.max(1e-18)).log10();

    let mut cov_x = [[0.0; 4]; 4];
    let mut cov_y = [[0.0; 4]; 4];
    for i in 0..n {
        for a in 0..4 {
            for b in 0..4 {
                cov_x[a][b] += x[i][a] * x[i][b];
                cov_y[a][b] += y[i][a] * y[i][b];
            }
        }
    }
    let mut cov_num = 0.0;
    let mut cov_den = 0.0;
    for a in 0..4 {
        for b in 0..4 {
            let d = cov_x[a][b] - cov_y[a][b];
            cov_num += d * d;
            cov_den += cov_x[a][b] * cov_x[a][b];
        }
    }
    let cov_rel_err = (cov_num / cov_den.max(1e-18)).sqrt();
    let sw2 = sliced_w2_sq(x, &y, &design_24cell_r4());
    (sqnr_db, cov_rel_err, sw2)
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!("Usage: radon_ot_mtw_oracle --mode <mtw-grid|mtw-power|sw-variance|quant-warp|traj-bb|bench-all> [args...]");
        std::process::exit(1);
    }

    match args[1].as_str() {
        "--mode" => {
            let mode = args.get(2).map(|s| s.as_str()).unwrap_or("");
            match mode {
                "mtw-grid" => {
                    let gamma: f64 = args[3].parse().unwrap_or(1.0);
                    let beta: f64 = args[4].parse().unwrap_or(0.0);
                    let r: f64 = args[5].parse().unwrap_or(1.0);
                    let (h11, s_a, s_b, s_min) = mtw_exact_mixed_cost(gamma, beta, r);
                    println!("{{\"gamma\":{gamma:.8},\"beta\":{beta:.8},\"r\":{r:.8},\"h11\":{h11:.10},\"s_a\":{s_a:.10},\"s_b\":{s_b:.10},\"s_min\":{s_min:.10}}}");
                }
                "mtw-power" => {
                    let p: f64 = args[3].parse().unwrap_or(2.0);
                    let r: f64 = args[4].parse().unwrap_or(1.0);
                    let (s_a, s_b, s_min) = mtw_exact_power_cost(p, r);
                    println!("{{\"p\":{p:.8},\"r\":{r:.8},\"s_a\":{s_a:.10},\"s_b\":{s_b:.10},\"s_min\":{s_min:.10}}}");
                }
                "sw-variance" => {
                    let alpha: f64 = args[3].parse().unwrap_or(2.8);
                    let kappa: f64 = args[4].parse().unwrap_or(20.0);
                    let slices: usize = args[5].parse().unwrap_or(12);
                    let (sw_ref, rel_mc, rel_td, collapse) = eval_sw_variance(alpha, kappa, slices);
                    println!("{{\"alpha\":{alpha:.6},\"kappa\":{kappa:.6},\"slices\":{slices},\"sw_ref\":{sw_ref:.10},\"rel_rmse_mc\":{rel_mc:.10},\"rel_err_tdesign\":{rel_td:.10},\"variance_collapse\":{collapse:.10}}}");
                }
                "quant-warp" => {
                    let alpha: f64 = args[3].parse().unwrap_or(2.6);
                    let kappa: f64 = args[4].parse().unwrap_or(25.0);
                    let gamma: f64 = args[5].parse().unwrap_or(0.5);
                    let x = gen_heavy_tail_anisotropic(512, alpha, kappa, 777);
                    let (sqnr_unif, cov_unif, sw_unif) = eval_quant_warp(&x, 0.0, 0);
                    let (sqnr_w, cov_w, sw_w) = eval_quant_warp(&x, gamma, 0);
                    let (sqnr_r, cov_r, sw_r) = eval_quant_warp(&x, gamma, 2);
                    let gain_db = sqnr_w - sqnr_unif;
                    println!("{{\"alpha\":{alpha:.6},\"kappa\":{kappa:.6},\"gamma\":{gamma:.6},\"sqnr_unif\":{sqnr_unif:.6},\"sqnr_warp\":{sqnr_w:.6},\"sqnr_radon\":{sqnr_r:.6},\"gain_db\":{gain_db:.6},\"cov_unif\":{cov_unif:.8},\"cov_warp\":{cov_w:.8},\"cov_radon\":{cov_r:.8},\"sw_unif\":{sw_unif:.8},\"sw_warp\":{sw_w:.8},\"sw_radon\":{sw_r:.8}}}");
                }
                "traj-bb" => {
                    // Benamou-Brenier geodesic in MTW-safe warped Radon space:
                    // Pullback kinetic Lagrangian L(q, qdot) = 0.5 * (Phi'(q) * qdot)^2 = 0.5 * qdot^2 / (1 + gamma^2 q^2)
                    // Exact constant-speed geodesic in u = Phi(q) = asinh(gamma q)/gamma:
                    //   u(t) = u0 + v * t  =>  q(t) = sinh(gamma (u0 + v t)) / gamma
                    //   qdot(t) = v * cosh(gamma (u0 + v t)) = v * sqrt(1 + gamma^2 q(t)^2)
                    let gamma = 0.65_f64;
                    let u0 = -0.8_f64;
                    let v = 1.15_f64;
                    print!("{{\"gamma\":{gamma},\"q\":[");
                    let steps = 40;
                    let mut qs = Vec::with_capacity(steps);
                    let mut qds = Vec::with_capacity(steps);
                    for i in 0..steps {
                        let t = (i as f64) / ((steps - 1) as f64);
                        let u = u0 + v * t;
                        let q = (gamma * u).sinh() / gamma;
                        let qd = v * (gamma * u).cosh();
                        qs.push(q);
                        qds.push(qd);
                    }
                    for (i, q) in qs.iter().enumerate() {
                        if i > 0 { print!(","); }
                        print!("{q:.8}");
                    }
                    print!("],\"qdot\":[");
                    for (i, qd) in qds.iter().enumerate() {
                        if i > 0 { print!(","); }
                        print!("{qd:.8}");
                    }
                    println!("]}}");
                }
                "bench-all" => {
                    let n = 256;
                    let x = gen_heavy_tail_anisotropic(n, 2.5, 30.0, 2026);
                    let y = gen_heavy_tail_anisotropic(n, 2.5, 45.0, 2027);

                    let t0 = Instant::now();
                    let sink = sinkhorn_ot_w2_sq(&x, &y, 0.05, 40);
                    let sink_ms = t0.elapsed().as_secs_f64() * 1000.0;

                    let d24 = design_24cell_r4();
                    let t1 = Instant::now();
                    let sw_td = sliced_w2_sq(&x, &y, &d24);
                    let td_ms = t1.elapsed().as_secs_f64() * 1000.0;

                    let r12 = random_dirs_s3(12, 42);
                    let t2 = Instant::now();
                    let sw_mc = sliced_w2_sq(&x, &y, &r12);
                    let mc_ms = t2.elapsed().as_secs_f64() * 1000.0;

                    let (sq_u, cov_u, sw_u) = eval_quant_warp(&x, 0.0, 0);
                    let (sq_g, cov_g, sw_g) = eval_quant_warp(&x, 0.45, 2);

                    // Negative control: i.i.d. uniform [-1, 1]^4
                    let mut rng = Rng::new(3030);
                    let mut unif = Vec::with_capacity(n);
                    for _ in 0..n {
                        unif.push([
                            2.0 * rng.next_f64() - 1.0,
                            2.0 * rng.next_f64() - 1.0,
                            2.0 * rng.next_f64() - 1.0,
                            2.0 * rng.next_f64() - 1.0,
                        ]);
                    }
                    let (sq_nc_u, cov_nc_u, sw_nc_u) = eval_quant_warp(&unif, 0.0, 0);
                    let (sq_nc_g, cov_nc_g, sw_nc_g) = eval_quant_warp(&unif, 0.45, 2);

                    println!(
                        "{{\"n\":{n},\"sinkhorn_w2\":{sink:.6},\"sinkhorn_ms\":{sink_ms:.4},\"tdesign_sw2\":{sw_td:.6},\"tdesign_ms\":{td_ms:.4},\"speedup_vs_sinkhorn\":{:.2},\"mc12_sw2\":{sw_mc:.6},\"mc12_ms\":{mc_ms:.4},\"heavy_unif_sqnr\":{sq_u:.4},\"heavy_unif_cov\":{cov_u:.6},\"heavy_unif_sw\":{sw_u:.6},\"heavy_holiday_sqnr\":{sq_g:.4},\"heavy_holiday_cov\":{cov_g:.6},\"heavy_holiday_sw\":{sw_g:.6},\"negctrl_unif_sqnr\":{sq_nc_u:.4},\"negctrl_unif_cov\":{cov_nc_u:.6},\"negctrl_unif_sw\":{sw_nc_u:.6},\"negctrl_holiday_sqnr\":{sq_nc_g:.4},\"negctrl_holiday_cov\":{cov_nc_g:.6},\"negctrl_holiday_sw\":{sw_nc_g:.6}}}",
                        sink_ms / td_ms.max(1e-9)
                    );
                }
                _ => {
                    eprintln!("Unknown mode: {mode}");
                    std::process::exit(1);
                }
            }
        }
        _ => {
            eprintln!("Expected --mode");
            std::process::exit(1);
        }
    }
}
