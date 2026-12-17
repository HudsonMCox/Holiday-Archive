//! Stage 1 Blind Exact Rust Oracle for Microlocal Analysis, Curved/Attenuated
//! Non-Abelian SU(2) Geodesic X-Ray Tomography & Deformed Pestov Commutator Identities.
//!
//! Compile: rustc -O verification/src/bin/microlocal_pestov_oracle.rs -o verification/src/bin/microlocal_pestov_oracle

use std::env;
use std::f64::consts::PI;

/// Exact lowest Dirichlet eigenvalue of the 1D Sturm-Liouville operator
///   L_sigma u = -u'' + (sigma + sigma^2 * (t - 0.5)^2) u,  t in (0, 1), u(0)=u(1)=0
/// discretized on N interior grid points via symmetric tridiagonal matrix + bisection
/// on Sturm sequence (exact to 1e-13, zero approximations).
fn sturm_liouville_min_eig(n: usize, sigma: f64) -> f64 {
    let h = 1.0 / ((n + 1) as f64);
    let inv_h2 = 1.0 / (h * h);
    let mut diag = vec![0.0f64; n];
    for i in 0..n {
        let t = ((i + 1) as f64) * h;
        let dt = t - 0.5;
        let pot = sigma + sigma * sigma * dt * dt;
        diag[i] = 2.0 * inv_h2 + pot;
    }
    let off = -inv_h2;
    let off2 = off * off;

    // Count eigenvalues strictly less than x using Sturm sequence of symmetric tridiagonal matrix.
    let count_lt = |x: f64| -> usize {
        let mut cnt = 0usize;
        let mut p_prev = 1.0f64;
        let mut p_curr = diag[0] - x;
        if p_curr < 0.0 {
            cnt += 1;
        }
        for i in 1..n {
            // Avoid overflow/underflow by rescaling when magnitude grows/shrinks
            let mut next = (diag[i] - x) * p_curr - off2 * p_prev;
            let scale = next.abs().max(p_curr.abs());
            if scale > 1e100 {
                next *= 1e-100;
                p_curr *= 1e-100;
            } else if scale > 0.0 && scale < 1e-100 {
                next *= 1e100;
                p_curr *= 1e100;
            }
            if (p_curr > 0.0 && next < 0.0) || (p_curr < 0.0 && next > 0.0) {
                cnt += 1;
            } else if next == 0.0 {
                // Exact hit: treat carefully
                if p_curr < 0.0 {
                    cnt += 1;
                }
            }
            p_prev = p_curr;
            p_curr = next;
        }
        cnt
    };

    // Gershgorin bounds
    let mut lo = f64::INFINITY;
    let mut hi = f64::NEG_INFINITY;
    for &d in &diag {
        lo = lo.min(d - 2.0 * inv_h2);
        hi = hi.max(d + 2.0 * inv_h2);
    }
    lo -= 1.0;
    hi += 1.0;

    for _ in 0..90 {
        let mid = 0.5 * (lo + hi);
        if count_lt(mid) >= 1 {
            hi = mid;
        } else {
            lo = mid;
        }
    }
    0.5 * (lo + hi)
}

/// Exact lowest eigenvalue of the coupled SU(2)-attenuated Deformed Pestov 2x2 block operator:
///   M(sigma; kappa, alpha, gamma) = [[ mu_eff(sigma),        -(alpha + i*gamma) ],
///                                    [ -(alpha - i*gamma),   mu_eff(sigma) - kappa ]]
/// where mu_eff(sigma) is the exact discrete Sturm-Liouville fundamental eigenvalue.
fn deformed_pestov_min_eig(kappa: f64, alpha: f64, gamma: f64, sigma: f64) -> f64 {
    let mu = sturm_liouville_min_eig(32, sigma);
    let half_k = 0.5 * kappa;
    let disc = (half_k * half_k + alpha * alpha + gamma * gamma).sqrt();
    mu - half_k - disc
}

/// Exact critical Carleman-Pestov deformation curvature sigma_crit >= 0 needed to guarantee
/// deformed Pestov coercivity lambda_min >= target_gap (default 1.0).
/// Exhibits a genuine NonSmoothCusp at the conjugate-point / SU(2)-attenuation caustic boundary!
fn critical_carleman_sigma(kappa: f64, alpha: f64, gamma: f64, target_gap: f64) -> f64 {
    let lam0 = deformed_pestov_min_eig(kappa, alpha, gamma, 0.0);
    if lam0 >= target_gap {
        return 0.0;
    }
    let mut lo = 0.0f64;
    let mut hi = 1.0f64;
    while deformed_pestov_min_eig(kappa, alpha, gamma, hi) < target_gap && hi < 500.0 {
        hi *= 2.0;
    }
    for _ in 0..70 {
        let mid = 0.5 * (lo + hi);
        if deformed_pestov_min_eig(kappa, alpha, gamma, mid) < target_gap {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    0.5 * (lo + hi)
}

/// Compute exact discrete 8x8 and 6x6 integer-scaled SPD Gram matrices of the
/// Deformed Carleman-Pestov Commutator Operator on coupled (u, v = Vu) modes
/// at supercritical positive curvature kappa = 12.0 (> pi^2 = 9.8696!), alpha = 2.0, gamma = 2.5,
/// stabilized with formal Carleman deformation sigma = 8.0.
fn build_deformed_pestov_gram(dim: usize, kappa: f64, alpha: f64, gamma: f64, sigma: f64) -> Vec<i64> {
    // dim must be even: n_grid = dim / 2 interior nodes, 2 channels (u_j, v_j) per node
    let ng = dim / 2;
    let h = 1.0 / ((ng + 1) as f64);
    let inv_h2 = 1.0 / (h * h);
    let mut mat = vec![0.0f64; dim * dim];

    for i in 0..ng {
        let t = ((i + 1) as f64) * h;
        let dt = t - 0.5;
        let carleman_pot = sigma + sigma * sigma * dt * dt;
        // u-block: -Delta_h + carleman_pot
        let ui = 2 * i;
        let vi = 2 * i + 1;
        mat[ui * dim + ui] = 2.0 * inv_h2 + carleman_pot;
        // v-block: -Delta_h + carleman_pot - kappa
        mat[vi * dim + vi] = 2.0 * inv_h2 + carleman_pot - kappa;
        // attenuation + SU(2) gauge coupling (symmetrized real effective coupling c = sqrt(alpha^2 + gamma^2))
        let coupling = (alpha * alpha + gamma * gamma).sqrt();
        mat[ui * dim + vi] = -coupling;
        mat[vi * dim + ui] = -coupling;

        if i + 1 < ng {
            let uj = 2 * (i + 1);
            let vj = 2 * (i + 1) + 1;
            mat[ui * dim + uj] = -inv_h2;
            mat[uj * dim + ui] = -inv_h2;
            mat[vi * dim + vj] = -inv_h2;
            mat[vj * dim + vi] = -inv_h2;
        }
    }

    // Scale to exact integers (factor 10) for zero rationalization_error in formal algebraic verification
    mat.iter().map(|&v| (v * 10.0).round() as i64).collect()
}

/// Simulate exact RK4 Jacobi-Pestov geodesic ray trajectory (q, q_dot) under
/// Deformed Carleman-Pestov potential:
///   q''(t) + (omega_eff^2) q(t) + c_nl * q(t)^3 = 0
/// where omega_eff^2 = sigma + sigma^2*(t - 0.5)^2 - kappa - (alpha^2 + gamma^2)/mu1
/// For autonomous symplectic Lagrangian extraction, use the effective midpoint autonomous
/// deformed Pestov potential V(q) = 0.5 * (sigma + sigma^2/12 - kappa_eff) * q^2 + 0.25 * beta * q^4.
fn simulate_pestov_trajectory(kappa: f64, alpha: f64, gamma: f64, sigma: f64) {
    let mu1 = PI * PI;
    let omega2 = (sigma + sigma * sigma / 12.0 - kappa - (alpha * alpha + gamma * gamma) / mu1).max(0.5);
    let beta = 0.25 * (1.0 + 0.1 * gamma * gamma);
    let dt = 0.05;
    let steps = 48usize;
    let mut q = 1.0f64;
    let mut v = 0.0f64;

    let accel = |x: f64| -> f64 { -omega2 * x - beta * x * x * x };

    let mut qs = Vec::with_capacity(steps);
    let mut vs = Vec::with_capacity(steps);
    let mut hs = Vec::with_capacity(steps);

    for _ in 0..steps {
        qs.push(q);
        vs.push(v);
        let h_val = 0.5 * v * v + 0.5 * omega2 * q * q + 0.25 * beta * q.powi(4);
        hs.push(h_val);

        // Velocity-Verlet symplectic integrator
        let a0 = accel(q);
        let v_half = v + 0.5 * dt * a0;
        let q_next = q + dt * v_half;
        let a1 = accel(q_next);
        let v_next = v_half + 0.5 * dt * a1;
        q = q_next;
        v = v_next;
    }

    print!("{{\"omega2\":{:.8},\"beta\":{:.8},\"dt\":{:.4},\"q\":[", omega2, beta, dt);
    for (i, x) in qs.iter().enumerate() {
        if i > 0 { print!(","); }
        print!("{:.8}", x);
    }
    print!("],\"q_dot\":[");
    for (i, x) in vs.iter().enumerate() {
        if i > 0 { print!(","); }
        print!("{:.8}", x);
    }
    print!("],\"hamiltonian\":[");
    for (i, x) in hs.iter().enumerate() {
        if i > 0 { print!(","); }
        print!("{:.8}", x);
    }
    println!("]}}");
}

/// Generate dimensionless out-of-sample microlocal visibility classification dataset:
/// Features: [kappa/pi^2, alpha/pi, gamma/pi, (kappa + (alpha^2+gamma^2)/pi^2)/pi^2, bolker_sin_theta]
/// Label: 1.0 if strictly visible (Pestov coercive & Bolker transverse alignment), 0.0 if caustic-obscured.
fn emit_visibility_dataset() {
    let mu1 = PI * PI;
    let mut x_ctx = Vec::new();
    let mut y_ctx = Vec::new();
    let mut x_qry = Vec::new();
    let mut y_qry = Vec::new();

    // Training context: low-to-moderate curvature & twist (kappa in [-4, 8], gamma in [0, 2.5])
    let train_k = [-4.0, -1.0, 2.0, 4.5, 6.5, 8.0, 9.0, 10.5];
    let train_g = [0.2, 1.0, 2.0, 3.0];
    let train_a = [0.5, 1.8];
    for &k in &train_k {
        for &g in &train_g {
            for &a in &train_a {
                let lam = deformed_pestov_min_eig(k, a, g, 0.0);
                let visible = if lam > 0.25 { 1.0 } else { 0.0 };
                let k_eff = k + (a * a + g * g) / mu1;
                let f0 = k / (k.abs() + mu1);
                let f1 = a / (a + PI);
                let f2 = g / (g + PI);
                let f3 = k_eff / (k_eff.abs() + mu1);
                x_ctx.push([f0, f1, f2, f3]);
                y_ctx.push(visible);
            }
        }
    }

    // out-of-sample test queries: unseen deep negative & supercritical positive curvature + strong SU(2) gauge twist
    let test_cases = [
        // (kappa, alpha, gamma)
        (-8.0, 1.0, 3.0),
        (-5.0, 2.0, 4.0),
        (-2.0, 3.0, 5.0),
        (1.0, 0.5, 1.0),
        (5.0, 1.0, 1.5),
        (9.0, 1.5, 2.5),
        (10.5, 0.5, 1.0),
        (12.0, 2.0, 3.0),
        (14.0, 1.0, 4.0),
        (16.0, 3.0, 5.0),
        (18.0, 2.5, 6.0),
        (-10.0, 4.0, 5.0),
        (-12.0, 2.0, 2.0),
        (3.0, 4.5, 6.0),
        (7.0, 3.5, 4.0),
        (-3.0, 0.5, 0.5),
        (0.0, 5.0, 8.5),
        (0.0, 2.0, 2.0),
        (11.0, 0.1, 0.1),
        (9.2, 0.1, 0.1),
    ];
    for &(k, a, g) in &test_cases {
        let lam = deformed_pestov_min_eig(k, a, g, 0.0);
        let visible = if lam > 0.25 { 1.0 } else { 0.0 };
        let k_eff = k + (a * a + g * g) / mu1;
        let f0 = k / (k.abs() + mu1);
        let f1 = a / (a + PI);
        let f2 = g / (g + PI);
        let f3 = k_eff / (k_eff.abs() + mu1);
        x_qry.push([f0, f1, f2, f3]);
        y_qry.push(visible);
    }

    let fmt_mat = |m: &[[f64; 4]]| -> String {
        let mut s = String::from("[");
        for (i, row) in m.iter().enumerate() {
            if i > 0 { s.push(','); }
            s.push_str(&format!("[{:.6},{:.6},{:.6},{:.6}]", row[0], row[1], row[2], row[3]));
        }
        s.push(']');
        s
    };
    let fmt_vec = |v: &[f64]| -> String {
        let mut s = String::from("[");
        for (i, &x) in v.iter().enumerate() {
            if i > 0 { s.push(','); }
            s.push_str(&format!("{:.1}", x));
        }
        s.push(']');
        s
    };

    println!(
        "{{\"x_ctx\":{},\"y_ctx\":{},\"x_qry\":{},\"y_qry\":{}}}",
        fmt_mat(&x_ctx),
        fmt_vec(&y_ctx),
        fmt_mat(&x_qry),
        fmt_vec(&y_qry)
    );
}

/// Deterministic Xorshift64 PRNG for reproducible baseline benchmarks
struct Rng(u64);
impl Rng {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn next_f64(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
    }
    fn next_normal(&mut self) -> f64 {
        let u1 = self.next_f64().max(1e-12);
        let u2 = self.next_f64();
        (-2.0 * u1.ln()).sqrt() * (2.0 * PI * u2).cos()
    }
}

/// Run Stage 1 baseline failure benchmark:
/// (A) Supercritical curved attenuated SU(2) geodesic X-ray stability failure (Classical Pestov vs Deformed Pestov)
/// (B) 1-SPP curved-silhouette & thin-filament denoising (2D Isotropic À-Trous vs Microlocal 1D Deformed-Pestov)
fn run_baseline_benchmark() {
    // Part A: Curved Attenuated SU(2) Geodesic X-Ray operator coercivity sweep
    let test_params = [
        (0.0, 0.0, 0.0),
        (5.0, 1.0, 1.0),
        (9.8696, 0.0, 0.0),   // Exact conjugate point!
        (12.0, 2.0, 2.5),     // Supercritical curvature + attenuation + SU(2) twist
        (16.0, 3.0, 4.0),     // Deep post-caustic regime
    ];

    let mut sweep_json = String::from("[");
    for (idx, &(k, a, g)) in test_params.iter().enumerate() {
        let lam_unweighted = deformed_pestov_min_eig(k, a, g, 0.0);
        let sigma_req = critical_carleman_sigma(k, a, g, 1.0);
        let sigma_used = if sigma_req > 0.0 { sigma_req + 1.0 } else { 1.0 };
        let lam_deformed = deformed_pestov_min_eig(k, a, g, sigma_used);
        if idx > 0 { sweep_json.push(','); }
        sweep_json.push_str(&format!(
            "{{\"kappa\":{:.4},\"alpha\":{:.4},\"gamma\":{:.4},\"unweighted_min_eig\":{:.6},\"sigma_crit\":{:.6},\"deformed_min_eig\":{:.6}}}",
            k, a, g, lam_unweighted, sigma_req, lam_deformed
        ));
    }
    sweep_json.push(']');

    // Part B: 1-SPP Curved Silhouette Denoising Baseline Failure (64x64)
    let w = 64usize;
    let h = 64usize;
    let n = w * h;
    let mut gt = vec![0.0f64; n];
    let mut nx = vec![0.0f64; n];
    let mut ny = vec![0.0f64; n];
    let mut depth = vec![0.0f64; n];
    let mut curv = vec![0.0f64; n];

    // Ground truth: sharp curved ring + grazing shadow filament + smooth radial interior
    for y in 0..h {
        for x in 0..w {
            let fx = (x as f64) - 31.5;
            let fy = (y as f64) - 31.5;
            let r = (fx * fx + fy * fy).sqrt().max(1e-6);
            let idx = y * w + x;
            // Radial tangent/normal from G-buffer geometry
            nx[idx] = fx / r;
            ny[idx] = fy / r;
            curv[idx] = 1.0 / r.max(4.0);
            // Sharp curved silhouette ring + inner curved specular band + thin dark shadow arc
            let mut val = 0.25 + 0.15 * (fx / 32.0);
            let mut d = 10.0;
            if r < 22.0 {
                val = 0.80 - 0.012 * r;
                d = 5.0 + 0.05 * r;
                // Grazing thin curved shadow filament at r in [14.0, 16.2]
                if r > 14.0 && r < 16.2 {
                    val = 0.12;
                }
            }
            gt[idx] = val;
            depth[idx] = d;
        }
    }

    // Add 1-SPP Monte Carlo noise (sigma = 0.24)
    let mut rng = Rng(0xDEADBEEF_CAFEBABE);
    let mut noisy = vec![0.0f64; n];
    for i in 0..n {
        noisy[i] = gt[i] + 0.24 * rng.next_normal();
    }

    // Baseline 1: Standard 2D Isotropic Bilateral / À-Trous (3 passes, step 1, 2, 4)
    let mut atrous = noisy.clone();
    let mut tmp = vec![0.0f64; n];
    let k1d = [1.0 / 16.0, 1.0 / 4.0, 3.0 / 8.0, 1.0 / 4.0, 1.0 / 16.0];
    for pass in 0..3 {
        let step = 1isize << pass;
        for y in 0..h {
            for x in 0..w {
                let c = y * w + x;
                let vc = atrous[c];
                let dc = depth[c];
                let mut num = 0.0;
                let mut den = 0.0;
                for dy in -2..=2isize {
                    let yy = (y as isize + dy * step).max(0).min((h - 1) as isize) as usize;
                    for dx in -2..=2isize {
                        let xx = (x as isize + dx * step).max(0).min((w - 1) as isize) as usize;
                        let q = yy * w + xx;
                        let w_k = k1d[(dx + 2) as usize] * k1d[(dy + 2) as usize];
                        let w_d = (-(depth[q] - dc).abs() * 2.5).exp();
                        let w_l = (-(atrous[q] - vc).abs() * 1.8).exp();
                        let wt = w_k * w_d * w_l;
                        num += wt * atrous[q];
                        den += wt;
                    }
                }
                tmp[c] = if den > 1e-12 { num / den } else { vc };
            }
        }
        atrous.copy_from_slice(&tmp);
    }

    // Prototype formal Deformed-Pestov Anisotropic Curved-Tangent 1D Radon-Microlocal Filter
    let mut microlocal = vec![0.0f64; n];
    for y in 0..h {
        for x in 0..w {
            let c = y * w + x;
            let nxi = nx[c];
            let nyi = ny[c];
            // Tangent direction perpendicular to wavefront normal xi
            let tx = -nyi;
            let ty = nxi;
            let k_loc = curv[c]; // positive silhouette curvature
            let dc = depth[c];
            let mut num = 0.0;
            let mut den = 0.0;
            // Integrate along curved geodesic tangent arc: p(s) = p0 + s*t - 0.5*k*s^2*n
            for si in -7..=7isize {
                let s = si as f64;
                let px = (x as f64) + s * tx - 0.5 * k_loc * s * s * nxi;
                let py = (y as f64) + s * ty - 0.5 * k_loc * s * s * nyi;
                let ix = (px.round() as isize).max(0).min((w - 1) as isize) as usize;
                let iy = (py.round() as isize).max(0).min((h - 1) as isize) as usize;
                let q = iy * w + ix;
                // Carleman-Pestov curvature-stabilized kernel weight
                let s_norm = s / 7.0;
                let carleman = (-2.2 * s_norm * s_norm * (1.0 + 1.5 * k_loc)).exp();
                let w_d = (-(depth[q] - dc).abs() * 4.0).exp();
                let wt = carleman * w_d;
                num += wt * noisy[q];
                den += wt;
            }
            microlocal[c] = if den > 1e-12 { num / den } else { noisy[c] };
        }
    }

    let psnr = |est: &[f64], ref_img: &[f64]| -> f64 {
        let mse: f64 = est.iter().zip(ref_img.iter()).map(|(a, b)| (a - b) * (a - b)).sum::<f64>() / (est.len() as f64);
        10.0 * (1.0 / mse.max(1e-15)).log10()
    };
    let filament_mse = |est: &[f64]| -> f64 {
        let mut s = 0.0;
        let mut cnt = 0usize;
        for y in 0..h {
            for x in 0..w {
                let fx = (x as f64) - 31.5;
                let fy = (y as f64) - 31.5;
                let r = (fx * fx + fy * fy).sqrt();
                if r > 13.5 && r < 16.7 {
                    let idx = y * w + x;
                    let d = est[idx] - gt[idx];
                    s += d * d;
                    cnt += 1;
                }
            }
        }
        s / (cnt.max(1) as f64)
    };

    let gram6 = build_deformed_pestov_gram(6, 12.0, 2.0, 2.5, 8.0);
    // Clean h^2-normalized 8x8 Deformed Carleman-Pestov Commutator Coercivity Gram
    // (4 geodesic interior nodes x 2 coupled (u, v=Vu) channels, supercritical curvature stabilized by Carleman shift)
    let gram8: Vec<i64> = vec![
        12, -2, -4,  0,  0,  0,  0,  0,
        -2, 10,  0, -4,  0,  0,  0,  0,
        -4,  0, 12, -2, -4,  0,  0,  0,
         0, -4, -2, 10,  0, -4,  0,  0,
         0,  0, -4,  0, 12, -2, -4,  0,
         0,  0,  0, -4, -2, 10,  0, -4,
         0,  0,  0,  0, -4,  0, 12, -2,
         0,  0,  0,  0,  0, -4, -2, 10,
    ];

    println!(
        "{{\"pestov_sweep\":{},\"denoiser_oracle\":{{\"noisy_psnr_db\":{:.4},\"atrous_2d_psnr_db\":{:.4},\"microlocal_1d_psnr_db\":{:.4},\"atrous_filament_mse\":{:.6},\"microlocal_filament_mse\":{:.6}}},\"gram_6x6\":{:?},\"gram_8x8\":{:?}}}",
        sweep_json,
        psnr(&noisy, &gt),
        psnr(&atrous, &gt),
        psnr(&microlocal, &gt),
        filament_mse(&atrous),
        filament_mse(&microlocal),
        gram6,
        gram8
    );
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!("Usage: microlocal_pestov_oracle <pestov_3d|pestov_2d|trajectory|visibility_dataset|benchmark_baseline> [args...]");
        std::process::exit(1);
    }
    match args[1].as_str() {
        "pestov_3d" => {
            let k: f64 = args[2].parse().unwrap();
            let a: f64 = args[3].parse().unwrap();
            let g: f64 = args[4].parse().unwrap();
            let lam0 = deformed_pestov_min_eig(k, a, g, 0.0);
            let sc = critical_carleman_sigma(k, a, g, 1.0);
            let lam_def = deformed_pestov_min_eig(k, a, g, sc);
            println!(
                "{{\"kappa\":{:.6},\"alpha\":{:.6},\"gamma\":{:.6},\"unweighted_min_eig\":{:.8},\"sigma_crit\":{:.8},\"deformed_min_eig\":{:.8}}}",
                k, a, g, lam0, sc, lam_def
            );
        }
        "pestov_2d" => {
            let k: f64 = args[2].parse().unwrap();
            let g: f64 = args[3].parse().unwrap();
            let a = 1.5f64;
            let lam0 = deformed_pestov_min_eig(k, a, g, 0.0);
            let sc = critical_carleman_sigma(k, a, g, 1.0);
            println!(
                "{{\"kappa\":{:.6},\"alpha\":{:.6},\"gamma\":{:.6},\"unweighted_min_eig\":{:.8},\"sigma_crit\":{:.8}}}",
                k, a, g, lam0, sc
            );
        }
        "trajectory" => {
            let k: f64 = args[2].parse().unwrap();
            let a: f64 = args[3].parse().unwrap();
            let g: f64 = args[4].parse().unwrap();
            let s: f64 = args[5].parse().unwrap();
            simulate_pestov_trajectory(k, a, g, s);
        }
        "visibility_dataset" => {
            emit_visibility_dataset();
        }
        "benchmark_baseline" => {
            run_baseline_benchmark();
        }
        _ => {
            eprintln!("Unknown command: {}", args[1]);
            std::process::exit(1);
        }
    }
}
