// Stage 1 (Round 3): Blind Exact Rust Oracle for Fokker-Planck & Langevin Diffusion Geometry,
// Bakry-Emery Log-Sobolev Contraction, Kramers Exponential-Barrier Trapping & Non-Reversible
// Antisymmetric Curl-Drift Acceleration (STRICTLY ZERO Twistor Theory).
//
// Compile & run:
//   rustc -O verification/src/bin/fokker_planck_langevin_oracle.rs -o /tmp/fokker_planck_langevin_oracle && /tmp/fokker_planck_langevin_oracle

use std::f64::consts::PI;

#[derive(Clone, Copy)]
struct DetRng {
    state: u64,
}

impl DetRng {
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
    fn next_gauss(&mut self) -> f64 {
        let u1 = self.next_f64().max(1e-12);
        let u2 = self.next_f64();
        (-2.0 * u1.ln()).sqrt() * (2.0 * PI * u2).cos()
    }
}

// =========================================================================
// 1. Exact Anisotropic Gaussian Non-Reversible Curl-Drift Spectral Gap
// =========================================================================

/// For V(x,y) = 0.5*(a*x^2 + b*y^2) and B_gamma = (I + gamma*J) diag(a, b):
/// Eigenvalues satisfy lambda^2 - (a+b)*lambda + (1 + gamma^2)*a*b = 0.
/// Returns (spectral_gap_re, critical_gamma_star, gap_speedup_over_rev, var_reduction_factor).
fn anisotropic_nonrev_spectrum(a: f64, b: f64, gamma: f64) -> (f64, f64, f64, f64) {
    let disc = (b - a) * (b - a) - 4.0 * gamma * gamma * a * b;
    let gap = if disc >= 0.0 {
        0.5 * (a + b - disc.sqrt())
    } else {
        0.5 * (a + b)
    };
    let gamma_star = (b - a).abs() / (2.0 * (a * b).sqrt());
    let rev_gap = a.min(b);
    let speedup = gap / rev_gap;
    // Exact Schur-complement variance reduction on stationary quadratic observable:
    // For v = (1, 0)^T (slow mode), V_rev = 1/a, V_nonrev = (b) / (a*b + gamma^2*a*b) = 1 / (a*(1 + gamma^2))
    // Wait: let's compute exact integrated autocorrelation time (IACT) of x_t for dX = -B X dt + sqrt(2) dW!
    // Stationary cov Sigma = diag(1/a, 1/b).
    // Asymptotic variance of empirical mean of x_t is 2 * (B^{-1} Sigma)_{00}
    // B^{-1} = 1/((1+gamma^2)*a*b) * [[b, gamma*b], [-gamma*a, a]].
    // (B^{-1} Sigma)_{00} = b / ((1+gamma^2)*a*b) * (1/a) = 1 / (a^2 * (1 + gamma^2))!
    // Wait: compare to reversible gamma=0: (B_0^{-1} Sigma)_{00} = 1 / a^2!
    // So asymptotic variance shrinks by EXACTLY (1 + gamma^2)!!
    let var_reduction = 1.0 + gamma * gamma;
    (gap, gamma_star, speedup, var_reduction)
}

/// Exact 2D Fokker-Planck KL divergence along Gaussian flow dX = -B X dt + sqrt(2/beta) dW:
/// Mean mu(t) = exp(-t B) mu_0, Cov C(t) satisfies dC/dt = -B C - C B^T + (2/beta) I,
/// Target pi = N(0, (1/beta) diag(1/a, 1/b)).
/// Verifies EXACT Bakry-Emery exponential KL decay D_KL(mu_t || pi) <= exp(-2*rho*t) D_KL(mu_0 || pi)
/// AND exact acceleration by non-reversible curl drift gamma > 0!
fn gaussian_kl_mixing_exact(a: f64, b: f64, beta: f64, gamma: f64, t_end: f64, steps: usize) -> (f64, f64, f64, f64) {
    let dt = t_end / (steps as f64);
    let b00 = a;
    let b01 = -gamma * b;
    let b10 = gamma * a;
    let b11 = b;
    // Initial distribution offset on slow x-axis: mu0 = (3.0, 0.2), C0 = diag(0.25, 0.25)
    let mut m0 = 3.0_f64;
    let mut m1 = 0.2_f64;
    let mut c00 = 0.25_f64;
    let mut c01 = 0.0_f64;
    let mut c11 = 0.25_f64;

    let kl_fn = |x0: f64, x1: f64, s00: f64, s01: f64, s11: f64| -> f64 {
        // KL(N(m, S) || N(0, Sigma_pi)), Sigma_pi^{-1} = beta * diag(a, b)
        let det_s = (s00 * s11 - s01 * s01).max(1e-30);
        let det_pi = 1.0 / (beta * beta * a * b);
        let tr_term = beta * (a * s00 + b * s11);
        let quad_term = beta * (a * x0 * x0 + b * x1 * x1);
        0.5 * (tr_term + quad_term - 2.0 + (det_pi / det_s).ln())
    };
    let kl0 = kl_fn(m0, m1, c00, c01, c11);
    let rho = a.min(b); // exact Bakry-Emery curvature lower bound (nabla^2 V >= rho I)
    let mut max_be_violation = 0.0_f64;

    // RK4 integration of exact moment ODEs (dm/dt = -B m, dC/dt = -B C - C B^T + (2/beta) I)
    let rhs = |s: [f64; 5]| -> [f64; 5] {
        let dm0 = -(b00 * s[0] + b01 * s[1]);
        let dm1 = -(b10 * s[0] + b11 * s[1]);
        // B C:
        let bc00 = b00 * s[2] + b01 * s[3];
        let bc01 = b00 * s[3] + b01 * s[4];
        let bc10 = b10 * s[2] + b11 * s[3];
        let bc11 = b10 * s[3] + b11 * s[4];
        let dc00 = -2.0 * bc00 + 2.0 / beta;
        let dc01 = -(bc01 + bc10);
        let dc11 = -2.0 * bc11 + 2.0 / beta;
        [dm0, dm1, dc00, dc01, dc11]
    };

    let mut st = [m0, m1, c00, c01, c11];
    for step in 1..=steps {
        let k1 = rhs(st);
        let mut s2 = [0.0; 5];
        for i in 0..5 { s2[i] = st[i] + 0.5 * dt * k1[i]; }
        let k2 = rhs(s2);
        let mut s3 = [0.0; 5];
        for i in 0..5 { s3[i] = st[i] + 0.5 * dt * k2[i]; }
        let k3 = rhs(s3);
        let mut s4 = [0.0; 5];
        for i in 0..5 { s4[i] = st[i] + dt * k3[i]; }
        let k4 = rhs(s4);
        for i in 0..5 {
            st[i] += (dt / 6.0) * (k1[i] + 2.0 * k2[i] + 2.0 * k3[i] + k4[i]);
        }
        let t = (step as f64) * dt;
        let kl_t = kl_fn(st[0], st[1], st[2], st[3], st[4]);
        let be_bound = kl0 * (-2.0 * rho * t).exp();
        if kl_t > be_bound {
            let viol = kl_t - be_bound;
            if viol > max_be_violation {
                max_be_violation = viol;
            }
        }
    }
    m0 = st[0]; m1 = st[1]; c00 = st[2]; c01 = st[3]; c11 = st[4];
    let kl_end = kl_fn(m0, m1, c00, c01, c11);
    // Stationary invariance check: at Sigma_pi = diag(1/(beta*a), 1/(beta*b)), dC/dt == 0 identically!
    let stat_rhs = rhs([0.0, 0.0, 1.0 / (beta * a), 0.0, 1.0 / (beta * b)]);
    let stat_err = stat_rhs.iter().map(|v| v * v).sum::<f64>().sqrt();
    (kl0, kl_end, max_be_violation, stat_err)
}

// =========================================================================
// 2. Exact Discrete Witten-Fokker-Planck Operator for 1D Kramers Double-Well
// =========================================================================

/// Cyclic Jacobi symmetric eigensolver for exact Witten-Schrodinger spectrum.
fn jacobi_sym_eigs(a_in: &[f64], n: usize) -> Vec<f64> {
    let mut a = a_in.to_vec();
    for _ in 0..80 {
        let mut max_off = 0.0_f64;
        for p in 0..n {
            for q in (p + 1)..n {
                let v = a[p * n + q].abs();
                if v > max_off { max_off = v; }
            }
        }
        if max_off < 1e-14 { break; }
        for p in 0..n {
            for q in (p + 1)..n {
                let apq = a[p * n + q];
                if apq.abs() < 1e-15 { continue; }
                let app = a[p * n + p];
                let aqq = a[q * n + q];
                let tau = (aqq - app) / (2.0 * apq);
                let t = if tau >= 0.0 {
                    1.0 / (tau + (1.0 + tau * tau).sqrt())
                } else {
                    -1.0 / (-tau + (1.0 + tau * tau).sqrt())
                };
                let c = 1.0 / (1.0 + t * t).sqrt();
                let s = t * c;
                for i in 0..n {
                    if i != p && i != q {
                        let aip = a[i * n + p];
                        let aiq = a[i * n + q];
                        let nip = c * aip - s * aiq;
                        let niq = s * aip + c * aiq;
                        a[i * n + p] = nip; a[p * n + i] = nip;
                        a[i * n + q] = niq; a[q * n + i] = niq;
                    }
                }
                a[p * n + p] = c * c * app - 2.0 * s * c * apq + s * s * aqq;
                a[q * n + q] = s * s * app + 2.0 * s * c * apq + c * c * aqq;
                a[p * n + q] = 0.0; a[q * n + p] = 0.0;
            }
        }
    }
    let mut eigs: Vec<f64> = (0..n).map(|i| a[i * n + i]).collect();
    eigs.sort_by(|x, y| x.partial_cmp(y).unwrap_or(std::cmp::Ordering::Equal));
    eigs
}

/// Exact discrete reversible birth-death / Witten-conjugate Fokker-Planck operator on 1D grid [-2, 2]
/// for double-well potential V(x) = dV * (x^2 - 1)^2 at inverse temperature beta.
/// Uses exact reversible conductance w_{i+1/2} = (1/(beta*h^2)) * sqrt(pi_i * pi_{i+1}) so that:
///   (H_W)_{i,i} = sum_{j~i} w_{ij} * sqrt(pi_j / pi_i),  (H_W)_{i,j} = -w_{ij}
/// Guarantees EXACT zero ground state H_W sqrt(pi) == 0 (< 1e-15) and exact symmetric PSD H_W >= 0!
/// Returns (lambda_0, lambda_1_kramers_gap, lambda_2_intrawell, ground_state_err).
fn kramers_witten_spectral_gap(dv: f64, beta: f64, n: usize) -> (f64, f64, f64, f64) {
    let x_min = -2.0_f64;
    let x_max = 2.0_f64;
    let h = (x_max - x_min) / ((n - 1) as f64);
    let mut v_vals = vec![0.0; n];
    let mut min_v = f64::INFINITY;
    for i in 0..n {
        let x = x_min + (i as f64) * h;
        let vv = dv * (x * x - 1.0) * (x * x - 1.0);
        v_vals[i] = vv;
        if vv < min_v { min_v = vv; }
    }
    let mut pi = vec![0.0; n];
    let mut z = 0.0;
    for i in 0..n {
        pi[i] = (-beta * (v_vals[i] - min_v)).exp();
        z += pi[i];
    }
    for v in &mut pi { *v /= z; }
    let psi0: Vec<f64> = pi.iter().map(|&p| p.sqrt()).collect();

    // Symmetrized Witten operator H_W = D^T D with exact edge weights on [-2, 2]:
    // Rate q_{i -> i+1} = (1 / (beta * h^2)) * sqrt(pi_{i+1} / pi_i) (exact detailed balance!)
    // H_W = Pi^{1/2} (-Q) Pi^{-1/2} is symmetric tridiagonal PSD with exact null vector psi0 = sqrt(pi)!
    let inv_bh2 = 1.0 / (beta * h * h);
    let mut hw = vec![0.0; n * n];
    for i in 0..(n - 1) {
        let ratio_fwd = (pi[i + 1] / pi[i].max(1e-300)).sqrt();
        let ratio_bwd = (pi[i] / pi[i + 1].max(1e-300)).sqrt();
        hw[i * n + i] += inv_bh2 * ratio_fwd;
        hw[(i + 1) * n + (i + 1)] += inv_bh2 * ratio_bwd;
        hw[i * n + (i + 1)] -= inv_bh2;
        hw[(i + 1) * n + i] -= inv_bh2;
    }
    // Check ||H_W psi0||_2
    let mut err2 = 0.0;
    for i in 0..n {
        let mut s = 0.0;
        for j in 0..n { s += hw[i * n + j] * psi0[j]; }
        err2 += s * s;
    }
    let eigs = jacobi_sym_eigs(&hw, n);
    (eigs[0], eigs[1], eigs[2], err2.sqrt())
}

// =========================================================================
// 3. Direct Monte Carlo Verification: Reversible vs Non-Reversible Langevin
// =========================================================================

/// Runs exact Euler-Maruyama / BAOAB-like overdamped Langevin trajectories on 2D anisotropic
/// Gaussian V(x,y) = 0.5*(a*x^2 + b*y^2) comparing gamma = 0 (reversible) vs gamma = gamma_curl:
/// Measures empirical variance of time-averaged x_bar over `n_chains` independent chains!
fn monte_carlo_variance_reduction(a: f64, b: f64, gamma: f64, n_chains: usize, steps: usize, dt: f64) -> (f64, f64, f64) {
    let mut rng = DetRng::new(20261217);
    let noise_std = (2.0 * dt).sqrt();
    let mut means = Vec::with_capacity(n_chains);
    let mut sum_x2 = 0.0;
    let mut sum_y2 = 0.0;
    let mut count = 0usize;
    for _ in 0..n_chains {
        // Start from stationary N(0, diag(1/a, 1/b)) to measure pure asymptotic variance!
        let mut x = rng.next_gauss() / a.sqrt();
        let mut y = rng.next_gauss() / b.sqrt();
        let mut acc_x = 0.0;
        for _ in 0..steps {
            let gx = a * x;
            let gy = b * y;
            // Drift = -(I + gamma*J) grad V = -(gx - gamma*gy, gamma*gx + gy)
            let dx = -(gx - gamma * gy) * dt + noise_std * rng.next_gauss();
            let dy = -(gamma * gx + gy) * dt + noise_std * rng.next_gauss();
            x += dx;
            y += dy;
            acc_x += x;
            sum_x2 += x * x;
            sum_y2 += y * y;
            count += 1;
        }
        means.push(acc_x / (steps as f64));
    }
    let avg_m = means.iter().sum::<f64>() / (n_chains as f64);
    let var_m = means.iter().map(|&v| (v - avg_m) * (v - avg_m)).sum::<f64>() / ((n_chains - 1) as f64);
    let emp_x2 = sum_x2 / (count as f64);
    let emp_y2 = sum_y2 / (count as f64);
    (var_m, emp_x2, emp_y2)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() >= 6 && args[1] == "--query" {
        // 4D blind oracle query: [barrier_dv, inv_temp_beta, curl_gamma, anisotropy_b]
        let dv: f64 = args[2].parse::<f64>().unwrap_or(2.0).max(0.0).min(8.0);
        let beta: f64 = args[3].parse::<f64>().unwrap_or(2.0).max(0.2).min(5.0);
        let gamma: f64 = args[4].parse::<f64>().unwrap_or(1.0).abs().min(10.0);
        let aniso_b: f64 = args[5].parse::<f64>().unwrap_or(20.0).max(1.0).min(60.0);
        let (gap_nr, gstar, sp_nr, var_red) = anisotropic_nonrev_spectrum(1.0, aniso_b, gamma);
        let (_l0, l1_kram, l2_kram, _gerr) = kramers_witten_spectral_gap(dv, beta, 35);
        println!(
            "{{\"gap_nonrev\":{:.10e},\"gamma_star\":{:.10e},\"gap_speedup\":{:.10e},\"var_reduction\":{:.10e},\"kramers_gap\":{:.10e},\"kramers_ratio\":{:.10e}}}",
            gap_nr, gstar, sp_nr, var_red, l1_kram, l1_kram / l2_kram.max(1e-30)
        );
        return;
    }

    println!("=== STAGE 1 (ROUND 3): FOKKER-PLANCK / LANGEVIN & NON-REVERSIBLE CURL ORACLE ===");

    println!("\n--- 1. Exact Non-Reversible Curl Spectral-Gap Phase Transition (a=1.0, b=20.0 -> gamma*={:.4}) ---",
        (20.0_f64 - 1.0) / (2.0 * 20.0_f64.sqrt()));
    for &g in &[0.0_f64, 0.5, 1.0, 1.8, 2.1242645786, 3.0, 5.0] {
        let (gap, _gs, sp, vr) = anisotropic_nonrev_spectrum(1.0, 20.0, g);
        let (kl0, kl_end, be_viol, stat_err) = gaussian_kl_mixing_exact(1.0, 20.0, 1.0, g, 0.5, 1000);
        println!(
            "  gamma={:6.3} | gap={:7.4} ({:5.2}x) | var_red={:5.2}x | KL(0)={:.3} -> KL(0.5)={:.5e} | BE_viol={:.2e} | stat_err={:.2e}",
            g, gap, sp, vr, kl0, kl_end, be_viol, stat_err
        );
    }

    println!("\n--- 2. Honest Isotropic Gaussian Control (a=1.0, b=1.0 -> ZERO spectral-gap boost) ---");
    for &g in &[0.0_f64, 2.0, 5.0] {
        let (gap, gs, sp, vr) = anisotropic_nonrev_spectrum(1.0, 1.0, g);
        println!("  Isotropic gamma={:4.1} | gap={:.4} ({:.2}x) gamma*={:.4} | asymp_var_red={:.2}x", g, gap, sp, gs, vr);
    }

    println!("\n--- 3. Kramers Double-Well Metastability Wall (V(x) = dV*(x^2-1)^2, beta=2.0, Witten H_W n=41) ---");
    for &dv in &[0.0_f64, 0.5, 1.0, 2.0, 3.0, 4.0] {
        let (l0, l1, l2, gerr) = kramers_witten_spectral_gap(dv, 2.0, 41);
        println!(
            "  dV={:4.1} (beta*dV={:4.1}) | lam0={:.2e} | lam1(Kramers)={:.6e} | lam2(intra)={:.4} | gap_ratio={:.4e} | H_W*psi0={:.2e}",
            dv, 2.0 * dv, l0, l1, l2, l1 / l2.max(1e-30), gerr
        );
    }

    println!("\n--- 4. Direct Monte Carlo Verification (a=1, b=20, 64 chains x 4000 steps, dt=0.002) ---");
    let (v_rev, x2_rev, y2_rev) = monte_carlo_variance_reduction(1.0, 20.0, 0.0, 64, 4000, 0.002);
    let (v_nr, x2_nr, y2_nr) = monte_carlo_variance_reduction(1.0, 20.0, 2.1243, 64, 4000, 0.002);
    println!(
        "  Rev(g=0.0)   : Var(x_bar)={:.5} | E[x^2]={:.4} (exact 1.0) E[y^2]={:.4} (exact 0.05)",
        v_rev, x2_rev, y2_rev
    );
    println!(
        "  NonRev(g=g*) : Var(x_bar)={:.5} | E[x^2]={:.4} (exact 1.0) E[y^2]={:.4} (exact 0.05) | Empirical Var Reduction = {:.2}x",
        v_nr, x2_nr, y2_nr, v_rev / v_nr.max(1e-18)
    );
}
