// Stage 1 (Round 4): Blind Exact Rust Oracle for Stochastic Thermodynamics —
// Jarzynski Equality, Crooks Bidirectional Fluctuation Theorem & BAR Estimator,
// Barato-Seifert Thermodynamic Uncertainty Relation (TUR) & Schmiedl-Seifert /
// Wasserstein-2 Optimal Finite-Time Protocols (STRICTLY ZERO Twistor Theory).
//
// Compile & run:
//   rustc -O verification/src/bin/stochastic_thermo_oracle.rs -o /tmp/stochastic_thermo_oracle && /tmp/stochastic_thermo_oracle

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
// 1. Schmiedl-Seifert Moving Trap & Wasserstein-2 Breathing Trap Protocols
// =========================================================================

/// Exact dissipated work on a dragged harmonic trap V(x, lam) = 0.5 * k * (x - lam(t))^2
/// over duration tau = k * T / gamma (with gamma = 1):
/// - Naive adiabatic Sivak-Crooks estimate: W_adiab = k * dlam^2 / tau
/// - Exact continuous linear ramp:          W_lin   = k * dlam^2 * (tau - 1 + exp(-tau)) / tau^2
/// - Schmiedl-Seifert optimal jump protocol: W_ss   = k * dlam^2 / (tau + 2)
/// Strictly W_ss < W_lin < W_adiab for ALL finite tau > 0!
fn moving_trap_dissipated_work(tau: f64, dlam: f64, k: f64) -> (f64, f64, f64) {
    let base = k * dlam * dlam;
    let w_adiab = base / tau;
    let w_lin = if tau > 1e-5 {
        base * (tau - 1.0 + (-tau).exp()) / (tau * tau)
    } else {
        base * (0.5 - tau / 6.0 + tau * tau / 24.0)
    };
    let w_ss = base / (tau + 2.0);
    (w_ss, w_lin, w_adiab)
}

/// Exact breathing harmonic trap V(x, lam) = 0.5 * lam(t) * x^2 from lam0 to lam1 over duration T
/// (with gamma = 1, beta = 1, exact Delta F = 0.5 * ln(lam1 / lam0)):
/// Compares naive continuous linear stiffness ramp vs exact Schmiedl-Seifert / Wasserstein-2
/// geodesic protocol (linear in std-dev s(t) = sqrt(<x^2>) with exact boundary jumps!).
/// Returns (delta_f_exact, w_diss_wasserstein, w_diss_linear_ramp, savings_ratio).
fn breathing_trap_wasserstein_vs_linear(lam0: f64, lam1: f64, t_dur: f64, steps: usize) -> (f64, f64, f64, f64) {
    let df_exact = 0.5 * (lam1 / lam0).ln();
    let s0 = (1.0 / lam0).sqrt();
    let s1 = (1.0 / lam1).sqrt();

    // 1. Exact Schmiedl-Seifert / Wasserstein-2 optimal breathing protocol:
    //    Minimize int_0^T s'(t)^2 dt + 0.5 * lam1 * s(T)^2 - 0.5 - 0.5 * ln(lam1 * s(T)^2)
    //    Optimal trajectory is linear in s(t) = s0 + (s_end - s0)*(t/T) with optimal s_end satisfying
    //    (2/T)*(s_end - s0) + lam1 * s_end - 1/s_end = 0  => (lam1 + 2/T) s_end^2 - (2*s0/T) s_end - 1 = 0!
    let a_q = lam1 + 2.0 / t_dur;
    let b_q = -2.0 * s0 / t_dur;
    let c_q = -1.0;
    let s_end = (-b_q + (b_q * b_q - 4.0 * a_q * c_q).sqrt()) / (2.0 * a_q);
    let ds = (s_end - s0) / t_dur;
    // Total dissipated work of optimal protocol:
    // int_0^T s'(t)^2 dt + 0.5*(lam1 * s_end^2 - 1 - ln(lam1 * s_end^2))
    let w_diss_opt = ds * ds * t_dur + 0.5 * (lam1 * s_end * s_end - 1.0 - (lam1 * s_end * s_end).ln());

    // 2. Unconditionally A-stable Implicit Midpoint variance evolution dw/dt = -2*lam(t)*w + 2
    //    for naive linear stiffness ramp lam(t) = lam0 + (lam1 - lam0) * (t / T),
    //    integrating exact work W = int 0.5 * lam'(t) * w(t) dt (never blows up for any T!).
    let n_steps = steps.max((20.0 * lam1 * t_dur).ceil() as usize);
    let dt = t_dur / (n_steps as f64);
    let lam_dot = (lam1 - lam0) / t_dur;
    let mut w = 1.0 / lam0;
    let mut work_lin = 0.0;
    for step in 0..n_steps {
        let t_mid = ((step as f64) + 0.5) * dt;
        let lam_mid = lam0 + lam_dot * t_mid;
        // (w_next - w)/dt = -2*lam_mid*(w + w_next)/2 + 2  =>  w_next*(1 + dt*lam_mid) = w*(1 - dt*lam_mid) + 2*dt
        let w_next = (w * (1.0 - dt * lam_mid) + 2.0 * dt) / (1.0 + dt * lam_mid);
        let w_mid = 0.5 * (w + w_next);
        work_lin += 0.5 * lam_dot * w_mid * dt;
        w = w_next;
    }
    let w_diss_lin = work_lin - df_exact;
    let _ = s1;
    (df_exact, w_diss_opt, w_diss_lin, w_diss_lin / w_diss_opt.max(1e-15))
}

// =========================================================================
// 2. Jarzynski Equality vs Bidirectional Crooks BAR Free-Energy Estimator
// =========================================================================

/// Exact log-sum-exp for numerical stability in Jarzynski average.
fn log_mean_exp(xs: &[f64]) -> f64 {
    let mut mx = f64::NEG_INFINITY;
    for &x in xs {
        if x > mx { mx = x; }
    }
    let mut s = 0.0;
    for &x in xs {
        s += (x - mx).exp();
    }
    mx + (s / (xs.len() as f64)).ln()
}

/// Exact Bennett Acceptance Ratio (BAR) bidirectional free-energy estimator solving:
///   sum_i 1 / (1 + exp(beta*(W_{F,i} - dF))) == sum_j 1 / (1 + exp(beta*(W_{R,j} + dF)))
/// Strictly monotone in dF -> unique root found via 80 bisection iterations to < 1e-13!
fn crooks_bar_estimate(wf: &[f64], wr: &[f64], beta: f64) -> f64 {
    let fermi = |x: f64| -> f64 {
        if x > 40.0 {
            0.0
        } else if x < -40.0 {
            1.0
        } else {
            1.0 / (1.0 + x.exp())
        }
    };
    let residual = |df: f64| -> f64 {
        let mut lhs = 0.0;
        for &w in wf {
            lhs += fermi(beta * (w - df));
        }
        let mut rhs = 0.0;
        for &w in wr {
            rhs += fermi(beta * (w + df));
        }
        lhs / (wf.len() as f64) - rhs / (wr.len() as f64)
    };
    let mut lo = -200.0_f64;
    let mut hi = 200.0_f64;
    for _ in 0..90 {
        let mid = 0.5 * (lo + hi);
        // residual(df) is strictly INCREASING in df (as df grows, W-df falls so lhs grows, W+df grows so rhs falls)
        if residual(mid) < 0.0 {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    0.5 * (lo + hi)
}

/// Head-to-head Monte Carlo comparison of One-Sided Jarzynski vs Bidirectional Crooks BAR
/// across `n_trials` repeats of `n_samples` forward & reverse trajectories at dissipation `w_diss`.
/// Exact Gaussian work distributions satisfying Crooks FT:
///   W_F ~ N(df_true + w_diss, 2*w_diss/beta),  W_R ~ N(-df_true + w_diss, 2*w_diss/beta).
fn benchmark_jarzynski_vs_bar(df_true: f64, w_diss: f64, beta: f64, n_samples: usize, n_trials: usize) -> (f64, f64, f64, f64) {
    let mut rng = DetRng::new(20261217);
    let sigma = (2.0 * w_diss / beta).max(1e-12).sqrt();
    let mut jar_sq_err = 0.0;
    let mut bar_sq_err = 0.0;
    let mut jar_bias = 0.0;
    let mut bar_bias = 0.0;
    for _ in 0..n_trials {
        let mut wf = Vec::with_capacity(n_samples);
        let mut wr = Vec::with_capacity(n_samples);
        let mut neg_bw = Vec::with_capacity(n_samples);
        for _ in 0..n_samples {
            let w1 = df_true + w_diss + sigma * rng.next_gauss();
            let w2 = -df_true + w_diss + sigma * rng.next_gauss();
            wf.push(w1);
            wr.push(w2);
            neg_bw.push(-beta * w1);
        }
        let df_jar = -log_mean_exp(&neg_bw) / beta;
        let df_bar = crooks_bar_estimate(&wf, &wr, beta);
        let ej = df_jar - df_true;
        let eb = df_bar - df_true;
        jar_sq_err += ej * ej;
        bar_sq_err += eb * eb;
        jar_bias += ej;
        bar_bias += eb;
    }
    let inv_t = 1.0 / (n_trials as f64);
    (
        (jar_sq_err * inv_t).sqrt(),
        (bar_sq_err * inv_t).sqrt(),
        jar_bias * inv_t,
        bar_bias * inv_t,
    )
}

// =========================================================================
// 3. Barato-Seifert Thermodynamic Uncertainty Relation (TUR) Audit
// =========================================================================

/// Exact TUR product Q = Sigma * Var(J) / <J>^2 >= 2 on a driven periodic ring
/// with affinity A = ln(k_plus / k_minus). Approaches exact saturation Q -> 2 as A -> 0.
fn ring_tur_exact(k_plus: f64, k_minus: f64) -> (f64, f64, f64, f64) {
    let j_mean = k_plus - k_minus;
    let j_var = k_plus + k_minus;
    let sigma = j_mean * (k_plus / k_minus).ln();
    let q_tur = sigma * j_var / (j_mean * j_mean);
    (j_mean, j_var, sigma, q_tur)
}

/// Exact TUR audit on general 4-state non-uniform driven Markov jump cycle with rates
/// (k_01, k_12, k_23, k_30) forward and (k_10, k_21, k_32, k_03) backward!
/// Computes exact stationary distribution p, exact current J, exact asymptotic variance Var(J)
/// via exact Poisson equation Q^T g = -(j - <J> 1) (Drazin inverse), and exact entropy production Sigma.
fn general_4state_cycle_tur(kf: [f64; 4], kb: [f64; 4]) -> (f64, f64, f64, f64) {
    // Build generator Q (4x4, row sums = 0)
    let mut q = [[0.0_f64; 4]; 4];
    for i in 0..4 {
        let nxt = (i + 1) % 4;
        let prv = (i + 3) % 4;
        q[i][nxt] = kf[i];
        q[i][prv] = kb[prv];
        q[i][i] = -(kf[i] + kb[prv]);
    }
    // Solve p^T Q = 0 with sum p_i = 1 via 4x4 Gaussian elimination
    let mut a = [[0.0_f64; 4]; 4];
    let mut b = [0.0_f64; 4];
    for i in 0..3 {
        for j in 0..4 {
            a[i][j] = q[j][i];
        }
        b[i] = 0.0;
    }
    for j in 0..4 {
        a[3][j] = 1.0;
    }
    b[3] = 1.0;
    let solve4 = |mut m: [[f64; 4]; 4], mut rhs: [f64; 4]| -> [f64; 4] {
        for col in 0..4 {
            let mut piv = col;
            for r in (col + 1)..4 {
                if m[r][col].abs() > m[piv][col].abs() { piv = r; }
            }
            m.swap(col, piv);
            rhs.swap(col, piv);
            let d = m[col][col];
            for r in (col + 1)..4 {
                let f = m[r][col] / d;
                for c in col..4 { m[r][c] -= f * m[col][c]; }
                rhs[r] -= f * rhs[col];
            }
        }
        let mut x = [0.0_f64; 4];
        for i in (0..4).rev() {
            let mut s = rhs[i];
            for c in (i + 1)..4 { s -= m[i][c] * x[c]; }
            x[i] = s / m[i][i];
        }
        x
    };
    let p = solve4(a, b);
    // Net cycle current J = p_i * kf[i] - p_{i+1} * kb[i] (constant around cycle)
    let j_mean = p[0] * kf[0] - p[1] * kb[0];
    // Total entropy production rate Sigma = sum_{i=0}^3 (p_i kf[i] - p_{i+1} kb[i]) ln((p_i kf[i]) / (p_{i+1} kb[i]))
    let mut sigma = 0.0;
    for i in 0..4 {
        let nxt = (i + 1) % 4;
        let f_flux = p[i] * kf[i];
        let b_flux = p[nxt] * kb[i];
        sigma += (f_flux - b_flux) * (f_flux / b_flux).ln();
    }
    // Exact asymptotic variance of integrated current J_t = (1/4) sum_{edges} (+1 fwd, -1 bwd):
    // Wait: using edge 0->1 indicator d(0,1)=+1, d(1,0)=-1 (same mean J = j_mean):
    // Local mean drift r_i = sum_j Q_{ij} d_{ij}, so r_0 = kf[0], r_1 = -kb[0], r_2 = 0, r_3 = 0.
    // Solve Q h = -(r - j_mean * 1) with p^T h = 0; then exact asymptotic variance is:
    //   Var(J) = sum_{i,j} p_i Q_{ij} d_{ij}^2 + 2 * sum_i p_i r_i_eff?
    // Exact formula (Kipnis-Varadhan / tilted generator 2nd derivative at s=0):
    //   Let L(s)_{ij} = Q_{ij} exp(s d_{ij}). lambda'(0) = j_mean.
    //   Solving Q u = -(L'(0) 1 - j_mean 1) with p^T u = 0:
    //   lambda''(0) = p^T L''(0) 1 + 2 * p^T (L'(0) - j_mean I) u!
    let mut l1_1 = [0.0_f64; 4];
    l1_1[0] = kf[0];
    l1_1[1] = -kb[0];
    let mut rhs_u = [0.0_f64; 4];
    for i in 0..3 {
        rhs_u[i] = -(l1_1[i] - j_mean);
    }
    let mut a_u = [[0.0_f64; 4]; 4];
    for i in 0..3 {
        for j in 0..4 { a_u[i][j] = q[i][j]; }
    }
    for j in 0..4 { a_u[3][j] = p[j]; }
    rhs_u[3] = 0.0;
    let u = solve4(a_u, rhs_u);
    let term1 = p[0] * kf[0] + p[1] * kb[0]; // p^T L''(0) 1
    // p^T L'(0) u = p_0 * kf[0] * u_1 - p_1 * kb[0] * u_0
    let term2 = 2.0 * (p[0] * kf[0] * u[1] - p[1] * kb[0] * u[0]);
    let j_var = term1 + term2;
    let q_tur = sigma * j_var / (j_mean * j_mean);
    (j_mean, j_var, sigma, q_tur)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() >= 6 && args[1] == "--query" {
        // 4D blind oracle query: [tau_dur, delta_lam, stiffness_k, mode (0=SS, 1=Linear)]
        let tau: f64 = args[2].parse::<f64>().unwrap_or(2.0).max(0.1).min(50.0);
        let dlam: f64 = args[3].parse::<f64>().unwrap_or(2.0).abs().max(0.2).min(10.0);
        let k: f64 = args[4].parse::<f64>().unwrap_or(1.0).max(0.2).min(10.0);
        let mode: f64 = args[5].parse::<f64>().unwrap_or(0.0);
        let (w_ss, w_lin, w_ad) = moving_trap_dissipated_work(tau, dlam, k);
        let (_df, w_opt_b, w_lin_b, b_ratio) = breathing_trap_wasserstein_vs_linear(1.0, 1.0 + k * dlam, tau, 400);
        let (jar_rmse, bar_rmse, _jb, _bb) = benchmark_jarzynski_vs_bar(2.5, w_ss.max(0.1), 1.0, 400, 12);
        let w_sel = if mode < 0.5 { w_ss } else { w_lin };
        println!(
            "{{\"w_ss\":{:.10e},\"w_lin\":{:.10e},\"w_adiab\":{:.10e},\"w_sel\":{:.10e},\"breathing_ratio\":{:.10e},\"w_opt_b\":{:.10e},\"w_lin_b\":{:.10e},\"jar_rmse\":{:.10e},\"bar_rmse\":{:.10e},\"bar_gain\":{:.10e}}}",
            w_ss, w_lin, w_ad, w_sel, b_ratio, w_opt_b, w_lin_b, jar_rmse, bar_rmse, jar_rmse / bar_rmse.max(1e-12)
        );
        return;
    }

    println!("=== STAGE 1 (ROUND 4): STOCHASTIC THERMODYNAMICS & TUR ORACLE ===");

    println!("\n--- 1. Moving-Trap Schmiedl-Seifert Optimal Jump Protocol vs Naive Linear Ramp (k=1, dlam=4) ---");
    for &tau in &[0.2_f64, 0.5, 1.0, 2.0, 5.0, 20.0, 200.0] {
        let (w_ss, w_lin, w_ad) = moving_trap_dissipated_work(tau, 4.0, 1.0);
        println!(
            "  tau={:6.2} | W_SS={:9.5} | W_lin={:9.5} (lin/SS={:.4}x) | W_adiab={:9.4} (ad/SS={:.2}x)",
            tau, w_ss, w_lin, w_lin / w_ss, w_ad, w_ad / w_ss
        );
    }

    println!("\n--- 2. Breathing-Trap Wasserstein-2 Geodesic vs Naive Linear Stiffness Ramp (lam: 1 -> 16, dF={:.4}) ---", 0.5 * 16.0_f64.ln());
    for &t_dur in &[0.1_f64, 0.25, 0.5, 1.0, 2.0, 10.0, 100.0] {
        let (df, w_opt, w_lin, ratio) = breathing_trap_wasserstein_vs_linear(1.0, 16.0, t_dur, 1000);
        println!(
            "  T={:6.2} | dF={:.4} | W_diss_W2={:8.5} | W_diss_lin={:8.5} | Savings={:6.3}x",
            t_dur, df, w_opt, w_lin, ratio
        );
    }

    println!("\n--- 3. Bidirectional Crooks BAR vs One-Sided Jarzynski (dF_true=3.0, beta=1.0, N=1000, 40 trials) ---");
    for &wd in &[0.2_f64, 1.0, 4.0, 8.0, 12.0] {
        let (jar_rmse, bar_rmse, jar_bias, bar_bias) = benchmark_jarzynski_vs_bar(3.0, wd, 1.0, 1000, 40);
        println!(
            "  beta*W_diss={:4.1} | Jar_RMSE={:.5} (bias={:+.4}) | BAR_RMSE={:.5} (bias={:+.4}) | BAR_gain={:6.2}x",
            wd, jar_rmse, jar_bias, bar_rmse, bar_bias, jar_rmse / bar_rmse.max(1e-12)
        );
    }

    println!("\n--- 4. Barato-Seifert Thermodynamic Uncertainty Relation (TUR) Audit: Q = Sigma*Var(J)/<J>^2 >= 2 ---");
    for &(kp, km) in &[(1.01, 1.0), (1.5, 1.0), (3.0, 1.0), (10.0, 1.0), (50.0, 1.0)] {
        let (jm, jv, sig, q) = ring_tur_exact(kp, km);
        println!("  Ring (k+={:4.2}, k-={:3.1}) | <J>={:6.2} Var={:6.2} Sigma={:7.3} | Q_TUR={:.8} (>= 2.0: {})",
            kp, km, jm, jv, sig, q, q >= 2.0 - 1e-12);
    }
    let mut rng = DetRng::new(424242);
    let mut min_q_4state = f64::INFINITY;
    let mut violations = 0usize;
    for _ in 0..200 {
        let kf = [
            0.5 + 4.0 * rng.next_f64(),
            0.5 + 4.0 * rng.next_f64(),
            0.5 + 4.0 * rng.next_f64(),
            0.5 + 4.0 * rng.next_f64(),
        ];
        let kb = [
            0.2 + 1.2 * rng.next_f64(),
            0.2 + 1.2 * rng.next_f64(),
            0.2 + 1.2 * rng.next_f64(),
            0.2 + 1.2 * rng.next_f64(),
        ];
        let (jm, _jv, _sig, q) = general_4state_cycle_tur(kf, kb);
        if jm.abs() > 1e-6 {
            if q < min_q_4state { min_q_4state = q; }
            if q < 2.0 - 1e-10 { violations += 1; }
        }
    }
    println!("  200 random 4-state NESS Markov cycles: min(Q_TUR) = {:.6}, violations = {}", min_q_4state, violations);
}
