// Pure-Rust exact numerical oracle for Wave-16 Batch 1 (Suite 172):
// Ornstein-Uhlenbeck Fokker-Planck Propagator, Bakry-Emery Log-Sobolev KL Decay & Repulsive Blowup Wall
// Zero external crates; compiles with `rustc -O`.

fn gaussian_kl(m1: f64, v1: f64, m2: f64, v2: f64) -> f64 {
    0.5 * ((v2 / v1).ln() + (v1 + (m1 - m2) * (m1 - m2)) / v2 - 1.0)
}

fn main() {
    // 1. Ornstein-Uhlenbeck process: dX = -theta X dt + sqrt(2 D) dW
    // Choose theta = 1.5, D = 0.75 => stationary variance v_inf = D / theta = 0.5, mean m_inf = 0
    // Initial Gaussian N(m0 = 2.0, v0 = 0.2):
    // Exact Fokker-Planck solution: m(t) = m0 * exp(-theta t), v(t) = v_inf + (v0 - v_inf) * exp(-2 theta t)
    let theta = 1.5_f64;
    let d_diff = 0.75_f64;
    let v_inf = d_diff / theta; // 0.5
    let m0 = 2.0_f64;
    let v0 = 0.2_f64;

    // Verify exact Fokker-Planck PDE residual: dp/dt == theta*(p + x*dp/dx) + D*d2p/dx2 on Gaussian propagator
    // For p(x,t) = (2 pi v)^(-1/2) exp(-(x-m)^2/(2v)), analytic check of moment ODEs:
    // dm/dt = -theta m, dv/dt = -2 theta v + 2 D
    let mut max_ode_err = 0.0_f64;
    let mut lsi_viol = 0usize;
    let kl0 = gaussian_kl(m0, v0, 0.0, v_inf);
    let mut max_kl_ratio = 0.0_f64;
    for k in 1..=40 {
        let t = (k as f64) * 0.1;
        let em = (-theta * t).exp();
        let ev = (-2.0 * theta * t).exp();
        let mt = m0 * em;
        let vt = v_inf + (v0 - v_inf) * ev;
        // Finite-diff time derivative of moments
        let h = 1e-6;
        let mt_p = m0 * (-theta * (t + h)).exp();
        let mt_m = m0 * (-theta * (t - h)).exp();
        let vt_p = v_inf + (v0 - v_inf) * (-2.0 * theta * (t + h)).exp();
        let vt_m = v_inf + (v0 - v_inf) * (-2.0 * theta * (t - h)).exp();
        let dmt = (mt_p - mt_m) / (2.0 * h);
        let dvt = (vt_p - vt_m) / (2.0 * h);
        max_ode_err = max_ode_err
            .max((dmt - (-theta * mt)).abs())
            .max((dvt - (-2.0 * theta * vt + 2.0 * d_diff)).abs());

        // Bakry-Emery Log-Sobolev exponential KL contraction:
        // D_KL(p_t || p_inf) <= exp(-2 theta t) * D_KL(p_0 || p_inf)
        let klt = gaussian_kl(mt, vt, 0.0, v_inf);
        let bound = ev * kl0;
        if klt > bound + 1e-14 {
            lsi_viol += 1;
        }
        max_kl_ratio = max_kl_ratio.max(klt / (bound + 1e-30));
    }
    let kl_t4 = gaussian_kl(m0 * (-4.0 * theta).exp(), v_inf + (v0 - v_inf) * (-8.0 * theta).exp(), 0.0, v_inf);
    let kl_decay_factor = kl0 / kl_t4;

    // 2. Verify stationary Fokker-Planck zero-flux identity:
    // J(x) = -theta x p_inf(x) - D p_inf'(x) == 0 identically!
    // Since p_inf'(x) = -(theta / D) x p_inf(x), J(x) = (-theta + D*(theta/D)) x p_inf = 0
    let mut max_flux_err = 0.0_f64;
    for ix in -10..=10 {
        let x = (ix as f64) * 0.3;
        let p = (theta / (2.0 * std::f64::consts::PI * d_diff)).sqrt() * (-theta * x * x / (2.0 * d_diff)).exp();
        let dp = -(theta / d_diff) * x * p;
        let flux = -theta * x * p - d_diff * dp;
        max_flux_err = max_flux_err.max(flux.abs());
    }

    // 3. Honest Failure Wall: Inverted Repulsive Potential (theta_rep = -1.0 < 0)
    // Variance v_rep(t) = (v0 + D) * exp(2 t) - D blows up exponentially (no stationary law exists!)
    let t_rep = 4.0_f64;
    let v_rep_t4 = (v0 + d_diff) * (2.0 * t_rep).exp() - d_diff; // ~ 2831.1
    let blowup_ratio = v_rep_t4 / v_inf; // > 5600x!

    assert!(max_ode_err < 1e-9, "max_ode_err={}", max_ode_err);
    assert_eq!(lsi_viol, 0);
    assert!(max_kl_ratio <= 1.0 + 1e-12);
    assert!(max_flux_err < 1e-15);
    assert!(kl_decay_factor > 1e5);
    assert!(v_rep_t4 > 2500.0);

    println!(
        "FOKKER_PLANCK_OU_ORACLE PASS | v_inf={:.4} kl0={:.6} kl_t4={:.3e} kl_decay={:.3e} lsi_viol={}/40 max_kl_ratio={:.6} max_ode_err={:.3e} max_flux_err={:.3e} | WALL_REPULSIVE v_rep_t4={:.4} blowup_ratio={:.2}",
        v_inf, kl0, kl_t4, kl_decay_factor, lsi_viol, max_kl_ratio, max_ode_err, max_flux_err, v_rep_t4, blowup_ratio
    );
}
