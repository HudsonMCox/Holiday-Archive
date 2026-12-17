fn main() {
    // 1. Hyperbolic toral automorphism A = [[3, 2], [1, 1]] in SL(2, Z)
    // tr(A) = 4, det(A) = 1 => eigenvalues mu_+ = 2 + sqrt(3), mu_- = 2 - sqrt(3)
    let s3 = 3.0_f64.sqrt();
    let mu_p = 2.0 + s3;
    let mu_m = 2.0 - s3;
    let lyap_p = mu_p.ln();
    let lyap_m = mu_m.ln();
    let sum_lyap_err = (lyap_p + lyap_m).abs();

    // Periodic orbit count N_n = |det(A^n - I)| = mu_+^n + mu_-^n - 2
    // Exact integer recurrence: t_0 = 2, t_1 = 4, t_{n+1} = 4 t_n - t_{n-1}, N_n = t_n - 2
    let mut t_prev: f64 = 2.0;
    let mut t_curr: f64 = 4.0;
    let mut rate_n30 = 0.0;
    for n in 2..=30 {
        let t_next = 4.0 * t_curr - t_prev;
        t_prev = t_curr;
        t_curr = t_next;
        if n == 30 {
            rate_n30 = (t_curr - 2.0).ln() / (n as f64);
        }
    }
    let pesin_toral_err = (rate_n30 - lyap_p).abs();

    // 2. Empirical QR Lyapunov exponent along 2000 iterates of A
    let mut vx = 1.0_f64;
    let mut vy = 0.0_f64;
    let mut sum_log = 0.0_f64;
    for _ in 0..2000 {
        let nx = 3.0 * vx + 2.0 * vy;
        let ny = 1.0 * vx + 1.0 * vy;
        let r = nx.hypot(ny);
        sum_log += r.ln();
        vx = nx / r;
        vy = ny / r;
    }
    let emp_lyap_err = (sum_log / 2000.0 - lyap_p).abs();

    // 3. Skewed piecewise-expanding Bernoulli map:
    // T(x) = 3x on [0, 1/3), T(x) = (3/2)(x - 1/3) on [1/3, 1)
    // Lebesgue is invariant SRB measure with weights p1 = 1/3, p2 = 2/3, slopes s1 = 3, s2 = 3/2
    let p1: f64 = 1.0 / 3.0;
    let p2: f64 = 2.0 / 3.0;
    let h_ks_srb = -(p1 * p1.ln() + p2 * p2.ln());
    let lyap_srb = p1 * 3.0_f64.ln() + p2 * 1.5_f64.ln();
    let pesin_skew_err = (h_ks_srb - lyap_srb).abs();
    let h_top = 2.0_f64.ln();
    let var_gap = h_top - h_ks_srb; // strictly positive since slopes unequal!

    // 4. Honest Failure Wall: Non-SRB singular Dirac invariant measure delta_{(0,0)}
    // Fixed point (0,0) has positive Lyapunov exponent lambda_+ = ln(2 + sqrt(3)) = 1.31696,
    // yet Kolmogorov-Sinai entropy h_KS(delta_0) = 0 (strict Ruelle inequality, 100% Pesin deficit!)
    let h_ks_dirac = 0.0_f64;
    let wall_pesin_deficit = lyap_p - h_ks_dirac;

    println!(
        "PESIN_ENTROPY_ORACLE: lyap_p={:.10} sum_lyap_err={:.3e} pesin_toral_err={:.3e} emp_lyap_err={:.3e} h_ks_srb={:.10} pesin_skew_err={:.3e} var_gap={:.6} wall_dirac_deficit={:.6}",
        lyap_p, sum_lyap_err, pesin_toral_err, emp_lyap_err, h_ks_srb, pesin_skew_err, var_gap, wall_pesin_deficit
    );

    assert!(sum_lyap_err < 1e-14);
    assert!(pesin_toral_err < 1e-12);
    assert!(emp_lyap_err < 1e-3);
    assert!(pesin_skew_err < 1e-14);
    assert!(var_gap > 0.056 && var_gap < 0.057);
    assert!(wall_pesin_deficit > 1.31);
    println!("PESIN_ENTROPY_LYAPUNOV_SRB_ORACLE_PASS");
}
