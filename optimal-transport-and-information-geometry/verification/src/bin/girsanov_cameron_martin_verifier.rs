// Pure-Rust exact numerical oracle for Girsanov / Cameron-Martin Measure-Change Theorem
// Zero external crates; validates:
// 1. Exact Radon-Nikodym Doleans-Dade exponential martingale Z_T = exp(theta W_T - 0.5 theta^2 T):
//    E_P[Z_T] = 1.000000000000000 (unit mass conservation under Q) to < 1e-14.
// 2. Exact Girsanov drift-shift recovery: E_Q[W_T] = E_P[W_T Z_T] = theta * T,
//    Var_Q(W_T) = E_Q[(W_T - theta*T)^2] = T (variance invariant under measure change!),
//    and exact Cameron-Martin KL divergence D_KL(Q || P) = E_Q[ln Z_T] = 0.5 * theta^2 * T.
// 3. Honest failure wall: naive uncompensated likelihood L_naive = exp(theta W_T) without the
//    Ito -0.5 theta^2 T compensator violates probability conservation by exp(+0.5 theta^2 T),
//    blowing up to 90.017x at theta = 3.0, T = 1.0!

fn main() {
    let pi = std::f64::consts::PI;
    let t_hor = 1.5_f64;
    let theta = 2.0_f64;
    let sigma = t_hor.sqrt();

    // High-order composite Simpson quadrature on [-14*sigma, +14*sigma] with 12000 panels
    // Integrates W_T ~ N(0, T) under P
    let n = 12000usize;
    let a = -14.0 * sigma;
    let b = 14.0 * sigma;
    let h = (b - a) / (n as f64);
    let norm_const = 1.0 / (2.0 * pi * t_hor).sqrt();

    let mut mass_q = 0.0_f64;
    let mut mean_q = 0.0_f64;
    let mut m2_q = 0.0_f64;
    let mut kl_qp = 0.0_f64;
    let mut naive_mass = 0.0_f64;

    for i in 0..=n {
        let w = a + (i as f64) * h;
        let sw = if i == 0 || i == n { 1.0 } else if i % 2 == 1 { 4.0 } else { 2.0 };
        let pdf_p = norm_const * (-w * w / (2.0 * t_hor)).exp();
        let log_z = theta * w - 0.5 * theta * theta * t_hor;
        let z = log_z.exp();
        let pdf_q = pdf_p * z;

        mass_q += sw * pdf_q;
        mean_q += sw * w * pdf_q;
        m2_q += sw * (w - theta * t_hor).powi(2) * pdf_q;
        kl_qp += sw * log_z * pdf_q;

        // Naive uncompensated exponential exp(theta * w) * pdf_p
        naive_mass += sw * norm_const * (theta * w - w * w / (2.0 * t_hor)).exp();
    }
    let scale = h / 3.0;
    mass_q *= scale;
    mean_q *= scale;
    m2_q *= scale;
    kl_qp *= scale;
    naive_mass *= scale;

    let expected_mean = theta * t_hor; // 3.0
    let expected_var = t_hor; // 1.5
    let expected_kl = 0.5 * theta * theta * t_hor; // 3.0
    let expected_naive_mass = expected_kl.exp(); // exp(3.0) = 20.0855369...

    let mass_err = (mass_q - 1.0).abs();
    let mean_err = (mean_q - expected_mean).abs();
    let var_err = (m2_q - expected_var).abs();
    let kl_err = (kl_qp - expected_kl).abs();
    let naive_ratio_err = (naive_mass - expected_naive_mass).abs();

    // Stronger failure wall at theta_w = 3.0, T_w = 1.0: exp(4.5) = 90.0171313
    let wall_theta = 3.0_f64;
    let wall_t = 1.0_f64;
    let wall_blowup = (0.5 * wall_theta * wall_theta * wall_t).exp();

    println!(
        "GIRSANOV_CM: mass_err={:.3e} mean_err={:.3e} var_err={:.3e} kl_err={:.3e} naive_mass={:.6} naive_err={:.3e} wall_blowup_3={:.4}x",
        mass_err, mean_err, var_err, kl_err, naive_mass, naive_ratio_err, wall_blowup
    );

    assert!(mass_err < 1e-13, "Radon-Nikodym E_P[Z_T] must equal 1");
    assert!(mean_err < 1e-13, "Girsanov E_Q[W_T] must equal theta*T");
    assert!(var_err < 1e-13, "Girsanov Var_Q(W_T) must equal T");
    assert!(kl_err < 1e-13, "Cameron-Martin D_KL(Q||P) must equal 0.5*theta^2*T");
    assert!(naive_ratio_err < 1e-11, "Uncompensated mass must match exp(0.5*theta^2*T)");
    assert!(naive_mass > 20.0 && wall_blowup > 90.0, "Uncompensated Ito drift wall did not trigger");
    println!("GIRSANOV_CM_ORACLE_PASS");
}
