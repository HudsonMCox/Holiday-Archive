use std::f64::consts::PI;

fn euler_phi(q: f64, terms: usize) -> f64 {
    let mut prod = 1.0_f64;
    let mut qn = q;
    for _ in 1..=terms {
        prod *= 1.0 - qn;
        qn *= q;
        if qn < 1e-18 { break; }
    }
    prod
}

fn eta_imag(y: f64) -> f64 {
    // tau = i*y => q = exp(2 pi i (i y)) = exp(-2 pi y), q^{1/24} = exp(-pi y / 12)
    let q = (-2.0 * PI * y).exp();
    (-PI * y / 12.0).exp() * euler_phi(q, 500)
}

fn main() {
    // 1. Exact modular S-transformation: eta(i / y) = sqrt(y) * eta(i * y)
    let ys = [0.3_f64, 0.5, 0.8, 1.0, 1.5, 2.0, 3.0];
    let mut max_mod_err = 0.0_f64;
    let mut max_delta_err = 0.0_f64;
    for &y in &ys {
        let lhs = eta_imag(1.0 / y);
        let rhs = y.sqrt() * eta_imag(y);
        max_mod_err = max_mod_err.max((lhs - rhs).abs() / rhs);

        // Weight-12 Ramanujan discriminant Delta(i/y) = y^12 * Delta(i*y)
        let d_lhs = lhs.powi(24);
        let d_rhs = y.powi(12) * eta_imag(y).powi(24);
        max_delta_err = max_delta_err.max((d_lhs - d_rhs).abs() / d_rhs);
    }

    // 2. Euler Pentagonal Number Theorem: prod_{n>=1} (1 - q^n) = sum_{k in Z} (-1)^k q^{k(3k-1)/2}
    let q0 = 0.5_f64;
    let prod_val = euler_phi(q0, 200);
    let mut pent_sum = 1.0_f64; // k = 0
    for k in 1..=30i32 {
        let sign = if k % 2 == 1 { -1.0 } else { 1.0 };
        let e1 = (k * (3 * k - 1)) / 2;
        let e2 = (k * (3 * k + 1)) / 2;
        pent_sum += sign * (q0.powi(e1) + q0.powi(e2));
    }
    let pent_err = (prod_val - pent_sum).abs();

    // 3. Honest Failure Wall: Dropping the q^{1/24} vacuum Casimir prefactor breaks S-modularity!
    // At y = 3.0: phi(e^{-2pi/3}) / (sqrt(3) * phi(e^{-6pi})) = exp(pi*(3 - 1/3)/12) = exp(2pi/9) = 2.00999!
    let y_w = 3.0_f64;
    let phi_inv = euler_phi((-2.0 * PI / y_w).exp(), 500);
    let phi_dir = euler_phi((-2.0 * PI * y_w).exp(), 500);
    let wall_ratio = (y_w.sqrt() * phi_dir) / phi_inv;
    let wall_exact = (2.0 * PI / 9.0).exp();
    let wall_err = (wall_ratio - wall_exact).abs();

    println!(
        "DEDEKIND_ETA_ORACLE: mod_err={:.3e} delta_err={:.3e} pent_err={:.3e} wall_ratio={:.6} wall_exact={:.6} wall_err={:.3e}",
        max_mod_err, max_delta_err, pent_err, wall_ratio, wall_exact, wall_err
    );

    assert!(max_mod_err < 1e-13);
    assert!(max_delta_err < 1e-12);
    assert!(pent_err < 1e-14);
    assert!(wall_err < 1e-13);
    assert!(wall_ratio > 2.0);
    println!("DEDEKIND_ETA_MODULAR_ORACLE_PASS");
}
