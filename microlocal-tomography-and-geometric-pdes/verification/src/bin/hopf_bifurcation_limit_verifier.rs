fn rk4_hopf(mu: f64, omega: f64, cubic_sign: f64, mut x: f64, mut y: f64, dt: f64, steps: usize) -> (f64, bool) {
    // dx/dt = mu*x - omega*y + cubic_sign * x*(x^2 + y^2)
    // dy/dt = omega*x + mu*y + cubic_sign * y*(x^2 + y^2)
    let rhs = |xv: f64, yv: f64| -> (f64, f64) {
        let r2 = xv * xv + yv * yv;
        (mu * xv - omega * yv + cubic_sign * xv * r2, omega * xv + mu * yv + cubic_sign * yv * r2)
    };
    for _ in 0..steps {
        let r = x.hypot(y);
        if r > 1000.0 || !r.is_finite() {
            return (r, true);
        }
        let (k1x, k1y) = rhs(x, y);
        let (k2x, k2y) = rhs(x + 0.5 * dt * k1x, y + 0.5 * dt * k1y);
        let (k3x, k3y) = rhs(x + 0.5 * dt * k2x, y + 0.5 * dt * k2y);
        let (k4x, k4y) = rhs(x + dt * k3x, y + dt * k3y);
        x += (dt / 6.0) * (k1x + 2.0 * k2x + 2.0 * k3x + k4x);
        y += (dt / 6.0) * (k1y + 2.0 * k2y + 2.0 * k3y + k4y);
    }
    (x.hypot(y), false)
}

fn main() {
    let omega = 2.0_f64;
    // 1. Subcritical parameter mu = -0.5 < 0 (supercritical normal form cubic_sign = -1): origin globally attracting!
    let (r_sub, blow_sub) = rk4_hopf(-0.5, omega, -1.0, 1.0, 0.0, 0.005, 4000); // T = 20 => e^{-10} ~ 4.5e-5

    // 2. Supercritical parameter mu = +0.64 > 0: stable limit cycle of exact radius r* = sqrt(0.64) = 0.8000!
    // Converges from BOTH inside (r0 = 0.2) AND outside (r0 = 1.5)!
    let (r_in, blow_in) = rk4_hopf(0.64, omega, -1.0, 0.2, 0.0, 0.005, 4000);
    let (r_out, blow_out) = rk4_hopf(0.64, omega, -1.0, 1.5, 0.0, 0.005, 4000);
    let r_star = 0.8_f64;
    let in_err = (r_in - r_star).abs();
    let out_err = (r_out - r_star).abs();

    // 3. Honest Failure Wall (Subcritical Destabilizing Cubic +r^3 at mu = -0.25):
    // Unstable limit cycle at r_c = sqrt(0.25) = 0.5; starting at r0 = 0.8 > 0.5 blows up in finite time!
    let (r_wall, blow_wall) = rk4_hopf(-0.25, omega, 1.0, 0.8, 0.0, 0.002, 2000);

    println!(
        "HOPF_BIFURCATION_ORACLE: r_sub={:.3e} r_in={:.8} in_err={:.3e} r_out={:.8} out_err={:.3e} wall_blow={} wall_r={:.1}",
        r_sub, r_in, in_err, r_out, out_err, blow_wall, r_wall
    );

    assert!(!blow_sub && r_sub < 1e-4);
    assert!(!blow_in && in_err < 1e-8);
    assert!(!blow_out && out_err < 1e-8);
    assert!(blow_wall && r_wall > 1000.0);
    println!("HOPF_BIFURCATION_LIMIT_ORACLE_PASS");
}
