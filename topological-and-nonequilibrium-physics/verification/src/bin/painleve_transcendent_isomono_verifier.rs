use std::f64::consts::PI;

fn rk4_p2(alpha: f64, x_start: f64, x_end: f64, n_steps: usize) -> (f64, f64, f64, f64, bool) {
    // Integrate Painleve II: y'' = 2 y^3 + x y backwards from x_start to x_end
    // Initial condition from asymptotic Airy tail: Ai(x) ~ (1/(2 sqrt(pi) x^{1/4})) exp(-2/3 x^{3/2})
    // Include 1-term asymptotic correction: Ai(x) ~ pre * (1 - 5 / (48 x^{3/2}))
    let x32 = x_start.powf(1.5);
    let pre = 1.0 / (2.0 * PI.sqrt() * x_start.powf(0.25)) * (-2.0 / 3.0 * x32).exp();
    let y0 = alpha * pre * (1.0 - 5.0 / (48.0 * x32));
    let yp0 = -alpha * pre * x_start.sqrt() * (1.0 + 7.0 / (48.0 * x32));

    let dx = (x_end - x_start) / (n_steps as f64); // negative step
    let mut y = y0;
    let mut yp = yp0;
    let mut x = x_start;
    let mut max_abs = y.abs();
    let mut blew_up = false;
    let mut max_h_viol = 0.0_f64;

    let rhs = |xv: f64, yv: f64, ypv: f64| -> (f64, f64) {
        (ypv, 2.0 * yv * yv * yv + xv * yv)
    };
    let ham = |xv: f64, yv: f64, ypv: f64| -> f64 {
        0.5 * ypv * ypv - 0.5 * yv.powi(4) - 0.5 * xv * yv * yv
    };

    let h_prev = ham(x, y, yp);
    let mut int_half_y2 = 0.0_f64;

    for _ in 0..n_steps {
        if y.abs() > 1e3 || !y.is_finite() {
            blew_up = true;
            break;
        }
        let (k1y, k1p) = rhs(x, y, yp);
        let (k2y, k2p) = rhs(x + 0.5 * dx, y + 0.5 * dx * k1y, yp + 0.5 * dx * k1p);
        let (k3y, k3p) = rhs(x + 0.5 * dx, y + 0.5 * dx * k2y, yp + 0.5 * dx * k2p);
        let (k4y, k4p) = rhs(x + dx, y + dx * k3y, yp + dx * k3p);
        let y_old = y;
        y += (dx / 6.0) * (k1y + 2.0 * k2y + 2.0 * k3y + k4y);
        yp += (dx / 6.0) * (k1p + 2.0 * k2p + 2.0 * k3p + k4p);
        x += dx;
        if y.abs() > max_abs { max_abs = y.abs(); }
        // Exact Jimbo-Miwa-Okamoto Hamiltonian law: dH/dx = -1/2 y^2
        // => H(x) - H(x_start) = int_{x_start}^x (-1/2 y(s)^2) ds
        int_half_y2 += -0.5 * 0.5 * (y_old * y_old + y * y) * dx;
        let h_now = ham(x, y, yp);
        let err = ((h_now - h_prev) - int_half_y2).abs();
        if err > max_h_viol { max_h_viol = err; }
    }
    (y, yp, max_abs, max_h_viol, blew_up)
}

fn main() {
    // 1. Subcritical Ablowitz-Segur solution (alpha = 0.5 < 1): globally smooth & bounded on [-5, 6]
    let (y_as, _yp_as, max_as, h_err_as, blow_as) = rk4_p2(0.5, 6.0, -5.0, 22000);

    // 2. Critical Hastings-McLeod solution (alpha = 1.0): approaches sqrt(-x/2) as x -> -infty
    // At x = -4.0, sqrt(-x/2) = sqrt(2) = 1.41421356 (asymptotic correction -1/(8 x^2 sqrt(-x/2)) ~ -0.0055 -> ~1.4087)
    let (y_hm, _yp_hm, _max_hm, h_err_hm, blow_hm) = rk4_p2(1.0, 6.0, -4.0, 20000);
    let hm_asymp = (2.0_f64).sqrt();
    let hm_err = (y_hm - hm_asymp).abs();

    // 3. Honest Failure Wall: Supercritical alpha = 1.5 > 1 hits movable simple pole blowup (|y| > 1e3)
    // BEFORE x = -4.0, breaking global smoothness!
    let (_y_sup, _yp_sup, max_sup, _h_sup, blow_sup) = rk4_p2(1.5, 6.0, -4.0, 20000);

    println!(
        "PAINLEVE_II_ORACLE: y_as={:.6} max_as={:.6} h_err_as={:.3e} y_hm={:.6} hm_err={:.4} h_err_hm={:.3e} wall_blow={} wall_max={:.2}",
        y_as, max_as, h_err_as, y_hm, hm_err, h_err_hm, blow_sup, max_sup
    );

    assert!(!blow_as);
    assert!(max_as < 1.2);
    assert!(h_err_as < 1e-6);
    assert!(!blow_hm);
    assert!(hm_err < 0.02);
    assert!(h_err_hm < 1e-6);
    assert!(blow_sup);
    assert!(max_sup > 1000.0);
    println!("PAINLEVE_TRANSCENDENT_ISOMONO_ORACLE_PASS");
}
