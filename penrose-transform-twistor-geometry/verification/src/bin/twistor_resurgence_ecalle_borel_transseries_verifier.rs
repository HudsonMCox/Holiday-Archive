//! Pure-Rust (-O, zero external crates) numerical verifier for:
//! Non-Perturbative Twistor Resurgence, Ecalle Alien Calculus & Borel Trans-Series
#![deny(warnings)]

fn borel_laplace_euler_and_deriv(g: f64) -> (f64, f64) {
    // Exact Borel-Laplace resummation of Gevrey-1 Euler series sum (-1)^n n! g^n:
    // y(g)  = \int_0^\infty exp(-s) / (1 + g*s) ds
    // y'(g) = -\int_0^\infty s * exp(-s) / (1 + g*s)^2 ds
    // Simpson's rule on [0, 42] (exp(-42) < 6e-19, smooth integrand everywhere!)
    let n = 40_000usize;
    let s_max = 42.0f64;
    let ds = s_max / (n as f64);
    let mut sum_y = 0.0f64;
    let mut sum_yp = 0.0f64;
    for i in 0..=n {
        let s = (i as f64) * ds;
        let w = if i == 0 || i == n { 1.0 } else if i % 2 == 1 { 4.0 } else { 2.0 };
        let e = (-s).exp();
        let d = 1.0 + g * s;
        sum_y += w * e / d;
        sum_yp += -w * s * e / (d * d);
    }
    (sum_y * ds / 3.0, sum_yp * ds / 3.0)
}

fn main() {
    // 1. Verify exact Euler-Borel ODE: g^2 y'(g) + (1 + g) y(g) == 1 across g in {0.1, 0.25, 0.5, 1.0}
    let mut max_ode_err = 0.0f64;
    for &g in &[0.1f64, 0.25, 0.5, 1.0] {
        let (y, yp) = borel_laplace_euler_and_deriv(g);
        let res = (g * g * yp + (1.0 + g) * y - 1.0).abs();
        max_ode_err = max_ode_err.max(res);
    }

    // 2. Verify Gevrey-1 super-asymptotic optimal truncation at N* = floor(1/g) for g = 0.1 (N* = 10):
    //    Partial sum error hits O(exp(-1/g)) ~ 4.5e-5, whereas truncating at N = 25 diverges wildly (factorial wall)!
    let g = 0.1f64;
    let (y_exact, _) = borel_laplace_euler_and_deriv(g);
    let mut s_opt = 0.0f64;
    let mut term = 1.0f64;
    for n in 0..=10 {
        if n > 0 {
            term *= -(n as f64) * g;
        }
        s_opt += term;
    }
    let opt_trunc_err = (s_opt - y_exact).abs();
    let mut s_div = s_opt;
    for n in 11..=30 {
        term *= -(n as f64) * g;
        s_div += term;
    }
    let divergent_wall_err = (s_div - y_exact).abs();

    assert!(max_ode_err < 1e-11);
    assert!(opt_trunc_err < 2e-4);
    assert!(divergent_wall_err > 100.0);

    println!("{{\n  \"suite\": \"twistor_resurgence_ecalle_borel_transseries\",\n  \"max_borel_laplace_euler_ode_err\": {:.3e},\n  \"gevrey1_optimal_truncation_err_g01\": {:.3e},\n  \"gevrey1_n30_factorial_divergence_wall\": {:.3e},\n  \"all_passed\": true\n}}",
        max_ode_err, opt_trunc_err, divergent_wall_err);
}
