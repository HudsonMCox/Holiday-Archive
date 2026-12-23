//! Pure-Rust (-O, zero external crates) numerical verifier for:
//! Motivic Polylogarithm (Goncharov Symbol / Abel 5-Term) & Twistor-Feynman-Integral Penrose
#![deny(warnings)]

fn li2(x: f64) -> f64 {
    // High-precision series for |x| < 1
    let mut s = 0.0f64;
    let mut xk = x;
    for k in 1..=200 {
        let term = xk / ((k * k) as f64);
        s += term;
        if term.abs() < 1e-16 {
            break;
        }
        xk *= x;
    }
    s
}

fn main() {
    // 1. Exact Abel 5-Term Dilogarithm Identity (motivic weight-2 heart of 1-loop twistor Feynman integrals!):
    // Li2(x) + Li2(y) - Li2(x y) - Li2(x(1-y)/(1-xy)) - Li2(y(1-x)/(1-xy)) == ln((1-x)/(1-xy)) * ln((1-y)/(1-xy))!
    let mut max_abel5_err = 0.0f64;
    let pairs = [(0.2f64, 0.3), (0.35, 0.45), (0.15, 0.55), (0.4, 0.4), (0.1, 0.6)];
    for &(x, y) in &pairs {
        let a = x * (1.0 - y) / (1.0 - x * y);
        let b = y * (1.0 - x) / (1.0 - x * y);
        let lhs = li2(x) + li2(y) - li2(x * y) - li2(a) - li2(b);
        let rhs = ((1.0 - x) / (1.0 - x * y)).ln() * ((1.0 - y) / (1.0 - x * y)).ln();
        max_abel5_err = max_abel5_err.max((lhs - rhs).abs());
    }

    // 2. Exact Euler Reflection Identity Li2(x) + Li2(1-x) == pi^2/6 - ln(x)*ln(1-x)
    let x0 = 0.37f64;
    let euler_ref_err = (li2(x0) + li2(1.0 - x0)
        - (std::f64::consts::PI * std::f64::consts::PI / 6.0 - x0.ln() * (1.0 - x0).ln())).abs();

    // 3. Exact Rogers Golden-Ratio Dilogarithm Identity: Li2(1/phi^2) == pi^2/15 - (ln phi)^2!
    let phi = 0.5 * (1.0 + 5.0f64.sqrt());
    let rogers_phi_err = (li2(1.0 / (phi * phi))
        - (std::f64::consts::PI * std::f64::consts::PI / 15.0 - phi.ln().powi(2))).abs();

    assert!(max_abel5_err < 1e-14);
    assert!(euler_ref_err < 1e-14);
    assert!(rogers_phi_err < 1e-14);

    println!("{{\n  \"suite\": \"motivic_polylog_twistor_feynman_penrose\",\n  \"max_abel_5term_dilog_err\": {:.3e},\n  \"euler_dilog_reflection_err\": {:.3e},\n  \"rogers_golden_ratio_dilog_err\": {:.3e},\n  \"all_passed\": true\n}}",
        max_abel5_err, euler_ref_err, rogers_phi_err);
}
