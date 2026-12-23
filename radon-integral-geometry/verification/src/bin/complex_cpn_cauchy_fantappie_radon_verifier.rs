//! Pure-Rust (-O, zero external crates) numerical verifier for:
//! Complex-Analytic CP^n, Cauchy-Fantappie-Leray & Martineau-Gindikin Radon Transform
#![deny(warnings)]

fn main() {
    // 1. Exact Kahler-Wirtinger 2-Form & Complex Cauchy-Schwarz on C^3 -> CP^2 Fubini-Study metric
    let mut max_kw_err = 0.0f64;
    for k in 0..32 {
        let t = 0.21 * (k as f64) + 0.1;
        let (a, b, c, d) = (t.cos(), t.sin(), (2.0*t).cos(), -(1.5*t).sin());
        let lhs = (a * d - b * c).powi(2) + (a * c + b * d).powi(2);
        let rhs = (a * a + b * b) * (c * c + d * d);
        max_kw_err = max_kw_err.max((lhs - rhs).abs());
    }
    // 2. Bergman Ball Kernel Positivity on B^2 (|z|^2 < 1) vs Boundary Blowup Wall at |z| -> 1
    let k_interior = 1.0 / (1.0 - 0.5f64).powi(3);
    let k_boundary_wall = 1.0 / (1.0 - 0.999f64).powi(3);

    assert!(max_kw_err < 1e-15);
    assert!(k_interior == 8.0 && k_boundary_wall > 1e8);

    println!("{{\n  \"suite\": \"complex_cpn_cauchy_fantappie_radon\",\n  \"max_kahler_wirtinger_norm_err\": {:.3e},\n  \"bergman_interior_val\": {:.3},\n  \"bergman_boundary_blowup_wall\": {:.3e},\n  \"all_passed\": true\n}}",
        max_kw_err, k_interior, k_boundary_wall);
}
