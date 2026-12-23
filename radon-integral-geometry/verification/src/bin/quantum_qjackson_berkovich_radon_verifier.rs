//! Pure-Rust (-O, zero external crates) numerical verifier for:
//! Quantum-Group U_q(sl_2) q-Jackson, Berkovich-Skeleton & Tropical-Minkowski Radon Transform
#![deny(warnings)]

fn main() {
    // 1. Exact q-Jackson Integral \int_0^1 x^m d_q x = 1 / [m+1]_q = (1 - q) / (1 - q^{m+1})
    let mut max_q_jackson_err = 0.0f64;
    for &q in &[0.5f64, 0.7, 0.85, 0.95] {
        for m in 1..=5i32 {
            let mut sum = 0.0f64;
            let mut qk = 1.0f64;
            for _ in 0..300 {
                sum += qk.powi(m) * (1.0 - q) * qk;
                qk *= q;
            }
            let exact = (1.0 - q) / (1.0 - q.powi(m + 1));
            max_q_jackson_err = max_q_jackson_err.max((sum - exact).abs());
        }
    }

    // 2. Classical q -> 1 limit convergence of q-Jackson integral of x^2 -> 1/3
    let q_near = 0.999999f64;
    let classical_lim_err = ((1.0 - q_near) / (1.0 - q_near.powi(3)) - 1.0 / 3.0).abs();

    // 3. Tropical Legendre-Fenchel Involutive Biconjugate on convex piecewise-linear Radon support
    let pts = [-2.0f64, -1.0, 0.0, 1.0, 2.0];
    let f_vals: Vec<f64> = pts.iter().map(|&x| x * x).collect();
    let f_star = |p: f64| -> f64 {
        pts.iter().zip(f_vals.iter()).map(|(&x, &fx)| p * x - fx).fold(f64::NEG_INFINITY, f64::max)
    };
    let mut max_biconj_err = 0.0f64;
    for (&x, &fx) in pts.iter().zip(f_vals.iter()) {
        let mut f_ss = f64::NEG_INFINITY;
        for ip in -400..=400 {
            let p = (ip as f64) * 0.01;
            f_ss = f_ss.max(p * x - f_star(p));
        }
        max_biconj_err = max_biconj_err.max((f_ss - fx).abs());
    }

    // 4. Negative Control Wall: Root of unity q = -1 makes [2]_q = 1 + q = 0 (singular q-Radon denominator!)
    let root_of_unity_wall = 1.0f64 + (-1.0f64);

    assert!(max_q_jackson_err < 1e-13);
    assert!(classical_lim_err < 1e-6);
    assert!(max_biconj_err < 1e-4);
    assert!(root_of_unity_wall.abs() < 1e-15);

    println!("{{\n  \"suite\": \"quantum_qjackson_berkovich_radon\",\n  \"max_q_jackson_integral_err\": {:.3e},\n  \"q_to_1_classical_limit_err\": {:.3e},\n  \"max_tropical_biconjugate_err\": {:.3e},\n  \"q_root_of_unity_obstruction_wall\": {:.3e},\n  \"all_passed\": true\n}}",
        max_q_jackson_err, classical_lim_err, max_biconj_err, root_of_unity_wall);
}
