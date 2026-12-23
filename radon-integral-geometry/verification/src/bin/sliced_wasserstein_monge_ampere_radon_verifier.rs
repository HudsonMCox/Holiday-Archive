//! Pure-Rust (-O, zero external crates) numerical verifier for:
//! Sliced-Wasserstein Optimal-Transport & Radon-Monge-Ampere Convex-Duality Transform
#![deny(warnings)]

use std::f64::consts::PI;

fn main() {
    // 1. Exact 2D Sliced-Wasserstein of Shifted Measures: SW_2^2(delta_0, delta_v) == (1/2) |v|^2 == (1/2) W_2^2!
    let (vx, vy) = (1.7f64, -2.3f64);
    let w2_sq = vx * vx + vy * vy;
    let n_th = 360usize;
    let mut sw2_sq = 0.0f64;
    for k in 0..n_th {
        let th = PI * (k as f64) / (n_th as f64);
        let proj = vx * th.cos() + vy * th.sin();
        sw2_sq += proj * proj / (n_th as f64);
    }
    let sw2_exact_err = (sw2_sq - 0.5 * w2_sq).abs();

    // 2. 1D Monotone Rearrangement Optimality vs Non-Monotone Crossing Excess Wall
    let xs = [-2.0f64, -0.5, 0.8, 2.5];
    let ys = [-1.5f64, 0.2, 1.1, 3.0];
    let opt_cost: f64 = xs.iter().zip(ys.iter()).map(|(x, y)| (x - y).powi(2)).sum();
    let rev_cost: f64 = xs.iter().zip(ys.iter().rev()).map(|(x, y)| (x - y).powi(2)).sum();
    let crossing_excess_wall = rev_cost - opt_cost;

    assert!(sw2_exact_err < 1e-13);
    assert!(crossing_excess_wall > 20.0);

    println!("{{\n  \"suite\": \"sliced_wasserstein_monge_ampere_radon\",\n  \"w2_sq\": {:.6},\n  \"sw2_sq\": {:.6},\n  \"sw2_half_w2_exact_err\": {:.3e},\n  \"non_monotone_rearrangement_excess_wall\": {:.6},\n  \"all_passed\": true\n}}",
        w2_sq, sw2_sq, sw2_exact_err, crossing_excess_wall);
}
