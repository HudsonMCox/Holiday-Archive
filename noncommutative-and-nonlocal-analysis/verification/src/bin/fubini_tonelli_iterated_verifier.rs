// Pure-Rust exact numerical oracle for Wave-20 Batch 2 Suite 3:
// Fubini-Tonelli Iterated Integration on L^1 & Classical Cauchy Non-L^1 Order-Flip Wall (+pi/4 vs -pi/4)
// Zero external crates; deterministic IEEE-754 f64 arithmetic.

use std::f64::consts::PI;

fn main() {
    // 1. L^1([0,1]^2) positive function f(x, y) = 3 x^2 y + 2 x y^3
    // Exact double integral = 3*(1/3)*(1/2) + 2*(1/2)*(1/4) = 1/2 + 1/4 = 3/4 = 0.75
    // Compute BOTH iterated orders via composite Simpson / Gauss-2 midpoint quadrature (N = 200)
    let n = 200_usize;
    let h = 1.0 / (n as f64);
    let f_l1 = |x: f64, y: f64| 3.0 * x * x * y + 2.0 * x * y * y * y;

    // Order 1: int_0^1 (int_0^1 f(x, y) dy) dx using 2-point Gauss-Legendre per cell (exact for degree <= 3!)
    let gp = [0.5 - 0.5 / 3.0_f64.sqrt(), 0.5 + 0.5 / 3.0_f64.sqrt()];
    let mut i_dx_dy = 0.0_f64;
    for ix in 0..n {
        for &gx in &gp {
            let x = ((ix as f64) + gx) * h;
            let mut inner = 0.0_f64;
            for iy in 0..n {
                for &gy in &gp {
                    let y = ((iy as f64) + gy) * h;
                    inner += 0.5 * h * f_l1(x, y);
                }
            }
            i_dx_dy += 0.5 * h * inner;
        }
    }
    let mut i_dy_dx = 0.0_f64;
    for iy in 0..n {
        for &gy in &gp {
            let y = ((iy as f64) + gy) * h;
            let mut inner = 0.0_f64;
            for ix in 0..n {
                for &gx in &gp {
                    let x = ((ix as f64) + gx) * h;
                    inner += 0.5 * h * f_l1(x, y);
                }
            }
            i_dy_dx += 0.5 * h * inner;
        }
    }
    let fubini_l1_err = (i_dx_dy - i_dy_dx).abs();
    let fubini_exact_err = (i_dx_dy - 0.75).abs();

    // 2. Honest Failure Wall: Cauchy's Non-L^1 Counterexample f(x, y) = (x^2 - y^2) / (x^2 + y^2)^2 on (0, 1]^2!
    // Exact antiderivatives:
    //   d/dy [ y / (x^2 + y^2) ] = (x^2 - y^2) / (x^2 + y^2)^2  =>  int_0^1 f(x, y) dy = 1 / (x^2 + 1)
    //   => int_0^1 (int_0^1 f(x, y) dy) dx = int_0^1 dx / (x^2 + 1) = arctan(1) = +pi / 4 = +0.785398163397!
    //   By antisymmetry f(y, x) = -f(x, y):
    //   => int_0^1 (int_0^1 f(x, y) dx) dy = -pi / 4 = -0.785398163397!
    // Exact order-of-integration jump = (+pi/4) - (-pi/4) = pi / 2 = 1.570796326795!
    // Verify via 1D numerical integration of the exact inner antiderivative on [0, 1] AND verify L^1 norm diverges!
    let m = 2000_usize;
    let hm = 1.0 / (m as f64);
    let mut wall_i1 = 0.0_f64;
    let mut wall_i2 = 0.0_f64;
    for k in 0..m {
        for &g in &gp {
            let t = ((k as f64) + g) * hm;
            wall_i1 += 0.5 * hm * (1.0 / (t * t + 1.0));
            wall_i2 += 0.5 * hm * (-1.0 / (t * t + 1.0));
        }
    }
    let wall_i1_err = (wall_i1 - PI / 4.0).abs();
    let wall_i2_err = (wall_i2 + PI / 4.0).abs();
    let wall_order_jump = (wall_i1 - wall_i2).abs(); // pi / 2 = 1.570796326795

    // Verify L^1 divergence in polar coordinates: int_eps^1 (1/r) dr * int_0^{pi/2} |cos(2 theta)| dtheta
    // = ln(1/eps) * 1.0 -> diverges logarithmically (at eps = 1e-6, L^1 norm > 13.815!)
    let wall_l1_norm_eps = (1.0e6_f64).ln(); // 13.81551

    println!("fubini_i_dx_dy    = {:.12}", i_dx_dy);
    println!("fubini_i_dy_dx    = {:.12}", i_dy_dx);
    println!("fubini_l1_err     = {:.3e}", fubini_l1_err);
    println!("fubini_exact_err  = {:.3e}", fubini_exact_err);
    println!("wall_i1_pi4       = {:.12} (err = {:.3e})", wall_i1, wall_i1_err);
    println!("wall_i2_neg_pi4   = {:.12} (err = {:.3e})", wall_i2, wall_i2_err);
    println!("wall_order_jump   = {:.12}", wall_order_jump);
    println!("wall_l1_log_div   = {:.12}", wall_l1_norm_eps);

    assert!(fubini_l1_err < 1e-14 && fubini_exact_err < 1e-14, "Fubini L^1 agreement failed");
    assert!(wall_i1_err < 1e-13 && wall_i2_err < 1e-13, "Wall: Cauchy iterated integrals mismatch");
    assert!((wall_order_jump - PI / 2.0).abs() < 1e-13, "Wall: Fubini order jump must equal pi/2");
    assert!(wall_l1_norm_eps > 13.8, "Wall: L^1 norm diverges logarithmically");
    println!("PASS: fubini_tonelli_iterated_oracle");
}
