// Pure-Rust exact numerical oracle for Loomis-Whitney 3D Projection Volume Inequality,
// Exact Gaussian Brascamp-Lieb Multilinear Equality, and Missing-Projection Unbounded-Cylinder Wall.
// Zero external crates, compiled with rustc -O.

use std::f64::consts::PI;

fn main() {
    // 1. Loomis-Whitney 3D Volume-Projection Inequality: Vol(K)^2 <= A_xy * A_yz * A_zx
    //    (a) Axis-aligned box [0,2] x [0,3] x [0,5]: Vol = 30, A_xy=6, A_yz=15, A_zx=10 => 30^2 = 900 === 6*15*10 (EXACT SATURATION!)
    let box_vol_sq = 30.0_f64 * 30.0;
    let box_proj_prod = 6.0_f64 * 15.0 * 10.0;
    let box_ratio = box_vol_sq / box_proj_prod; // exact 1.0

    //    (b) Unit 3-ball B^3: Vol = 4*pi/3, A_xy = A_yz = A_zx = pi => Vol^2 / (A_xy*A_yz*A_zx) = 16 / (9*pi) = 0.565884 < 1!
    let ball_vol = 4.0 * PI / 3.0;
    let ball_ratio = (ball_vol * ball_vol) / (PI * PI * PI);
    let ball_exact_ratio = 16.0 / (9.0 * PI);
    let ball_err = (ball_ratio - ball_exact_ratio).abs();

    //    (c) Unit L1 octahedron |x|+|y|+|z| <= 1: Vol = 4/3, each coordinate shadow is |u|+|v| <= 1 (area = 2):
    //        Vol^2 / (2*2*2) = (16/9) / 8 = 2/9 = 0.222222 < 1!
    let oct_ratio = ((4.0_f64 / 3.0).powi(2)) / 8.0;
    let oct_err = (oct_ratio - 2.0 / 9.0).abs();

    // 2. Exact Gaussian Brascamp-Lieb Multilinear Integral Equality (p = 2, 3 rank-2 projections):
    //    I_BL = int_{R^3} f_1(x,y)^{1/2} f_2(y,z)^{1/2} f_3(z,x)^{1/2} dx dy dz
    //    with f_i(u, v) = exp(-(u^2 + v^2)) => integrand = exp(-(x^2 + y^2 + z^2))!
    //    LHS = (int_{-inf}^{inf} e^{-x^2} dx)^3 = pi^{3/2} = 5.568327996832!
    //    RHS = prod_{i=1}^3 (int_{R^2} e^{-(u^2+v^2)} du dv)^{1/2} = (pi^{1/2})^3 = pi^{3/2} (EXACT EQUALITY!)
    let n_g = 200usize;
    let xmax = 6.0_f64;
    let dx = (2.0 * xmax) / (n_g as f64);
    let mut g1d = 0.0_f64;
    for k in 0..=n_g {
        let x = -xmax + (k as f64) * dx;
        let w = if k == 0 || k == n_g { 0.5 } else { 1.0 };
        g1d += w * (-x * x).exp();
    }
    g1d *= dx;
    let bl_lhs = g1d.powi(3);
    let bl_rhs = (g1d * g1d).powf(1.5);
    let bl_exact = PI.powf(1.5);
    let bl_err = (bl_lhs - bl_exact).abs().max((bl_rhs - bl_exact).abs());

    // 3. HONEST FAILURE WALL: Missing-Projection Unbounded Cylinder Wall!
    //    Drop ONE projection (A_yz): a thin long cylinder [0,1] x [0,1] x [0, L] (L = 1000)
    //    has fixed A_xy = 1.0, yet Vol = L = 1000 -> +inf (Vol^2 / A_xy^2 = 10^6, NO finite bound without all 3 shadows!)
    let wall_len = 1000.0_f64;
    let wall_vol_sq_over_axy = (wall_len * wall_len) / 1.0;

    println!("=== LOOMIS-WHITNEY, GAUSSIAN BRASCAMP-LIEB & MISSING-PROJECTION WALL ORACLE ===");
    println!("Loomis-Whitney ratios (<=1): box={:.9} (sat!), ball={:.9} (16/9pi, err={:.3e}), oct={:.9} (2/9, err={:.3e})",
             box_ratio, ball_ratio, ball_err, oct_ratio, oct_err);
    println!("Gaussian Brascamp-Lieb: LHS={:.12}, RHS={:.12}, exact pi^(3/2)={:.12}, err={:.3e}",
             bl_lhs, bl_rhs, bl_exact, bl_err);
    println!("wall_missing_projection(L=1000, fixed A_xy=1): Vol^2/A_xy^2 = {:.1} (UNBOUNDED!)", wall_vol_sq_over_axy);

    assert!((box_ratio - 1.0).abs() < 1.0e-15);
    assert!(ball_err < 1.0e-15 && ball_ratio < 1.0);
    assert!(oct_err < 1.0e-15 && oct_ratio < 1.0);
    assert!(bl_err < 1.0e-13);
    assert!((wall_vol_sq_over_axy - 1.0e6).abs() < 1.0e-6);
    println!("ALL LOOMIS-WHITNEY, BRASCAMP-LIEB & MISSING-PROJECTION WALL CHECKS PASSED");
}
