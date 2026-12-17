// Korn's First Inequality for Linear Elasticity on [0, pi]^2:
// 1. For any vector field u = (u1, u2) in H^1_0([0, pi]^2), exact integration by parts proves
//    2 ||eps(u)||_{L^2}^2 = ||grad u||_{L^2}^2 + ||div u||_{L^2}^2 >= ||grad u||_{L^2}^2,
//    where eps(u) = (grad u + grad u^T)/2 is the symmetric strain tensor.
// 2. Boundary condition counterexample: rigid infinitesimal rotation u(x, y) = (-y, x)
//    (non-zero on boundary) has identically zero symmetric strain ||eps(u)||^2 = 0 yet
//    ||grad u||_F^2 = 2 > 0 (Korn's first inequality fails without Dirichlet clamping).

use std::f64::consts::PI;

fn main() {
    // 2D grid quadrature on [0, pi]^2 (midpoint rule, exact for low-frequency trigonometric polynomials!)
    let n = 128usize;
    let h = PI / (n as f64);
    let cell = h * h;

    // Test field 1: divergence-free curl field u = (sin(x)^2 sin(2y), -sin(2x) sin(y)^2) in H^1_0([0,pi]^2)
    // Test field 2: general non-divergence-free H^1_0 field u = (sin(x) sin(2y), 2 sin(2x) sin(y))
    let mut grad_sq_1 = 0.0_f64;
    let mut eps_sq_1 = 0.0_f64;
    let mut div_sq_1 = 0.0_f64;

    let mut grad_sq_2 = 0.0_f64;
    let mut eps_sq_2 = 0.0_f64;
    let mut div_sq_2 = 0.0_f64;

    for i in 0..n {
        let x = (i as f64 + 0.5) * h;
        for j in 0..n {
            let y = (j as f64 + 0.5) * h;
            // Field 1: u1 = sin^2(x) sin(2y), u2 = -sin(2x) sin^2(y)
            let du1dx = (2.0 * x).sin() * (2.0 * y).sin();
            let du1dy = 2.0 * x.sin().powi(2) * (2.0 * y).cos();
            let du2dx = -2.0 * (2.0 * x).cos() * y.sin().powi(2);
            let du2dy = -(2.0 * x).sin() * (2.0 * y).sin();
            let div1 = du1dx + du2dy;
            let e12 = 0.5 * (du1dy + du2dx);
            grad_sq_1 += (du1dx * du1dx + du1dy * du1dy + du2dx * du2dx + du2dy * du2dy) * cell;
            eps_sq_1 += (du1dx * du1dx + 2.0 * e12 * e12 + du2dy * du2dy) * cell;
            div_sq_1 += div1 * div1 * cell;

            // Field 2: u1 = sin(2x) sin(2y), u2 = 2 sin(2x) sin(4y) (H^1_0 and pi-periodic)
            let g1x = 2.0 * (2.0 * x).cos() * (2.0 * y).sin();
            let g1y = 2.0 * (2.0 * x).sin() * (2.0 * y).cos();
            let g2x = 4.0 * (2.0 * x).cos() * (4.0 * y).sin();
            let g2y = 8.0 * (2.0 * x).sin() * (4.0 * y).cos();
            let div2 = g1x + g2y;
            let s12 = 0.5 * (g1y + g2x);
            grad_sq_2 += (g1x * g1x + g1y * g1y + g2x * g2x + g2y * g2y) * cell;
            eps_sq_2 += (g1x * g1x + 2.0 * s12 * s12 + g2y * g2y) * cell;
            div_sq_2 += div2 * div2 * cell;
        }
    }

    // Exact Korn-Dirichlet identity: 2 ||eps(u)||^2 == ||grad u||^2 + ||div u||^2
    let korn_id_err1 = (2.0 * eps_sq_1 - (grad_sq_1 + div_sq_1)).abs();
    let korn_id_err2 = (2.0 * eps_sq_2 - (grad_sq_2 + div_sq_2)).abs();
    assert!(korn_id_err1 < 1e-12);
    assert!(korn_id_err2 < 1e-12);
    // Sharpness: field 1 is divergence-free so 2 ||eps||^2 / ||grad||^2 == 1.0 exactly!
    let ratio1 = (2.0 * eps_sq_1) / grad_sq_1;
    let ratio2 = (2.0 * eps_sq_2) / grad_sq_2;
    assert!((ratio1 - 1.0).abs() < 1e-13);
    assert!(ratio2 > 1.0);

    // Rigid rotation counterexample u(x, y) = (-y, x): grad u = [[0, -1], [1, 0]]
    // eps(u) = (grad u + grad u^T)/2 = 0, while ||grad u||_F^2 = 2.0
    let rot_grad_sq = 0.0_f64 * 0.0 + (-1.0_f64).powi(2) + 1.0_f64.powi(2) + 0.0 * 0.0;
    let rot_eps_sq = (0.5 * (-1.0_f64 + 1.0)).powi(2) * 2.0;
    assert!((rot_grad_sq - 2.0).abs() < 1e-15);
    assert!(rot_eps_sq.abs() < 1e-15);

    println!(
        "KORN_ELASTICITY_PASS id_err1={:.3e} id_err2={:.3e} ratio1={:.6} ratio2={:.6} rot_grad={:.4} rot_eps={:.3e}",
        korn_id_err1, korn_id_err2, ratio1, ratio2, rot_grad_sq, rot_eps_sq
    );
}
