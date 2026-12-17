// Pure-Rust exact numerical oracle for Borell-TIS Gaussian Concentration Inequality
// on 1-Lipschitz Norm f(g) = ||g||_2 in R^2 (Rayleigh chi_2), Gaussian Poincare Variance,
// and Non-Lipschitz Quadratic g^2 Sub-Exponential Failure Wall.
// Zero external crates, compiled with rustc -O.

use std::f64::consts::PI;

fn main() {
    // 1. Exact 1-Lipschitz Function f(g) = ||g||_2 of Standard 2D Gaussian g ~ N(0, I_2):
    //    R = ||g||_2 follows exact Rayleigh density p(r) = r * exp(-r^2 / 2) on [0, inf)!
    //    Exact moments:
    //      E[R] = sqrt(pi / 2) = 1.253314137316
    //      E[R^2] = 2.0
    //      Var(R) = 2 - pi / 2 = 0.429203673205 <= 1.0 === E[||grad f||^2] (Gaussian Poincare!)
    //    Exact survival tail: P(R - E[R] >= t) = exp(-(E[R] + t)^2 / 2)!
    //    Borell-TIS guarantees P(R - E[R] >= t) <= exp(-t^2 / 2) for EVERY t >= 0!
    let mu = (0.5 * PI).sqrt();
    let var_exact = 2.0 - 0.5 * PI;

    // Verify moments numerically via Simpson quadrature on [0, 12]
    let n = 8000usize;
    let rmax = 12.0_f64;
    let dr = rmax / (n as f64);
    let mut m1 = 0.0_f64;
    let mut m2 = 0.0_f64;
    for k in 0..=n {
        let r = (k as f64) * dr;
        let w = if k == 0 || k == n { 1.0 } else if k % 2 == 1 { 4.0 } else { 2.0 };
        let pr = r * (-0.5 * r * r).exp();
        m1 += w * r * pr;
        m2 += w * r * r * pr;
    }
    m1 *= dr / 3.0;
    m2 *= dr / 3.0;
    let mu_err = (m1 - mu).abs();
    let var_err = ((m2 - m1 * m1) - var_exact).abs();

    // Check Borell-TIS tail bound across t in {0.5, 1.0, 2.0, 3.0, 5.0}: 0 violations!
    let ts = [0.5_f64, 1.0, 2.0, 3.0, 5.0];
    let mut btis_viols = 0usize;
    let mut ratio_t3 = 0.0_f64;
    for &t in &ts {
        let p_exact = (-0.5 * (mu + t) * (mu + t)).exp();
        let p_btis = (-0.5 * t * t).exp();
        if p_exact > p_btis + 1e-15 { btis_viols += 1; }
        if (t - 3.0).abs() < 1e-12 { ratio_t3 = p_btis / p_exact; }
    }

    // 2. HONEST FAILURE WALL: Non-Lipschitz Quadratic Function q(g) = g_1^2 + g_2^2 = R^2 (Exponential(1/2)!)
    //    E[R^2] = 2.0, exact survival tail P(R^2 - 2 >= t) = exp(-(t + 2) / 2) (only SUB-EXPONENTIAL exp(-t/2)!)
    //    At t = 8.0: true tail = exp(-5) = 6.7379e-3, while naive sub-Gaussian Borell-TIS bound exp(-t^2/2) = exp(-32) = 1.266e-14!
    //    True tail EXCEEDS sub-Gaussian bound by exp(27) = 5.320e11x (CATASTROPHIC NON-LIPSCHITZ VIOLATION!)
    let t_wall = 8.0_f64;
    let wall_true_tail = (-0.5 * (t_wall + 2.0)).exp();  // exp(-5)
    let wall_naive_sg  = (-0.5 * t_wall * t_wall).exp(); // exp(-32)
    let wall_viol_factor = wall_true_tail / wall_naive_sg; // exact exp(27) = 5.32048e11!
    let wall_err = (wall_viol_factor / (27.0_f64).exp() - 1.0).abs();

    println!("=== BORELL-TIS GAUSSIAN CONCENTRATION & NON-LIPSCHITZ QUADRATIC WALL ORACLE ===");
    println!("Rayleigh ||g||_2: mu={:.9} (err={:.3e}), Var={:.9} <= 1 (err={:.3e})", m1, mu_err, var_exact, var_err);
    println!("Borell-TIS(5 ts): viols={}/5, safety_ratio(t=3)={:.2}x", btis_viols, ratio_t3);
    println!("wall_non_lipschitz(R^2 at t=8): true=exp(-5)={:.3e} >> naive_SG=exp(-32)={:.3e} ({:.3e}x VIOLATION!)",
             wall_true_tail, wall_naive_sg, wall_viol_factor);

    assert!(mu_err < 1.0e-12 && var_err < 1.0e-12);
    assert!(var_exact < 0.43 && var_exact < 1.0);
    assert_eq!(btis_viols, 0);
    assert!(ratio_t3 > 90.0);
    assert!(wall_viol_factor > 5.0e11 && wall_err < 1.0e-12);
    println!("ALL BORELL-TIS GAUSSIAN & NON-LIPSCHITZ WALL CHECKS PASSED");
}
