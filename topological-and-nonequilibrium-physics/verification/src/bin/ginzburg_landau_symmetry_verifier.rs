// Pure-Rust exact numerical oracle for Ginzburg-Landau phi^4 Spontaneous Symmetry Breaking,
// Exact Landau Factor-of-2 Susceptibility Ratio, Condensation Energy, and b < 0 Instability Wall.
// Zero external crates, compiled with rustc -O.

fn main() {
    // 1. Ginzburg-Landau Free Energy F(phi; a, b) = (a/2)*phi^2 + (b/4)*phi^4 with b = 1.0:
    //    Symmetric phase (a > 0): unique minimum phi* = 0, F(0) = 0, susceptibility chi_+ = 1 / F''(0) = 1 / a.
    //    Broken phase (a < 0): two degenerate Z_2 vacua phi* = +/- sqrt(-a / b),
    //      F(phi*) = -a^2 / (4*b) < 0 (exact condensation energy gain!),
    //      F''(phi*) = a + 3*b*(phi*)^2 = -2*a > 0 => susceptibility chi_- = 1 / (-2*a)!
    //    EXACT Universal Landau Critical Amplitude Ratio: chi_+(|a|) / chi_-(-|a|) === 2.000000 for ALL |a| > 0!
    let b = 1.0_f64;
    let a_vals = [0.25_f64, 0.5, 1.0, 2.0, 4.0];
    let mut max_ratio_err = 0.0_f64;
    let mut max_cond_err = 0.0_f64;
    let mut max_grad_err = 0.0_f64;
    for &abs_a in &a_vals {
        let a_pos = abs_a;
        let a_neg = -abs_a;
        let phi_star = (-a_neg / b).sqrt();
        let grad_star = a_neg * phi_star + b * phi_star.powi(3);
        let f_star = 0.5 * a_neg * phi_star.powi(2) + 0.25 * b * phi_star.powi(4);
        let f_exact = -(abs_a * abs_a) / (4.0 * b);
        let chi_pos = 1.0 / a_pos;
        let f_dd_neg = a_neg + 3.0 * b * phi_star.powi(2);
        let chi_neg = 1.0 / f_dd_neg;
        let amp_ratio = chi_pos / chi_neg;

        max_grad_err = max_grad_err.max(grad_star.abs());
        max_cond_err = max_cond_err.max((f_star - f_exact).abs());
        max_ratio_err = max_ratio_err.max((amp_ratio - 2.0).abs());
    }

    // Exact Z_2 vacuum degeneracy F(+phi*) === F(-phi*) and unstable barrier height at phi = 0 for a = -2:
    let phi_m2 = (2.0_f64).sqrt();
    let f_plus = -phi_m2.powi(2) + 0.25 * phi_m2.powi(4);  // exact -1.0
    let f_minus = -(-phi_m2).powi(2) + 0.25 * (-phi_m2).powi(4); // exact -1.0
    let z2_symm_err = (f_plus - f_minus).abs();
    let barrier_height = 0.0 - f_plus; // exact +1.0!

    // 2. HONEST FAILURE WALL: Inverted Quartic Coupling b = -1.0 < 0 (Thermodynamic Vacuum Collapse)!
    //    Even with positive mass a = +1.0 > 0, F(phi) = 0.5*phi^2 - 0.25*phi^4 -> -infinity as |phi| -> inf!
    //    At phi = 10: F(10) = 50 - 2500 = -2450.0 (unbounded below, no stable global vacuum!)
    let wall_f_phi10: f64 = 0.5 * 100.0 - 0.25 * 10000.0; // exact -2450.0
    let wall_f_phi100: f64 = 0.5 * 1.0e4 - 0.25 * 1.0e8;  // exact -24,995,000.0

    println!("=== GINZBURG-LANDAU PHI^4 SYMMETRY BREAKING & B<0 INSTABILITY WALL ORACLE ===");
    println!("Landau(5 |a| values): chi_+/chi_-=2.0 err={:.3e}, cond_E err={:.3e}, grad err={:.3e}",
             max_ratio_err, max_cond_err, max_grad_err);
    println!("Z_2 vacua(a=-2): F(+sqrt2)=F(-sqrt2)={:.6} (symm_err={:.3e}), barrier={:.6}",
             f_plus, z2_symm_err, barrier_height);
    println!("wall_negative_quartic(b=-1, a=+1): F(10)={:.1}, F(100)={:.1} (UNBOUNDED BELOW!)",
             wall_f_phi10, wall_f_phi100);

    assert!(max_ratio_err < 1.0e-15);
    assert!(max_cond_err < 1.0e-14);
    assert!(max_grad_err < 1.0e-14);
    assert!(z2_symm_err < 1.0e-15 && (barrier_height - 1.0).abs() < 1e-14);
    assert!((wall_f_phi10 + 2450.0).abs() < 1e-12 && wall_f_phi100 < -2.4e7);
    println!("ALL GINZBURG-LANDAU SYMMETRY BREAKING & B<0 INSTABILITY WALL CHECKS PASSED");
}
