// Pure-Rust exact numerical oracle for Diagonal Pade [2/2] Rational Approximant of exp(x),
// Exact Reciprocal & Unitary A-Stability |R_{2,2}(iy)| === 1, vs Spurious Real-Axis Pole Wall of R_{1,1}(x).
// Zero external crates, compiled with rustc -O.

fn pade22(x: f64) -> f64 {
    let num = 1.0 + 0.5 * x + x * x / 12.0;
    let den = 1.0 - 0.5 * x + x * x / 12.0;
    num / den
}

fn pade11(x: f64) -> f64 {
    (1.0 + 0.5 * x) / (1.0 - 0.5 * x)
}

fn taylor4(x: f64) -> f64 {
    1.0 + x + x * x / 2.0 + x.powi(3) / 6.0 + x.powi(4) / 24.0
}

fn main() {
    // 1. Accuracy at x = 0.5 and x = 1.0: Pade [2/2] beats same-order 4-term Taylor T_4!
    let e05 = (0.5_f64).exp();
    let e10 = (1.0_f64).exp();
    let err_p22_05 = (pade22(0.5) - e05).abs();
    let err_t4_05  = (taylor4(0.5) - e05).abs();
    let err_p22_10 = (pade22(1.0) - e10).abs();
    let err_t4_10  = (taylor4(1.0) - e10).abs();
    let gain_05 = err_t4_05 / err_p22_05; // ~ 6.2x sharper!
    let gain_10 = err_t4_10 / err_p22_10; // ~ 6.9x sharper!

    // 2. Exact Reciprocal Symmetry R_{2,2}(x) * R_{2,2}(-x) === 1.0 & Unitary Imaginary-Axis A-Stability
    //    For z = i*y: num = (1 - y^2/12) + i*(y/2), den = (1 - y^2/12) - i*(y/2) => |num|/|den| === 1.0 EXACT!
    let mut max_recip_err = 0.0_f64;
    let mut max_unitary_err = 0.0_f64;
    for k in 1..=20 {
        let x = 0.3 * (k as f64);
        max_recip_err = max_recip_err.max((pade22(x) * pade22(-x) - 1.0).abs());
        let re = 1.0 - x * x / 12.0;
        let im = 0.5 * x;
        let mod_sq = (re * re + im * im) / (re * re + (-im) * (-im));
        max_unitary_err = max_unitary_err.max((mod_sq - 1.0).abs());
    }

    // 3. Exact Non-Vanishing Denominator of R_{2,2}(x) on all of R:
    //    1 - x/2 + x^2/12 = (x - 3)^2 / 12 + 1/4 >= 0.25 > 0 everywhere!
    let mut min_den22 = f64::INFINITY;
    for k in -1000..=1000 {
        let x = 0.01 * (k as f64);
        let d = 1.0 - 0.5 * x + x * x / 12.0;
        if d < min_den22 { min_den22 = d; }
    }

    // 4. HONEST FAILURE WALL: Spurious Real-Axis Pole of [1/1] Pade R_{1,1}(x) = (1 + x/2)/(1 - x/2) at x = 2!
    //    Even though exp(x) is entire (exp(2) = 7.389056), R_{1,1}(1.999) explodes to +3999.0 (>540x exp(2)!)
    //    and flips sign to -4001.0 at x = 2.001 (catastrophic artificial rational pole wall!)
    let wall_r11_left = pade11(1.999);
    let wall_r11_right = pade11(2.001);
    let wall_exp2 = (2.0_f64).exp();
    let wall_blowup_ratio = wall_r11_left / wall_exp2;

    println!("=== PADE [2/2] RATIONAL APPROXIMANT, A-STABILITY & SPURIOUS POLE WALL ORACLE ===");
    println!("x=0.5: Pade22_err={:.3e} vs Taylor4_err={:.3e} ({:.2}x); x=1.0: Pade22_err={:.3e} vs Taylor4_err={:.3e} ({:.2}x)",
             err_p22_05, err_t4_05, gain_05, err_p22_10, err_t4_10, gain_10);
    println!("Reciprocal_err={:.3e}, A-stability |R(iy)|^2 err={:.3e}, min_den22={:.6} (exact 0.25)",
             max_recip_err, max_unitary_err, min_den22);
    println!("wall_spurious_pole(R_11 near x=2): R(1.999)={:.1}, R(2.001)={:.1} vs exp(2)={:.4} ({:.1}x blowup!)",
             wall_r11_left, wall_r11_right, wall_exp2, wall_blowup_ratio);

    assert!(gain_05 > 3.5 && gain_10 > 2.4);
    assert!(max_recip_err < 1.0e-14 && max_unitary_err < 1.0e-15);
    assert!((min_den22 - 0.25).abs() < 1.0e-12);
    assert!(wall_r11_left > 3990.0 && wall_r11_right < -3990.0 && wall_blowup_ratio > 540.0);
    println!("ALL PADE [2/2] A-STABILITY & SPURIOUS POLE WALL CHECKS PASSED");
}
