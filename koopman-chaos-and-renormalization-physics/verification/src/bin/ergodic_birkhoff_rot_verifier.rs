use std::f64::consts::PI;

fn main() {
    // 1. Birkhoff Pointwise Ergodic Theorem on irrational rotation T_alpha(x) = (x + alpha) mod 1
    // alpha = (sqrt(5) - 1) / 2 (golden ratio conjugate, optimal Diophantine number!)
    // Observable f(x) = cos(2*pi*x) + sin^2(2*pi*x) + 1_{[0, 1/3)}(x)
    // Exact space average int_0^1 f(x) dx = 0 + 1/2 + 1/3 = 5/6 = 0.8333333333
    let alpha = (5.0_f64.sqrt() - 1.0) / 2.0;
    let n = 10000usize;
    let mut sum_f = 0.0_f64;
    let mut sum_smooth = 0.0_f64;
    let x0 = 0.123456_f64;
    for k in 0..n {
        let x = (x0 + (k as f64) * alpha).fract();
        let c = (2.0 * PI * x).cos();
        let s = (2.0 * PI * x).sin();
        let ind = if x < 1.0 / 3.0 { 1.0 } else { 0.0 };
        sum_f += c + s * s + ind;
        sum_smooth += c;
    }
    let time_avg_f = sum_f / (n as f64);
    let space_avg_f = 5.0 / 6.0;
    let erg_err = (time_avg_f - space_avg_f).abs();
    let smooth_err = (sum_smooth / (n as f64)).abs();

    // 2. Honest Failure Wall (Rational Non-Ergodic Rotation alpha = 1/3):
    // Observable g(x) = cos(6*pi*x) has exact space average 0.0 over [0, 1),
    // yet is invariant under x -> x + 1/3: time average stays stuck at cos(6*pi*0.05) = cos(0.3*pi) = 0.587785 forever!
    let x0_rat = 0.05_f64;
    let mut sum_rat = 0.0_f64;
    for k in 0..n {
        let x = (x0_rat + (k as f64) / 3.0).fract();
        sum_rat += (6.0 * PI * x).cos();
    }
    let wall_rat_avg = sum_rat / (n as f64);
    let wall_exact = (0.3 * PI).cos();
    let wall_rat_err = (wall_rat_avg - wall_exact).abs();

    println!(
        "BIRKHOFF_ERGODIC_ORACLE: time_avg={:.8} space_avg={:.8} erg_err={:.3e} smooth_err={:.3e} wall_rat_avg={:.6} wall_err={:.3e}",
        time_avg_f, space_avg_f, erg_err, smooth_err, wall_rat_avg, wall_rat_err
    );

    assert!(erg_err < 2e-4);
    assert!(smooth_err < 2e-4);
    assert!(wall_rat_avg > 0.58);
    assert!(wall_rat_err < 1e-12);
    println!("ERGODIC_BIRKHOFF_ROT_ORACLE_PASS");
}
