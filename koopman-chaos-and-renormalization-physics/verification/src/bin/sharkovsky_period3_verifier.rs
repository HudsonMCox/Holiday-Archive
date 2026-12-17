// Pure-Rust exact numerical oracle for Li-Yorke / Sharkovsky Period-3 Chaos Theorem,
// Ulam-von Neumann Conjugacy at r=4, and Sub-Critical r < 1+sqrt(8) Non-Existence Wall.
// Zero external crates, compiled with rustc -O.

use std::f64::consts::PI;

fn logistic(r: f64, x: f64) -> f64 { r * x * (1.0 - x) }
fn logistic3(r: f64, x: f64) -> f64 { logistic(r, logistic(r, logistic(r, x))) }

fn main() {
    // 1. Exact Sharkovsky period-3 threshold r_c = 1 + sqrt(8) = 3.82842712474619
    let r_c = 1.0 + 8.0_f64.sqrt();

    // 2. Super-critical period-3 window at r = 3.83 > 1 + sqrt(8):
    //    Find stable period-3 cycle by iterating logistic map to convergence
    let r_p3 = 3.83_f64;
    let mut x = 0.2_f64;
    for _ in 0..20_000 { x = logistic(r_p3, x); }
    let x1 = x;
    let x2 = logistic(r_p3, x1);
    let x3 = logistic(r_p3, x2);
    let x4 = logistic(r_p3, x3);
    let p3_return_err = (x4 - x1).abs();
    let p3_distinct_gap = (x1 - x2).abs().min((x2 - x3).abs()).min((x3 - x1).abs());
    // Exact stability multiplier of period-3 cycle: |(f^3)'(x1)| = prod_{i=1}^3 |r*(1 - 2*x_i)| < 1!
    let p3_mult = (r_p3 * (1.0 - 2.0 * x1) * r_p3 * (1.0 - 2.0 * x2) * r_p3 * (1.0 - 2.0 * x3)).abs();

    // 3. Exact Ulam-von Neumann full chaos at r = 4.0:
    //    Conjugacy x_n = sin^2(pi * theta_n) with theta_{n+1} = 2*theta_n mod 1!
    //    Exact period-3 orbit at theta = 1/7, 2/7, 4/7 (since 2^3 = 8 = 1 mod 7!):
    let y1 = (PI / 7.0).sin().powi(2);
    let y2 = (2.0 * PI / 7.0).sin().powi(2);
    let y3 = (4.0 * PI / 7.0).sin().powi(2);
    let r4_p3_err = (logistic(4.0, y1) - y2).abs()
        .max((logistic(4.0, y2) - y3).abs())
        .max((logistic(4.0, y3) - y1).abs());

    // Exact Lyapunov exponent at r=4 via conjugacy: lambda = ln(2) = 0.693147180560
    // Verify along irrational trajectory theta_0 = 1/sqrt(5) over 50,000 steps!
    let mut z = (PI / 5.0_f64.sqrt()).sin().powi(2);
    let mut lyap_sum = 0.0_f64;
    let n_lyap = 50_000usize;
    for _ in 0..n_lyap {
        lyap_sum += (4.0 * (1.0 - 2.0 * z)).abs().ln();
        z = logistic(4.0, z);
    }
    let lyap_num = lyap_sum / (n_lyap as f64);
    let lyap_err = (lyap_num - (2.0_f64).ln()).abs();

    // 4. HONEST FAILURE WALL: Sub-critical r = 3.2 < 1 + sqrt(8) has ZERO genuine period-3 orbits!
    //    Fixed points of f_{3.2} are x=0 and x* = 1 - 1/3.2 = 11/16 = 0.6875.
    //    For every x in (0, 1) away from {0, x*} (excluding 0.01 neighborhood of fixed points),
    //    |f^3(x) - x| is strictly bounded away from zero!
    let r_sub = 3.2_f64;
    let x_fix = 1.0 - 1.0 / r_sub; // 0.6875
    let mut min_p3_res = f64::INFINITY;
    for i in 1..10_000 {
        let u = (i as f64) / 10_000.0;
        if (u - x_fix).abs() > 0.02 && u > 0.02 && u < 0.98 {
            let res = (logistic3(r_sub, u) - u).abs();
            if res < min_p3_res { min_p3_res = res; }
        }
    }

    println!("=== SHARKOVSKY PERIOD-3 CHAOS & SUB-CRITICAL THRESHOLD WALL ORACLE ===");
    println!("threshold r_c = 1+sqrt(8) = {:.12}", r_c);
    println!("r=3.83 period-3: orbit=({:.6}, {:.6}, {:.6}), err={:.3e}, gap={:.6}, |mult|={:.6} < 1",
             x1, x2, x3, p3_return_err, p3_distinct_gap, p3_mult);
    println!("r=4.0 exact sin^2(k*pi/7) period-3 err = {:.3e}", r4_p3_err);
    println!("r=4.0 Lyapunov = {:.9} vs ln(2)={:.9}, err={:.3e}", lyap_num, (2.0_f64).ln(), lyap_err);
    println!("wall_subcritical(r=3.2 < r_c): min|f^3(x)-x| away from fixed pts = {:.6} > 0 (ZERO period-3!)",
             min_p3_res);

    assert!(p3_return_err < 1.0e-14);
    assert!(p3_distinct_gap > 0.3);
    assert!(p3_mult < 0.85, "r=3.83 period-3 cycle must be strictly stable");
    assert!(r4_p3_err < 1.0e-14);
    assert!(lyap_err < 2.0e-3);
    assert!(min_p3_res > 0.02, "Sub-critical r=3.2 must have ZERO period-3 orbits");
    println!("ALL SHARKOVSKY PERIOD-3 & SUB-CRITICAL WALL CHECKS PASSED");
}
