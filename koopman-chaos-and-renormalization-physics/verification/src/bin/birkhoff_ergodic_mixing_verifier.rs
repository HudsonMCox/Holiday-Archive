// Pure-Rust exact numerical oracle for Wave-15 Batch 1 (Suite 163):
// Birkhoff Ergodic Theorem, Weyl Golden-Ratio Equidistribution & Rational Non-Ergodic Wall
// Zero external crates; compiles with `rustc -O`.

use std::f64::consts::PI;

fn main() {
    let phi_inv = (5.0_f64.sqrt() - 1.0) / 2.0; // golden ratio conjugate ~ 0.61803398875
    let n = 50_000usize;

    // 1. Irrational golden-ratio rotation T(x) = (x + phi_inv) mod 1
    // Observable f(x) = cos^2(2 pi x) + x^2 => space average = 1/2 + 1/3 = 5/6
    let exact_space_avg = 5.0 / 6.0;
    let mut x = 0.137_f64;
    let mut sum_f = 0.0_f64;
    let mut weyl_cos1 = 0.0_f64;
    let mut weyl_sin1 = 0.0_f64;
    let mut weyl_cos3 = 0.0_f64;
    let mut weyl_sin3 = 0.0_f64;
    let mut bins = [0usize; 10];

    for _ in 0..n {
        let c = (2.0 * PI * x).cos();
        sum_f += c * c + x * x;
        weyl_cos1 += c;
        weyl_sin1 += (2.0 * PI * x).sin();
        weyl_cos3 += (6.0 * PI * x).cos();
        weyl_sin3 += (6.0 * PI * x).sin();
        let b = ((x * 10.0).floor() as usize).min(9);
        bins[b] += 1;
        x = (x + phi_inv).fract();
    }
    let time_avg = sum_f / (n as f64);
    let birkhoff_err = (time_avg - exact_space_avg).abs();
    let weyl_k1 = (weyl_cos1.hypot(weyl_sin1)) / (n as f64);
    let weyl_k3 = (weyl_cos3.hypot(weyl_sin3)) / (n as f64);
    let max_bin_err = bins
        .iter()
        .map(|&cnt| ((cnt as f64) / (n as f64) - 0.1).abs())
        .fold(0.0_f64, f64::max);

    // 2. Honest Non-Ergodic Failure Wall: Rational rotation alpha = 1/5 (periodic 5-orbit)
    // Observable g(x) = cos(10 pi x): space average = 0, YET along x_0 = 0 orbit {0, 0.2, 0.4, 0.6, 0.8},
    // cos(10 pi x_k) = cos(2 pi k) = +1.0 IDENTICALLY => |time_avg - space_avg| = 1.000000!
    let mut xr = 0.0_f64;
    let mut sum_g = 0.0_f64;
    for _ in 0..n {
        sum_g += (10.0 * PI * xr).cos();
        xr = (xr + 0.2).fract();
    }
    let rat_time_avg = sum_g / (n as f64);
    let rat_ergodic_gap = (rat_time_avg - 0.0).abs();

    assert!(birkhoff_err < 1e-4, "birkhoff_err={}", birkhoff_err);
    assert!(weyl_k1 < 1e-4 && weyl_k3 < 1e-4, "weyl={}/{}", weyl_k1, weyl_k3);
    assert!(max_bin_err < 1e-4, "max_bin_err={}", max_bin_err);
    assert!((rat_ergodic_gap - 1.0).abs() < 1e-12, "rat_ergodic_gap={}", rat_ergodic_gap);

    println!(
        "BIRKHOFF_ERGODIC_MIXING_ORACLE PASS | exact_avg={:.8} time_avg={:.8} birkhoff_err={:.3e} weyl_k1={:.3e} weyl_k3={:.3e} max_bin_err={:.3e} | WALL_RATIONAL_NONERGODIC rat_time_avg={:.6} rat_ergodic_gap={:.6}",
        exact_space_avg, time_avg, birkhoff_err, weyl_k1, weyl_k3, max_bin_err, rat_time_avg, rat_ergodic_gap
    );
}
