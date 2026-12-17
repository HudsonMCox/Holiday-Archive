// Pure-Rust exact numerical oracle for Irrational Golden Circle Rotation, Weyl Equidistribution,
// Kac's Recurrence Lemma (Mean Return Time = 1/mu(A)), and Rational Non-Ergodic Failure Wall.
// Zero external crates, compiled with rustc -O.

use std::f64::consts::PI;

fn main() {
    // 1. Golden irrational rotation alpha = (sqrt(5) - 1) / 2 = 0.618033988749895
    let alpha = 0.5 * (5.0_f64.sqrt() - 1.0);

    // Weyl equidistribution of cos(2*pi*x) and cos(4*pi*x) over N = 100,000 steps:
    // Optimal O(1/N) bounded-type discrepancy (tiny err < 5e-5 vs O(1/sqrt(N)) ~ 3e-3 for random)!
    let n_weyl = 100_000usize;
    let mut x = 0.1234567_f64;
    let mut sum_c1 = 0.0_f64;
    let mut sum_c2 = 0.0_f64;
    for _ in 0..n_weyl {
        sum_c1 += (2.0 * PI * x).cos();
        sum_c2 += (4.0 * PI * x).cos();
        x = (x + alpha).fract();
    }
    let weyl_c1_err = (sum_c1 / (n_weyl as f64)).abs();
    let weyl_c2_err = (sum_c2 / (n_weyl as f64)).abs();

    // 2. Kac's Recurrence Lemma on interval A = [0, 0.2) (mu(A) = 1/5 => exact E[tau_A] = 5.0!):
    //    Measure 50,000 consecutive returns to [0, 0.2)
    let mut y = 0.05_f64; // starts inside A = [0, 0.2)
    let target_returns = 50_000usize;
    let mut total_steps = 0usize;
    let mut returns = 0usize;
    let mut max_return_gap = 0usize;
    let mut cur_gap = 0usize;
    while returns < target_returns {
        y = (y + alpha).fract();
        total_steps += 1;
        cur_gap += 1;
        if y < 0.2 {
            if cur_gap > max_return_gap { max_return_gap = cur_gap; }
            cur_gap = 0;
            returns += 1;
        }
    }
    let kac_mean_return = (total_steps as f64) / (returns as f64);
    let kac_err = (kac_mean_return - 5.0).abs();

    // 3. HONEST FAILURE WALL: Rational rotation alpha_rat = 2/5 = 0.4 destroys ergodicity & equidistribution!
    //    Every orbit is trapped on a 5-point cycle:
    //    - Starting at x0 = 0.05: visits [0, 0.1) with frequency 1/5 = 0.20 (vs mu = 0.10, +100% bias!)
    //    - Starting at x0 = 0.15: visits [0, 0.1) with frequency 0.00 (vs mu = 0.10, -100% bias — NEVER enters!)
    let mut z1 = 0.05_f64;
    let mut z2 = 0.15_f64;
    let mut hits1 = 0usize;
    let mut hits2 = 0usize;
    let n_rat = 10_000usize;
    for _ in 0..n_rat {
        if z1 < 0.1 { hits1 += 1; }
        if z2 < 0.1 { hits2 += 1; }
        z1 = (z1 + 0.4).fract();
        z2 = (z2 + 0.4).fract();
    }
    let freq1 = (hits1 as f64) / (n_rat as f64);
    let freq2 = (hits2 as f64) / (n_rat as f64);
    let wall_ergodic_split = (freq1 - freq2).abs(); // exact 0.20 (vs 0.0 for ergodic!)

    println!("=== GOLDEN ROTATION WEYL EQUIDISTRIBUTION, KAC LEMMA & RATIONAL WALL ORACLE ===");
    println!("Weyl(N=100k, golden alpha): |mean cos(2pix)|={:.3e}, |mean cos(4pix)|={:.3e}", weyl_c1_err, weyl_c2_err);
    println!("Kac_Lemma(A=[0,0.2), 50k returns): mean_tau={:.9} vs exact 5.0 (err={:.3e}), max_gap={}",
             kac_mean_return, kac_err, max_return_gap);
    println!("wall_rational(alpha=2/5, A=[0,0.1)): freq(x0=0.05)={:.4}, freq(x0=0.15)={:.4}, split={:.4} (NON-ERGODIC!)",
             freq1, freq2, wall_ergodic_split);

    assert!(weyl_c1_err < 5.0e-5);
    assert!(weyl_c2_err < 5.0e-5);
    assert!(kac_err < 1.0e-4, "Kac mean return time must match 1/mu(A) = 5.0");
    assert!((freq1 - 0.2).abs() < 1.0e-12);
    assert!(freq2.abs() < 1.0e-12);
    assert!((wall_ergodic_split - 0.2).abs() < 1.0e-12);
    println!("ALL WEYL EQUIDISTRIBUTION, KAC LEMMA & RATIONAL WALL CHECKS PASSED");
}
