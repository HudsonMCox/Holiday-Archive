// Pure-Rust exact numerical oracle for Wave-15 Batch 1 (Suite 164):
// Logistic Map Ulam-von Neumann Invariant Density, Exact Lyapunov ln(2) & Period-3 Window Collapse Wall
// Zero external crates; compiles with `rustc -O`.

use std::f64::consts::{LN_2, PI};

fn main() {
    // 1. Full chaotic logistic map r = 4: x_{n+1} = 4 x_n (1 - x_n)
    // Exact Ulam-von Neumann conjugacy x = sin^2(pi * theta / 2) => invariant density rho(x) = 1 / (pi * sqrt(x*(1-x)))
    // Exact moments: E[x] = 1/2, E[x^2] = 3/8, Var(x) = 1/8; exact Lyapunov exponent lambda = ln(2) = 0.69314718
    let n = 200_000usize;
    let mut x = 0.2718281828_f64;
    // Burn-in
    for _ in 0..1000 {
        x = 4.0 * x * (1.0 - x);
    }
    let mut sum_x = 0.0_f64;
    let mut sum_x2 = 0.0_f64;
    let mut sum_lyap = 0.0_f64;
    let mut half_count = 0usize; // P(x in [0.25, 0.75]) = (1/pi)*(asin(0.5) - asin(-0.5)) = 1/3 exact!
    for _ in 0..n {
        sum_x += x;
        sum_x2 += x * x;
        let deriv = (4.0 * (1.0 - 2.0 * x)).abs();
        sum_lyap += deriv.ln();
        if (0.25..=0.75).contains(&x) {
            half_count += 1;
        }
        x = 4.0 * x * (1.0 - x);
    }
    let mean_x = sum_x / (n as f64);
    let mean_x2 = sum_x2 / (n as f64);
    let lyap = sum_lyap / (n as f64);
    let mid_prob = (half_count as f64) / (n as f64);

    let mean_err = (mean_x - 0.5).abs();
    let m2_err = (mean_x2 - 0.375).abs();
    let lyap_err = (lyap - LN_2).abs();
    let mid_prob_err = (mid_prob - 1.0 / 3.0).abs();

    // Exact conjugacy check: f(sin^2(pi*t/2)) == sin^2(pi*T(t)/2) where T(t) = 1 - |2t - 1| is tent map!
    let mut max_conj_err = 0.0_f64;
    for k in 1..100 {
        let t = (k as f64) / 100.0;
        let xt = (0.5 * PI * t).sin().powi(2);
        let fx = 4.0 * xt * (1.0 - xt);
        let tt = 1.0 - (2.0 * t - 1.0).abs();
        let xtt = (0.5 * PI * tt).sin().powi(2);
        max_conj_err = max_conj_err.max((fx - xtt).abs());
    }

    // 2. Honest Failure Wall: Period-3 Stable Window at r = 3.835
    // Chaos collapses completely: Lyapunov exponent becomes strictly NEGATIVE and trajectory locks to 3 spikes!
    let r_p3 = 3.835_f64;
    let mut xp = 0.3_f64;
    for _ in 0..5000 {
        xp = r_p3 * xp * (1.0 - xp);
    }
    let mut lyap_p3 = 0.0_f64;
    let p3_0 = xp;
    let p3_1 = r_p3 * p3_0 * (1.0 - p3_0);
    let p3_2 = r_p3 * p3_1 * (1.0 - p3_1);
    let p3_3 = r_p3 * p3_2 * (1.0 - p3_2);
    let p3_return_err = (p3_3 - p3_0).abs();
    for _ in 0..3000 {
        lyap_p3 += (r_p3 * (1.0 - 2.0 * xp)).abs().ln();
        xp = r_p3 * xp * (1.0 - xp);
    }
    lyap_p3 /= 3000.0;

    assert!(max_conj_err < 1e-15, "max_conj_err={}", max_conj_err);
    assert!(mean_err < 3e-3, "mean_err={}", mean_err);
    assert!(m2_err < 3e-3, "m2_err={}", m2_err);
    assert!(lyap_err < 5e-3, "lyap_err={}", lyap_err);
    assert!(mid_prob_err < 5e-3, "mid_prob_err={}", mid_prob_err);
    assert!(lyap_p3 < -0.3, "period-3 wall not contracting: {}", lyap_p3);
    assert!(p3_return_err < 1e-14, "period-3 return err={}", p3_return_err);

    println!(
        "FROBENIUS_PERRON_TRANSFER_ORACLE PASS | max_conj_err={:.3e} mean_x={:.6} m2={:.6} lyap={:.6} lyap_err={:.3e} mid_prob={:.6} | WALL_PERIOD3_COLLAPSE lyap_p3={:.6} p3_return_err={:.3e}",
        max_conj_err, mean_x, mean_x2, lyap, lyap_err, mid_prob, lyap_p3, p3_return_err
    );
}
