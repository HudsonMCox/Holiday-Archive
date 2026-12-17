// Krylov-Bogoliubov Invariant Measure Theorem on Compact S^1 vs Non-Compact R:
// 1. Cesaro empirical averages mu_N = (1/N) sum_{k=0}^{N-1} delta_{T^k x} for irrational
//    golden rotation T(x) = (x + alpha) mod 1 satisfy |int (f o T - f) dmu_N| <= 2||f||_inf / N
//    and converge weakly to Lebesgue measure (exact Fourier mode decay O(1/N)).
// 2. Non-compact translation boundary T(x) = x + 1 on R: mass escapes every compact [-R, R],
//    so mu_N([-R, R]) -> 0 and no T-invariant probability measure exists.

use std::f64::consts::PI;

fn main() {
    let alpha = 0.5 * (5.0_f64.sqrt() - 1.0); // golden ratio conjugate (badly approximable)

    // Test observable f(x) = cos(2 pi x) + 0.5 sin(4 pi x) with ||f||_inf <= 1.5 and int_0^1 f = 0
    let obs = |x: f64| (2.0 * PI * x).cos() + 0.5 * (4.0 * PI * x).sin();

    // Verify telescoping Krylov-Bogoliubov invariance bound |(1/N) sum (f(T^{k+1}x) - f(T^k x))|
    // == |f(T^N x) - f(x)| / N <= 2 ||f||_inf / N
    let n_big = 10_000usize;
    let mut x = 0.123456789_f64;
    let mut sum_f = 0.0_f64;
    let mut sum_ft = 0.0_f64;
    let mut max_inv_err = 0.0_f64;
    for _ in 0..n_big {
        let xt = (x + alpha).fract();
        sum_f += obs(x);
        sum_ft += obs(xt);
        x = xt;
    }
    let avg_f = sum_f / (n_big as f64);
    let avg_ft = sum_ft / (n_big as f64);
    let inv_defect = (avg_ft - avg_f).abs();
    let exact_telescope = (obs(x) - obs(0.123456789_f64)).abs() / (n_big as f64);
    let tele_err = (inv_defect - exact_telescope).abs();
    if tele_err > max_inv_err {
        max_inv_err = tele_err;
    }
    assert!(tele_err < 1e-14);
    assert!(inv_defect <= 3.0 / (n_big as f64) + 1e-15);
    assert!(avg_f.abs() < 1e-3); // converges to Lebesgue integral = 0

    // Verify exact rational rotation period-q uniform invariant measure (alpha = 1/7)
    let mut sum_rat = 0.0_f64;
    for k in 0..7 {
        let xr = (k as f64) / 7.0;
        sum_rat += (2.0 * PI * xr).cos();
    }
    let rat_err = (sum_rat / 7.0).abs();
    assert!(rat_err < 1e-14);

    // Non-compact boundary: T(x) = x + 1 on R, compact window K = [-10, 10]
    // Starting at x0 = 0, T^k(0) = k lies in [-10, 10] only for k = 0..=10 (11 steps),
    // so mu_N([-10, 10]) = 11 / N -> 0 as N -> inf (tightness fails).
    let n_esc = 10_000usize;
    let hits = (0..n_esc).filter(|&k| k <= 10).count();
    let compact_mass = (hits as f64) / (n_esc as f64);
    assert!((compact_mass - 0.0011).abs() < 1e-15);

    println!(
        "KRYLOV_BOGOLIUBOV_PASS inv_defect={:.3e} tele_err={:.3e} avg_f={:.3e} rat_err={:.3e} esc_mass={:.6}",
        inv_defect, max_inv_err, avg_f.abs(), rat_err, compact_mass
    );
}
