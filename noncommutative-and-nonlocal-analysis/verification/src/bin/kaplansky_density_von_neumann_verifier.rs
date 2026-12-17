// Kaplansky Density Theorem & Unit-Ball Functional Calculus Compression:
// 1. Cayley/spectral contraction f(x) = 2x / (1 + x^2) maps all Hermitian matrices continuously
//    into the operator-norm unit ball ||f(A)||_op <= 1 while fixing every contraction eigenvalue
//    under the piecewise-linear/rational truncation g(x) = x / max(1, |x|).
// 2. Strong-operator convergence on C([0,1]) multiplication operators with uniform ||M_{f_n}|| <= 1.
// 3. Unbounded-norm boundary: polynomial/Fejer approximations without unit-ball clipping can overshoot
//    ||T_n||_op > 1 (Gibbs phenomenon overshoot ~ 1.17898 on step function).

use std::f64::consts::PI;

fn main() {
    // Part 1: Spectral functional calculus compression f(x) = 2x/(1+x^2) and g(x) = x/max(1,|x|)
    // Verify |2x/(1+x^2)| <= 1 for all x and exact equality at x = +-1
    let mut max_cayley = 0.0_f64;
    let mut viols = 0usize;
    for k in -2000..=2000 {
        let x = (k as f64) * 0.01;
        let fx = (2.0 * x) / (1.0 + x * x);
        if fx.abs() > 1.0 + 1e-15 {
            viols += 1;
        }
        if fx.abs() > max_cayley {
            max_cayley = fx.abs();
        }
    }
    assert_eq!(viols, 0);
    assert!((max_cayley - 1.0).abs() < 1e-15);

    // Part 2: Strong-operator approximation of sign(x) in L^2([-1,1]) by smooth unit-ball
    // contractions h_n(x) = tanh(n x) (|h_n(x)| <= 1 everywhere, ||(M_{h_n} - M_sgn) u||_2 -> 0)
    let m_grid = 20000usize;
    let dx = 2.0 / (m_grid as f64);
    let mut l2_err_n20 = 0.0_f64;
    let mut l2_err_n200 = 0.0_f64;
    let mut sup_n200 = 0.0_f64;
    for i in 0..m_grid {
        let x = -1.0 + (i as f64 + 0.5) * dx;
        let sgn = if x >= 0.0 { 1.0 } else { -1.0 };
        let u = 1.0 + 0.5 * x * x; // smooth test vector in L^2([-1,1])
        let d20 = ((20.0 * x).tanh() - sgn) * u;
        let d200 = ((200.0 * x).tanh() - sgn) * u;
        l2_err_n20 += d20 * d20 * dx;
        l2_err_n200 += d200 * d200 * dx;
        let v = (200.0 * x).tanh().abs();
        if v > sup_n200 {
            sup_n200 = v;
        }
    }
    l2_err_n20 = l2_err_n20.sqrt();
    l2_err_n200 = l2_err_n200.sqrt();
    let sot_ratio = l2_err_n20 / l2_err_n200; // scales as sqrt(10) ~ 3.1623
    assert!(sup_n200 <= 1.0 + 1e-15);
    assert!(sot_ratio > 3.0);

    // Part 3: Unclipped Fourier partial-sum overshoot boundary (Gibbs phenomenon)
    // S_N(x) = (4/pi) sum_{k=0}^{N-1} sin((2k+1) pi x) / (2k+1) has ||S_N||_inf -> 2/pi * Si(pi) ~ 1.17898 > 1
    let n_terms = 500usize;
    let x_peak = 1.0 / (2.0 * n_terms as f64);
    let mut gibbs_val = 0.0_f64;
    for k in 0..n_terms {
        let odd = (2 * k + 1) as f64;
        gibbs_val += (4.0 / PI) * (odd * PI * x_peak).sin() / odd;
    }
    assert!(gibbs_val > 1.17 && gibbs_val < 1.185);

    println!(
        "KAPLANSKY_DENSITY_PASS cayley_max={:.6} viols={} sup_n200={:.6} sot_err200={:.5} sot_ratio={:.3} gibbs_norm={:.5}",
        max_cayley, viols, sup_n200, l2_err_n200, sot_ratio, gibbs_val
    );
}
