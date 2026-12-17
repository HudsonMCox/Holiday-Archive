// Rellich-Kondrachov Compact Embedding H^1_0([0, pi]) -> L^2([0, pi]) vs Non-Compact R:
// 1. Exact Dirichlet Fourier tail bound: sum_{k > N} |c_k|^2 <= (1/(N+1)^2) * sum_{k >= 1} k^2 |c_k|^2
//    proving uniform finite-rank approximation (total boundedness / compactness) in L^2([0, pi]).
// 2. Non-compact domain boundary on R: translating bump sequence u_n(x) = phi(x - 2n) has
//    constant H^1 norm yet pairwise L^2 separation ||u_m - u_n||_2 = sqrt(2) ||phi||_2 > 0
//    for all m != n, admitting no L^2-convergent subsequence.

use std::f64::consts::PI;

fn main() {
    // Part 1: Test function u(x) = x(pi - x) on [0, pi]
    // Exact sine coefficients on orthonormal basis sqrt(2/pi) sin(kx):
    // c_k = 4 * sqrt(2/pi) / k^3 for odd k, 0 for even k.
    // Exact ||u||_{L^2}^2 = pi^5 / 30, ||u'||_{L^2}^2 = pi^3 / 3.
    let mut l2_sq_sum = 0.0_f64;
    let mut h1_sq_sum = 0.0_f64;
    let mut tail_n10 = 0.0_f64;
    let mut tail_n50 = 0.0_f64;
    for k in 1..=2000usize {
        if k % 2 == 1 {
            let kf = k as f64;
            let ck = 4.0 * (2.0 / PI).sqrt() / (kf * kf * kf);
            let ck2 = ck * ck;
            l2_sq_sum += ck2;
            h1_sq_sum += kf * kf * ck2;
            if k > 10 {
                tail_n10 += ck2;
            }
            if k > 50 {
                tail_n50 += ck2;
            }
        }
    }
    let exact_l2_sq = PI.powi(5) / 30.0;
    let exact_h1_sq = PI.powi(3) / 3.0;
    let l2_err = (l2_sq_sum - exact_l2_sq).abs();
    let h1_err = (h1_sq_sum - exact_h1_sq).abs();
    assert!(l2_err < 1e-12);
    assert!(h1_err < 1e-9);

    // Verify exact Rellich-Kondrachov tail bound sum_{k>N} c_k^2 <= ||u'||_2^2 / (N+1)^2
    let rk_bound_10 = exact_h1_sq / (11.0 * 11.0);
    let rk_bound_50 = exact_h1_sq / (51.0 * 51.0);
    assert!(tail_n10 <= rk_bound_10);
    assert!(tail_n50 <= rk_bound_50);
    assert!(tail_n50 < 1e-7);

    // Part 2: Non-compact domain R counterexample: disjointly supported smooth bumps
    // phi(x) = sin^2(pi x) on [0, 1], 0 elsewhere.
    // Exact integrals: ||phi||_{L^2}^2 = 3/8, ||phi'||_{L^2}^2 = pi^2 / 2.
    // For u_n(x) = phi(x - 2n), supports [2n, 2n+1] are pairwise disjoint, so
    // ||u_m - u_n||_{L^2}^2 = 2 * ||phi||_{L^2}^2 = 3/4 for all m != n!
    let steps = 4000usize;
    let h = 1.0 / (steps as f64);
    let mut phi_l2_sq = 0.0_f64;
    let mut phi_h1_sq = 0.0_f64;
    for i in 0..=steps {
        let w = if i == 0 || i == steps { 1.0 } else if i % 2 == 1 { 4.0 } else { 2.0 };
        let x = (i as f64) * h;
        let val = (PI * x).sin().powi(2);
        let dval = PI * (2.0 * PI * x).sin();
        phi_l2_sq += w * val * val;
        phi_h1_sq += w * dval * dval;
    }
    phi_l2_sq *= h / 3.0;
    phi_h1_sq *= h / 3.0;
    let phi_l2_err = (phi_l2_sq - 0.375).abs();
    let phi_h1_err = (phi_h1_sq - 0.5 * PI * PI).abs();
    let sep_l2 = (2.0 * phi_l2_sq).sqrt(); // sqrt(3/4) = sqrt(3)/2 ~ 0.866025
    assert!(phi_l2_err < 1e-14);
    assert!(phi_h1_err < 1e-13);
    assert!((sep_l2 - 0.5 * 3.0_f64.sqrt()).abs() < 1e-14);

    println!(
        "RELLICH_KONDRACHOV_PASS l2_err={:.3e} h1_err={:.3e} tail50={:.3e} bound50={:.3e} bump_l2_err={:.3e} escape_sep={:.6}",
        l2_err, h1_err, tail_n50, rk_bound_50, phi_l2_err, sep_l2
    );
}
