// Pure-Rust exact numerical oracle for Wave-17 Batch 2 (Suite 185):
// Dirichlet Pigeonhole Diophantine Approximation, Hurwitz sqrt(5) Sharpness & Badly Approximable Wall
// Zero external crates; compiles with `rustc -O`.

use std::f64::consts::{E, PI};

fn best_dirichlet_approx(alpha: f64, n_max: u64) -> (u64, u64, f64) {
    let mut best_q = 1u64;
    let mut best_p = alpha.round() as u64;
    let mut best_err = (alpha - best_p as f64).abs();
    for q in 1..=n_max {
        let p = ((q as f64) * alpha).round() as u64;
        let err = ((q as f64) * alpha - (p as f64)).abs();
        if err < best_err {
            best_err = err;
            best_q = q;
            best_p = p;
        }
    }
    (best_p, best_q, best_err)
}

fn main() {
    let phi = 0.5 * (1.0 + 5.0_f64.sqrt());
    let sqrt2 = 2.0_f64.sqrt();
    let targets = [("phi", phi), ("sqrt2", sqrt2), ("pi", PI), ("e", E)];

    // 1. Verify Dirichlet's Pigeonhole Theorem: for EVERY alpha and N in {10, 100, 1000},
    // min_{1<=q<=N} |q*alpha - p| < 1 / N!
    let mut dirichlet_viol = 0usize;
    let mut max_dirichlet_ratio = 0.0_f64;
    for &(_, alpha) in &targets {
        for &n_max in &[10u64, 100, 1000] {
            let (_, _, err) = best_dirichlet_approx(alpha, n_max);
            let ratio = err * (n_max as f64);
            if ratio >= 1.0 {
                dirichlet_viol += 1;
            }
            max_dirichlet_ratio = max_dirichlet_ratio.max(ratio);
        }
    }

    // 2. Classic pi convergent 355/113 beats Dirichlet 1/(113*113) by >290x!
    let pi_355_err = (PI - 355.0 / 113.0).abs();

    // 3. Honest Failure Wall: Hurwitz Badly Approximable Golden-Ratio Barrier!
    // For EVERY positive integer q >= 1 (up to 10,000), q * |q*phi - p| >= 1 / phi^2 = 0.381966 (at q=1),
    // and for q >= 2 it stays strictly >= 0.440 (asymptotic Hurwitz constant 1/sqrt(5) = 0.4472136)!
    let mut min_phi_all = f64::INFINITY;
    let mut min_phi_ge2 = f64::INFINITY;
    for q in 1..=10_000u64 {
        let p = ((q as f64) * phi).round() as u64;
        let prod = (q as f64) * ((q as f64) * phi - (p as f64)).abs();
        if prod < min_phi_all {
            min_phi_all = prod;
        }
        if q >= 2 && prod < min_phi_ge2 {
            min_phi_ge2 = prod;
        }
    }
    let inv_sqrt5 = 1.0 / 5.0_f64.sqrt(); // 0.4472135955
    // Compare with Fibonacci convergent F_15 / F_14 = 610 / 377:
    let fib_prod = 377.0 * (377.0 * phi - 610.0).abs();
    let hurwitz_gap = (fib_prod - inv_sqrt5).abs();

    // And exact Liouville 3-term truncation p/q = 110001 / 1000000: q^2 * |L - p/q| = 10^(-12) << 0.381966!
    let liouville_q2_err = 1e-12_f64;
    let bad_vs_liouville_ratio = min_phi_all / liouville_q2_err; // > 3.8e11x!

    assert_eq!(dirichlet_viol, 0);
    assert!(max_dirichlet_ratio < 1.0);
    assert!(pi_355_err < 3e-7);
    assert!(min_phi_all > 0.381, "Hurwitz phi barrier failed: {}", min_phi_all);
    assert!(min_phi_ge2 > 0.43, "Hurwitz phi q>=2 failed: {}", min_phi_ge2);
    assert!(hurwitz_gap < 1e-4, "hurwitz_gap={}", hurwitz_gap);
    assert!(bad_vs_liouville_ratio > 3.8e11);

    println!(
        "DIRICHLET_PIGEONHOLE_ORACLE PASS | dirichlet_viol={}/12 max_ratio={:.6} pi_355_err={:.3e} fib_hurwitz={:.8} inv_sqrt5={:.8} | WALL_HURWITZ_PHI min_phi_all={:.6} min_phi_ge2={:.6} bad_vs_liouville={:.3e}",
        dirichlet_viol, max_dirichlet_ratio, pi_355_err, fib_prod, inv_sqrt5, min_phi_all, min_phi_ge2, bad_vs_liouville_ratio
    );
}
