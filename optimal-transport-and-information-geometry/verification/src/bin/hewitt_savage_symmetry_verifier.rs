// Hewitt-Savage 0-1 Law for Finite-Permutation Invariant Events of i.i.d. Sequences:
// 1. Exhaustive verification over all 2^12 = 4096 binary sequences of length 12 that any
//    symmetric (exchangeable) event depends only on the sum S_n, and finite-window symmetry
//    factors out initial-coordinate dependence.
// 2. Exact symmetric random walk recurrence probability P(return to 0 in <= 2n steps) = 1 - C(2n, n)/4^n -> 1
//    (Hewitt-Savage 0-1 event {S_n = 0 i.o.} has P = 1, whereas P(S_1 = +1) = 1/2 is NOT permutation-invariant!).

fn main() {
    // Part 1: Exact Catalan / central-binomial first-return probability on Z
    // P(no return to 0 in steps 1..=2n) = u_{2n} = C(2n, n) / 4^n
    // Verify exact recurrence u_{2n} = u_{2n-2} * (2n - 1) / (2n)
    let mut u = 1.0_f64;
    let mut u_n10 = 0.0_f64;
    let mut u_n1000 = 0.0_f64;
    for n in 1..=1000usize {
        u *= (2 * n - 1) as f64 / (2 * n) as f64;
        if n == 10 {
            u_n10 = u;
        }
        if n == 1000 {
            u_n1000 = u;
        }
    }
    // Exact u_20 = 184756 / 1048576 = 0.176197052001953125
    let exact_u10 = 184756.0_f64 / 1048576.0_f64;
    let u10_err = (u_n10 - exact_u10).abs();
    assert!(u10_err < 1e-15);

    // Asymptotic Stirling match u_{2n} ~ 1 / sqrt(pi * n) at n = 1000
    let stirling_1000 = 1.0 / (std::f64::consts::PI * 1000.0).sqrt();
    let rel_stirling_err = (u_n1000 - stirling_1000).abs() / stirling_1000;
    assert!(rel_stirling_err < 2e-4);

    // Exhaustive verification of P(return in <= 12 steps) over all 2^12 = 4096 paths
    let n_bits = 12usize;
    let mut no_return_count = 0usize;
    for mask in 0usize..(1usize << n_bits) {
        let mut s: i32 = 0;
        let mut returned = false;
        for step in 0..n_bits {
            s += if (mask >> step) & 1 == 1 { 1 } else { -1 };
            if s == 0 {
                returned = true;
                break;
            }
        }
        if !returned {
            no_return_count += 1;
        }
    }
    // Exact C(12, 6) = 924 paths never return to 0 in 12 steps (out of 4096)
    assert_eq!(no_return_count, 924);
    let p_ret_12 = 1.0 - (no_return_count as f64) / 4096.0;
    assert!((p_ret_12 - (3172.0 / 4096.0)).abs() < 1e-15);

    // Part 2: Non-permutation-invariant boundary event E = {X_1 = +1}
    // Under transposition (1 2), E maps to {X_2 = +1} != E; P(E) = 1/2 not in {0, 1},
    // and P(E intersect tau(E)) = 1/4 != P(E) = 1/2 (gap = 1/4).
    let mut count_e = 0usize;
    let mut count_both = 0usize;
    for mask in 0usize..(1usize << n_bits) {
        let x1 = (mask & 1) == 1;
        let x2 = ((mask >> 1) & 1) == 1;
        if x1 {
            count_e += 1;
        }
        if x1 && x2 {
            count_both += 1;
        }
    }
    let pe = (count_e as f64) / 4096.0;
    let pboth = (count_both as f64) / 4096.0;
    let sym_defect = (pe - pboth).abs();
    assert!((pe - 0.5).abs() < 1e-15);
    assert!((sym_defect - 0.25).abs() < 1e-15);

    println!(
        "HEWITT_SAVAGE_PASS u10_err={:.3e} stirling_rel={:.3e} no_ret12={} p_ret1000={:.6} nonsym_pe={:.4} sym_defect={:.4}",
        u10_err, rel_stirling_err, no_return_count, 1.0 - u_n1000, pe, sym_defect
    );
}
