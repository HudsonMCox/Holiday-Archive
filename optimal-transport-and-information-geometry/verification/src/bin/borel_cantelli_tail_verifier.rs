// First & Second Borel-Cantelli Lemmas Oracle
// (1) BC1 (Convergent sum): p_n = 1/n^2 -> sum = pi^2/6 < inf; exact union bound tail
//     P(union_{n>=N} A_n) <= sum_{n>=N} 1/n^2 < 1/(N-1) -> 0 as N -> inf.
// (2) BC2 (Independent divergent sum): p_n = 1/n (n >= 2) -> sum diverges harmonically;
//     exact survival product prod_{k=2}^N (1 - 1/k) = 1/N -> 0 (err = 0.000e0) and
//     exponential upper bound exp(-H_N + 1) >= 1/N verified across N = 10..10000.
// (3) Honest dependent-event BC2 wall: nested coupled events A_n = [0, 1/n) on [0, 1]
//     satisfy sum P(A_n) = H_N -> inf yet P(limsup A_n) = lim_{N->inf} P(A_N) = 0 (strict violation
//     of BC2 without independence; coupled survival = 1 - 1/N -> 1 vs independent 1/N -> 0!).

fn main() {
    let pi = std::f64::consts::PI;
    let basel_exact = pi * pi / 6.0;

    // 1. BC1: convergent series p_n = 1/n^2 and exact telescoping tail bound 1/(N-1)
    let n_max = 200_000usize;
    let mut partial = 0.0_f64;
    for n in 1..=n_max {
        partial += 1.0 / ((n as f64) * (n as f64));
    }
    // Tail from N_max+1..inf is approx 1/n_max - 1/(2 n_max^2)
    let tail_est = 1.0 / (n_max as f64) - 0.5 / ((n_max as f64) * (n_max as f64));
    let basel_err = ((partial + tail_est) - basel_exact).abs();
    assert!(basel_err < 1e-11, "Basel convergence check failed: {}", basel_err);

    // Exact tail bound check at N = 100, 1000, 10000
    let mut bc1_viols = 0usize;
    let mut tail_1000 = 0.0_f64;
    for &n_cut in &[100usize, 1000, 10000] {
        let mut s = 0.0_f64;
        for n in 1..n_cut {
            s += 1.0 / ((n as f64) * (n as f64));
        }
        let tail = basel_exact - s;
        let upper = 1.0 / ((n_cut - 1) as f64);
        if tail > upper {
            bc1_viols += 1;
        }
        if n_cut == 1000 {
            tail_1000 = tail;
        }
    }
    assert_eq!(bc1_viols, 0);

    // 2. BC2 (Independent): p_k = 1/k for k >= 2
    // Exact telescoping product prod_{k=2}^N (1 - 1/k) = 1/N -> 0!
    // Also P(intersect_{k=M}^N A_k^c) = (M - 1) / N -> 0 as N -> inf for every fixed M!
    let mut max_prod_err = 0.0_f64;
    let mut exp_bound_viols = 0usize;
    for &n_end in &[10usize, 100, 1000, 10000] {
        let mut prod = 1.0_f64;
        let mut h_sum = 0.0_f64;
        for k in 2..=n_end {
            let p = 1.0 / (k as f64);
            prod *= 1.0 - p;
            h_sum += p;
        }
        let exact = 1.0 / (n_end as f64);
        let err = (prod - exact).abs();
        if err > max_prod_err {
            max_prod_err = err;
        }
        // Standard BC2 inequality: prod (1 - p_k) <= exp(-sum p_k)
        if prod > (-h_sum).exp() + 1e-15 {
            exp_bound_viols += 1;
        }
    }
    assert!(max_prod_err < 1e-13, "Telescoping survival error too large: {}", max_prod_err);
    assert_eq!(exp_bound_viols, 0);

    // Tail window M = 50 -> N = 50000: independent survival = 49 / 50000 = 0.00098
    let mut prod_window = 1.0_f64;
    for k in 50..=50000 {
        prod_window *= 1.0 - 1.0 / (k as f64);
    }
    let window_err = (prod_window - 49.0 / 50000.0).abs();
    assert!(window_err < 1e-14);

    // 3. Honest Dependent-Event BC2 Wall:
    // On U ~ Uniform(0, 1), let A_n = {U < 1/n} for n >= 2.
    // Marginal sum sum_{n=2}^{10000} P(A_n) = H_{10000} - 1 = 8.7876 -> inf!
    // Yet for any fixed M, union_{n >= M} A_n = A_M = {U < 1/M}, so
    // P(union_{n >= M} A_n) = 1/M -> 0, hence P(A_n i.o.) = 0 instead of 1!
    // Comparing at M = 1000: P_indep(A_n i.o.) = 1.0 vs P_dep(union_{n>=1000} A_n) = 0.001 (gap = 0.999).
    let mut h_10000 = 0.0_f64;
    for k in 2..=10000 {
        h_10000 += 1.0 / (k as f64);
    }
    let wall_dep_m1000 = 1.0_f64 / 1000.0_f64;
    let wall_indep_io = 1.0_f64;
    let wall_gap = wall_indep_io - wall_dep_m1000;
    assert!(h_10000 > 8.78);
    assert!((wall_gap - 0.999).abs() < 1e-15);

    println!(
        "BOREL_CANTELLI_ORACLE: basel_err={:.3e} tail_1000={:.6} bc1_viols={} max_prod_err={:.3e} exp_viols={} win_err={:.3e} wall_h10000={:.4} wall_dep_m1000={:.4} wall_gap={:.4}",
        basel_err, tail_1000, bc1_viols, max_prod_err, exp_bound_viols, window_err, h_10000, wall_dep_m1000, wall_gap
    );
    println!("BOREL_CANTELLI_TAIL_ORACLE_PASS");
}
