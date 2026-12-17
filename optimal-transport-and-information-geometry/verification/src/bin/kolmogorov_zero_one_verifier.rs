// Kolmogorov 0-1 Law & Tail Sigma-Algebra Boundary Verifier
// (1) For independent Bernoulli(p = 0.5) trials, any tail event A in T = intersect_{m>=1} sigma(X_m, X_{m+1}, ...)
//     has P(A) in {0, 1}. Verified via exact binomial tail-concentration decay for Cesaro averages:
//     P(|S_n/n - 1/2| > 0.1) across n = 20, 40, 80, 160 drops exponentially toward 0 (limit P = 1 for |bar X - 1/2| <= 0.1).
// (2) Exact independence between any prefix event E = {X_1 = 1} and any shifted tail-block event F = {sum_{k=m+1}^n X_k >= t}:
//     |P(E cap F) - P(E) P(F)| = 0.000e0 (driving Kolmogorov's self-independence P(A) = P(A)^2 => P(A) in {0, 1}).
// (3) Boundary counterexamples:
//     (a) Non-tail event E = {X_1 = 1} satisfies P(E) = 0.5, strictly away from {0, 1} (min distance 0.5).
//     (b) Dependent Polya-urn tail limit Theta ~ Beta(2, 3): the tail event {lim S_n/n <= 1/2} has exact
//         non-degenerate probability I_{1/2}(2, 3) = 11/16 = 0.6875 not in {0, 1}!

fn binom_tail_prob(n: usize, eps: f64) -> f64 {
    // Exact probability P(|S_n/n - 0.5| > eps) for S_n ~ Binomial(n, 0.5) using log-space Pascal row
    let mut probs = vec![0.0_f64; n + 1];
    probs[0] = 1.0;
    for step in 1..=n {
        for k in (1..=step).rev() {
            probs[k] = 0.5 * (probs[k] + probs[k - 1]);
        }
        probs[0] *= 0.5;
    }
    let mut tail = 0.0_f64;
    for k in 0..=n {
        let mean = (k as f64) / (n as f64);
        if (mean - 0.5).abs() > eps {
            tail += probs[k];
        }
    }
    tail
}

fn main() {
    // 1. Exponential concentration of tail-limit event {|S_n/n - 1/2| <= 0.1} -> probability 1
    let p20 = binom_tail_prob(20, 0.1);
    let p40 = binom_tail_prob(40, 0.1);
    let p80 = binom_tail_prob(80, 0.1);
    let p160 = binom_tail_prob(160, 0.1);
    assert!(p20 > p40 && p40 > p80 && p80 > p160);
    assert!(p160 < 0.015, "Expected exponential decay at n=160, got {}", p160);

    // 2. Exact exhaustive check on 2^10 = 1024 independent Bernoulli(0.5) paths:
    //    Prefix event E = {X_0 = 1} (P(E) = 0.5) vs tail-window event F = {sum_{k=4}^9 X_k >= 4}
    let n = 10usize;
    let total = 1usize << n;
    let mut cnt_e = 0usize;
    let mut cnt_f = 0usize;
    let mut cnt_ef = 0usize;
    for mask in 0..total {
        let in_e = (mask & 1) == 1;
        let tail_sum = ((mask >> 4) & 0x3F).count_ones();
        let in_f = tail_sum >= 4;
        if in_e { cnt_e += 1; }
        if in_f { cnt_f += 1; }
        if in_e && in_f { cnt_ef += 1; }
    }
    let pe = (cnt_e as f64) / (total as f64);
    let pf = (cnt_f as f64) / (total as f64);
    let pef = (cnt_ef as f64) / (total as f64);
    let indep_err = (pef - pe * pf).abs();
    assert!(indep_err < 1e-15);

    // 3. Boundary counterexample: Dependent Polya-urn tail limit Theta ~ Beta(2, 3)
    //    Density f(t) = 12 * t * (1 - t)^2 on [0, 1].
    //    Exact CDF F(1/2) = int_0^{1/2} (12 t - 24 t^2 + 12 t^3) dt
    //                     = [6 t^2 - 8 t^3 + 3 t^4]_0^{1/2} = 6/4 - 8/8 + 3/16 = 3/2 - 1 + 3/16 = 11/16 = 0.6875!
    //    Numeric Simpson check on [0, 0.5]:
    let m = 1000usize;
    let h = 0.5_f64 / (m as f64);
    let mut cdf_half = 0.0_f64;
    for i in 0..=m {
        let t = (i as f64) * h;
        let w = if i == 0 || i == m { 1.0 } else if i % 2 == 1 { 4.0 } else { 2.0 };
        cdf_half += w * 12.0 * t * (1.0 - t).powi(2);
    }
    cdf_half *= h / 3.0;
    let exact_11_16 = 11.0_f64 / 16.0_f64;
    let polya_err = (cdf_half - exact_11_16).abs();
    let non_zero_one_gap = cdf_half.min(1.0 - cdf_half); // 5/16 = 0.3125 > 0!
    assert!(polya_err < 1e-13);
    assert!((non_zero_one_gap - 5.0 / 16.0).abs() < 1e-13);

    println!(
        "KOLMOGOROV_ZERO_ONE_VERIFIER: p20={:.5} p40={:.5} p80={:.5} p160={:.5} indep_err={:.3e} polya_p={:.6} polya_err={:.3e} non_01_gap={:.6}",
        p20, p40, p80, p160, indep_err, cdf_half, polya_err, non_zero_one_gap
    );
    println!("KOLMOGOROV_ZERO_ONE_VERIFIER_PASS");
}
