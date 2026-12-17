// Pure-Rust exact numerical oracle for Wave-17 Batch 1 (Suite 181):
// Chernoff-Hoeffding Sub-Gaussian Concentration vs Chebyshev & Correlated-Copies Wall
// Zero external crates; compiles with `rustc -O`.

fn log_binom_pmf(n: usize, k: usize, p: f64) -> f64 {
    // Exact log(C(n, k) p^k (1-p)^(n-k)) via lgamma-free exact log-factorial sum
    let mut lf = 0.0_f64;
    for i in 1..=n {
        lf += (i as f64).ln();
    }
    for i in 1..=k {
        lf -= (i as f64).ln();
    }
    for i in 1..=(n - k) {
        lf -= (i as f64).ln();
    }
    lf + (k as f64) * p.ln() + ((n - k) as f64) * (1.0 - p).ln()
}

fn kl_bern(q: f64, p: f64) -> f64 {
    q * (q / p).ln() + (1.0 - q) * ((1.0 - q) / (1.0 - p)).ln()
}

fn main() {
    // 1. Exact Binomial(n=100, p=0.5) upper tail P(S_100 / 100 - 0.5 >= t)
    // Compare Exact tail vs Chernoff KL bound exp(-n D_KL(0.5+t || 0.5)) vs Hoeffding exp(-2 n t^2) vs Chebyshev 1/(4 n t^2)
    let n = 100usize;
    let p = 0.5_f64;
    let mut hoeff_viol = 0usize;
    let mut chern_viol = 0usize;
    for k_thr in 55..=80 {
        let t = (k_thr as f64) / (n as f64) - p;
        let mut exact_tail = 0.0_f64;
        for k in k_thr..=n {
            exact_tail += log_binom_pmf(n, k, p).exp();
        }
        let hoeff = (-2.0 * (n as f64) * t * t).exp();
        let chern = (-(n as f64) * kl_bern(p + t, p)).exp();
        if exact_tail > hoeff + 1e-15 {
            hoeff_viol += 1;
        }
        if exact_tail > chern + 1e-15 {
            chern_viol += 1;
        }
        // Chernoff is always sharper than or equal to Hoeffding (Pinsker: D_KL(p+t || p) >= 2 t^2!)
        assert!(chern <= hoeff + 1e-15);
    }

    // Highlight t = 0.25 (k >= 75 out of 100):
    let t_star = 0.25_f64;
    let mut exact_75 = 0.0_f64;
    for k in 75..=100 {
        exact_75 += log_binom_pmf(100, k, 0.5).exp();
    }
    let hoeff_75 = (-2.0 * 100.0 * t_star * t_star).exp(); // exp(-12.5) = 3.72665e-6
    let chern_75 = (-100.0 * kl_bern(0.75, 0.5)).exp(); // 1.4882e-6
    let cheby_75 = 0.25 / (100.0 * t_star * t_star); // 0.04 (one-sided Cantelli: 0.25/(0.25+6.25) = 0.03846)
    let hoeff_vs_cheby_gain = cheby_75 / hoeff_75; // > 10,700x sharper than Chebyshev!

    // 2. Honest Failure Wall: Dependent / Identical Copies (X_1 = X_2 = ... = X_100 ~ Bern(0.5))
    // Same marginal distribution [0, 1] and mean 0.5, YET independence is broken:
    // P(bar X_100 - 0.5 >= 0.25) = P(X_1 = 1) = 0.500000 >> 3.7267e-6 = exp(-12.5) (134,169x Hoeffding violation!)
    let dep_tail_75 = 0.5_f64;
    let dep_violation_ratio = dep_tail_75 / hoeff_75;

    assert_eq!(hoeff_viol, 0);
    assert_eq!(chern_viol, 0);
    assert!(exact_75 < chern_75 && chern_75 < hoeff_75);
    assert!(hoeff_vs_cheby_gain > 10_000.0);
    assert!(dep_violation_ratio > 130_000.0);

    println!(
        "CHERNOFF_HOEFFDING_TAIL_ORACLE PASS | hoeff_viol={}/26 chern_viol={}/26 exact_75={:.3e} chern_75={:.3e} hoeff_75={:.3e} cheby_75={:.4} hoeff_vs_cheby={:.1} | WALL_DEPENDENT_COPIES dep_tail={:.4} dep_viol_ratio={:.1}",
        hoeff_viol, chern_viol, exact_75, chern_75, hoeff_75, cheby_75, hoeff_vs_cheby_gain, dep_tail_75, dep_violation_ratio
    );
}
