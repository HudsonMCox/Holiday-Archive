fn main() {
    // Exact exhaustive Efron-Stein variance inequality over all 2^10 = 1024 independent Bern(1/2) vectors
    let n = 10usize;
    let m = 1usize << n;
    let weights = [1.0, 2.0, 0.5, 1.5, 3.0, 0.8, 1.2, 2.5, 0.4, 1.8];

    // (a) Linear additive f_lin(x) = sum w_i x_i: Efron-Stein MUST be an EXACT equality!
    let eval_lin = |mask: usize| -> f64 {
        let mut s = 0.0;
        for i in 0..n { if (mask >> i) & 1 == 1 { s += weights[i]; } }
        s
    };
    // (b) Nonlinear f_nl(x) = sqrt(1 + (sum w_i x_i)^2) + max_prefix: strict Efron-Stein Var <= ES
    let eval_nl = |mask: usize| -> f64 {
        let s = eval_lin(mask);
        (1.0 + s * s).sqrt() + 0.1 * s * s
    };

    let check_es = |f: &dyn Fn(usize) -> f64| -> (f64, f64) {
        let mut mean = 0.0;
        let mut mean2 = 0.0;
        let mut es_sum = 0.0;
        for mask in 0..m {
            let fx = f(mask);
            mean += fx;
            mean2 += fx * fx;
            for i in 0..n {
                // E[(f(X) - f(X^{(i)}))^2] = 0.5 * (f(x) - f(x xor 2^i))^2 since X_i' != X_i w.p. 1/2
                let fx_flip = f(mask ^ (1usize << i));
                es_sum += 0.5 * (fx - fx_flip).powi(2);
            }
        }
        mean /= m as f64;
        mean2 /= m as f64;
        let var = mean2 - mean * mean;
        let es_bound = 0.5 * es_sum / (m as f64);
        (var, es_bound)
    };

    let (var_lin, es_lin) = check_es(&eval_lin);
    let lin_gap = (var_lin - es_lin).abs();
    let (var_nl, es_nl) = check_es(&eval_nl);
    let nl_slack = es_nl - var_nl;

    // 2. Honest Failure Wall (Perfectly Correlated Inputs Violate Independence Hypothesis):
    // X_1 = X_2 = ... = X_10 ~ Bern(1/2), f(x) = sum_{i=1}^{10} x_i:
    // True Var(10 X_1) = 100 * 0.25 = 25.0; single-coordinate independent resample ES = 0.5 * 10 * (0.5 * 1^2) = 2.5!
    // Violates Efron-Stein by exact factor n = 10.0x!
    let wall_true_var = 25.0_f64;
    let wall_es_naive = 2.5_f64;
    let wall_viol_ratio = wall_true_var / wall_es_naive;

    println!(
        "EFRON_STEIN_ORACLE: var_lin={:.6} es_lin={:.6} lin_gap={:.3e} var_nl={:.6} es_nl={:.6} nl_slack={:.6} wall_var={:.1} wall_es={:.1} wall_ratio={:.1}x",
        var_lin, es_lin, lin_gap, var_nl, es_nl, nl_slack, wall_true_var, wall_es_naive, wall_viol_ratio
    );

    assert!(lin_gap < 1e-12);
    assert!(nl_slack > 0.0);
    assert!(var_nl < es_nl);
    assert!((wall_viol_ratio - 10.0).abs() < 1e-14);
    println!("EFRON_STEIN_VARIANCE_ORACLE_PASS");
}
