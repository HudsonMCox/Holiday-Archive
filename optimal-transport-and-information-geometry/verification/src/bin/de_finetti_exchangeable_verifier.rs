// de Finetti Representation Theorem for Exchangeable Binary Sequences Oracle
// (1) Beta-Binomial Polya-urn mixture with Theta ~ Beta(a=2, b=3):
//     Exact joint law P(X_1=x_1,...,X_n=x_n) = B(a + k, b + n - k) / B(a, b) depends ONLY on k = sum x_i.
//     Verified exhaustively on ALL 2^6 = 64 binary tuples:
//     - Exact permutation invariance (max_sym_err = 0.000e0) & total probability sum = 1 (err < 1e-15).
//     - Exact positive correlation Cov(X_1, X_2) = Var(Theta) = ab / ((a+b)^2 (a+b+1)) = 6 / 150 = 1/25?
//       Wait: a=2, b=3 -> a+b=5, a+b+1=6 -> Var(Theta) = 6 / (25 * 6) = 1/25 = 0.04!
//       Exact match with discrete sum over 2^6 tuples to machine precision (< 1e-15)!
// (2) Honest Finite Non-Extendable Urn Wall:
//     Sampling WITHOUT replacement from an urn with 2 red + 2 black balls (n = 4) is strictly
//     exchangeable across all 4! = 24 permutations (P(k=2) = 1, each of 6 binary strings has prob 1/6),
//     YET Cov(X_1, X_2) = E[X_1 X_2] - E[X_1]^2 = (1/6) - (1/2)^2 = -1/12 = -0.083333 < 0!
//     Since EVERY infinite de Finetti mixture forces Cov(X_1, X_2) = Var(Theta) >= 0, this
//     finite exchangeable sequence CANNOT be represented as a mixture of i.i.d. Bernoulli laws!

fn beta_fn(a: usize, b: usize) -> f64 {
    // For positive integers a, b: B(a, b) = (a-1)! (b-1)! / (a + b - 1)!
    let fact = |n: usize| -> f64 {
        let mut f = 1.0_f64;
        for i in 2..=n {
            f *= i as f64;
        }
        f
    };
    fact(a - 1) * fact(b - 1) / fact(a + b - 1)
}

fn main() {
    let a = 2usize;
    let b = 3usize;
    let n = 6usize;
    let denom = beta_fn(a, b);

    // Exhaustive distribution over all 2^6 = 64 binary sequences
    let mut prob_sum = 0.0_f64;
    let mut e_x1 = 0.0_f64;
    let mut e_x1x2 = 0.0_f64;
    let mut max_sym_err = 0.0_f64;
    let mut k_probs = vec![-1.0_f64; n + 1];

    for mask in 0..(1usize << n) {
        let k = mask.count_ones() as usize;
        let p = beta_fn(a + k, b + n - k) / denom;
        prob_sum += p;
        if k_probs[k] < 0.0 {
            k_probs[k] = p;
        } else {
            let e = (p - k_probs[k]).abs();
            if e > max_sym_err {
                max_sym_err = e;
            }
        }
        let x1 = (mask & 1) as f64;
        let x2 = ((mask >> 1) & 1) as f64;
        e_x1 += x1 * p;
        e_x1x2 += x1 * x2 * p;
    }
    let sum_err = (prob_sum - 1.0).abs();
    let mean_exact = (a as f64) / ((a + b) as f64); // 2/5 = 0.4
    let mean_err = (e_x1 - mean_exact).abs();
    let cov_obs = e_x1x2 - e_x1 * e_x1;
    let var_theta = ((a * b) as f64) / (((a + b) * (a + b) * (a + b + 1)) as f64); // 6 / 150 = 0.04
    let cov_err = (cov_obs - var_theta).abs();

    assert!(sum_err < 1e-14, "sum_err={}", sum_err);
    assert!(max_sym_err < 1e-14);
    assert!(mean_err < 1e-14);
    assert!(cov_err < 1e-14, "cov_err={}", cov_err);
    assert!(cov_obs > 0.0);

    // Check moment-generating convergence via Simpson integration of int_0^1 t^k (1-t)^{n-k} f_Beta(t) dt
    // for k = 3, n = 6: exact P = B(5, 6)/B(2, 3) = (24*120 / 3628800) / (1*2 / 24) = (2880/3628800) * 12 = 1/105
    let m_steps = 1000usize;
    let h = 1.0_f64 / (m_steps as f64);
    let mut int_val = 0.0_f64;
    for i in 0..=m_steps {
        let t = (i as f64) * h;
        let w = if i == 0 || i == m_steps {
            1.0
        } else if i % 2 == 1 {
            4.0
        } else {
            2.0
        };
        // f_Beta(2, 3)(t) = 12 * t * (1 - t)^2
        let f_beta = 12.0 * t * (1.0 - t).powi(2);
        int_val += w * t.powi(3) * (1.0 - t).powi(3) * f_beta;
    }
    int_val *= h / 3.0;
    let mix_err = (int_val - k_probs[3]).abs();
    assert!(mix_err < 1e-13, "mix_err={}", mix_err);

    // Honest Finite Non-Extendable Urn Wall: 2 red + 2 black balls drawn without replacement (n = 4)
    // Exchangeable across all 16 binary strings (6 strings with k=2 each get prob 1/6, others 0).
    let mut w_e1 = 0.0_f64;
    let mut w_e12 = 0.0_f64;
    let mut w_valid = 0usize;
    for mask in 0..(1usize << 4) {
        if mask.count_ones() == 2 {
            w_valid += 1;
            let p = 1.0_f64 / 6.0_f64;
            let x1 = (mask & 1) as f64;
            let x2 = ((mask >> 1) & 1) as f64;
            w_e1 += x1 * p;
            w_e12 += x1 * x2 * p;
        }
    }
    assert_eq!(w_valid, 6);
    let wall_cov = w_e12 - w_e1 * w_e1; // 1/6 - 1/4 = -1/12 = -0.083333
    let wall_cov_err = (wall_cov - (-1.0_f64 / 12.0_f64)).abs();
    assert!(wall_cov_err < 1e-15);
    assert!(wall_cov < -0.08);

    println!(
        "DE_FINETTI_ORACLE: sum_err={:.3e} sym_err={:.3e} cov_obs={:.6} var_theta={:.6} cov_err={:.3e} mix_err={:.3e} wall_cov={:.6} wall_cov_err={:.3e}",
        sum_err, max_sym_err, cov_obs, var_theta, cov_err, mix_err, wall_cov, wall_cov_err
    );
    println!("DE_FINETTI_EXCHANGEABLE_ORACLE_PASS");
}
