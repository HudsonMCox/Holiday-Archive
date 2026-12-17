// Pure-Rust exact numerical oracle for Wave-18 Batch 2 Suite 3:
// Cramer Large Deviations Rate Function, Sanov KL Duality & Heavy-Tailed Cauchy Breakdown Wall
// Zero external crates; deterministic IEEE-754 f64 arithmetic.

use std::f64::consts::PI;

fn log_comb(n: usize, k: usize) -> f64 {
    let mut s = 0.0_f64;
    for i in 1..=k {
        s += ((n - k + i) as f64).ln() - (i as f64).ln();
    }
    s
}

fn bernoulli_rate_i(a: f64) -> f64 {
    // I(a) = D_KL(Ber(a) || Ber(1/2)) = a ln(2a) + (1-a) ln(2(1-a))
    a * (2.0 * a).ln() + (1.0 - a) * (2.0 * (1.0 - a)).ln()
}

fn main() {
    // 1. Bernoulli(1/2) exact binomial tail P(S_n / n >= a) for a = 0.7 across n = 50, 100, 400
    let a = 0.7_f64;
    let exact_i = bernoulli_rate_i(a); // 0.7 ln(1.4) + 0.3 ln(0.6) = 0.08228287850505178

    let mut rates = [0.0_f64; 3];
    let ns = [50_usize, 100, 400];
    for (idx, &n) in ns.iter().enumerate() {
        let k_start = (a * (n as f64)).ceil() as usize;
        // Compute exact log P(S_n >= k_start) via log-sum-exp over binomial PMF
        let mut max_lp = f64::NEG_INFINITY;
        let mut lps = Vec::new();
        for k in k_start..=n {
            let lp = log_comb(n, k) - (n as f64) * 2.0_f64.ln();
            if lp > max_lp { max_lp = lp; }
            lps.push(lp);
        }
        let sum_exp: f64 = lps.iter().map(|&lp| (lp - max_lp).exp()).sum();
        let log_prob = max_lp + sum_exp.ln();
        // Chernoff upper bound: (1/n) ln P <= -I(a)  <=>  -(1/n) ln P >= I(a)
        let emp_rate = -log_prob / (n as f64);
        assert!(emp_rate >= exact_i - 1e-14, "Chernoff upper bound violated at n={}", n);
        rates[idx] = emp_rate;
    }

    // Monotone convergence of -(1/n) ln P(S_n/n >= 0.7) downward toward exact I(0.7)
    let gap_50 = rates[0] - exact_i;
    let gap_100 = rates[1] - exact_i;
    let gap_400 = rates[2] - exact_i;
    assert!(gap_50 > gap_100 && gap_100 > gap_400 && gap_400 < 0.01, "Cramer limit convergence failed");

    // 2. Legendre-Fenchel duality check at optimal tilting theta* = ln(a / (1 - a)) = ln(7/3)
    // Lambda(theta) = ln((1 + e^theta) / 2), so theta* * a - Lambda(theta*) == I(a) identically
    let theta_star = (a / (1.0 - a)).ln();
    let cgf = ((1.0 + theta_star.exp()) / 2.0).ln();
    let legendre_val = theta_star * a - cgf;
    let legendre_err = (legendre_val - exact_i).abs();

    // 3. Quadratic Gaussian rate function I_G(a) = a^2 / 2 vs Pinsker lower bound 2(a - 1/2)^2 <= I(a)
    let pinsker_lb = 2.0 * (a - 0.5).powi(2); // 2 * 0.04 = 0.08
    let pinsker_margin = exact_i - pinsker_lb; // 0.0022828785... > 0

    // 4. Honest Failure Wall: Heavy-tailed standard Cauchy(0, 1) sample mean Xbar_n
    // By stability of Cauchy distribution, Xbar_n =^d X_1 for ALL n >= 1!
    // Exact tail probability P(Xbar_n >= 1) = 1/2 - (1/pi)*arctan(1) = 1/2 - 1/4 = 0.25 for EVERY n!
    // Hence -(1/n) ln P(Xbar_n >= 1) = (ln 4)/n -> 0 (Cramer rate I(1) == 0, ZERO exponential concentration!)
    let cauchy_tail_exact = 0.5 - (1.0_f64.atan()) / PI; // exact 0.25
    let cauchy_rate_n400 = -(cauchy_tail_exact.ln()) / 400.0; // 0.0034657... -> 0
    let bernoulli_tail_n400 = (-400.0 * rates[2]).exp(); // ~ 3.5e-16!
    let tail_ratio_n400 = cauchy_tail_exact / bernoulli_tail_n400; // > 1e14x heavier!

    println!("exact_cramer_I_07     = {:.12}", exact_i);
    println!("legendre_err          = {:.3e}", legendre_err);
    println!("pinsker_lb_07         = {:.12} (margin = {:.12})", pinsker_lb, pinsker_margin);
    println!("emp_rate_n50          = {:.12} (gap = {:.6})", rates[0], gap_50);
    println!("emp_rate_n100         = {:.12} (gap = {:.6})", rates[1], gap_100);
    println!("emp_rate_n400         = {:.12} (gap = {:.6})", rates[2], gap_400);
    println!("bernoulli_tail_n400   = {:.6e}", bernoulli_tail_n400);
    println!("wall_cauchy_tail      = {:.12}", cauchy_tail_exact);
    println!("wall_cauchy_rate_n400 = {:.12}", cauchy_rate_n400);
    println!("wall_tail_ratio_n400  = {:.6e}", tail_ratio_n400);

    assert!(legendre_err < 1e-15, "Legendre-Fenchel duality mismatch");
    assert!(pinsker_margin > 0.0022, "Pinsker bound margin failed");
    assert!((cauchy_tail_exact - 0.25).abs() < 1e-15, "Wall: Cauchy tail must equal exact 1/4");
    assert!(tail_ratio_n400 > 1e14, "Wall: Cauchy tail must dominate Bernoulli by >1e14x at n=400");
    println!("PASS: cramer_chernoff_large_deviations_oracle");
}
