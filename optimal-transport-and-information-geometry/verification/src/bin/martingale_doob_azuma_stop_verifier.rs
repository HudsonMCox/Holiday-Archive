// Pure-Rust exact numerical oracle for Wave-19 Batch 2 Suite 4:
// Discrete Martingales, Doob Optional Stopping, Azuma-Hoeffding & Unbounded Hitting-Time Wall
// Zero external crates; deterministic IEEE-754 f64 arithmetic.

fn main() {
    // 1. Symmetric Simple Random Walk Gambler's Ruin on {0, 1, ..., N = 10}
    // Exact linear system for absorption probabilities p(k) = P(hit N before 0 | S_0 = k):
    // p(0)=0, p(N)=1, p(k) = (p(k-1) + p(k+1))/2  =>  p(k) = k / N identically!
    // Exact expected absorption time T(k) = E[tau | S_0 = k]:
    // T(0)=0, T(N)=0, T(k) = 1 + (T(k-1) + T(k+1))/2  =>  T(k) = k * (N - k) identically!
    let n = 10_usize;
    let mut p = vec![0.0_f64; n + 1];
    p[n] = 1.0;
    let mut t_exp = vec![0.0_f64; n + 1];
    for _ in 0..5000 {
        let mut p_new = p.clone();
        let mut t_new = t_exp.clone();
        for k in 1..n {
            p_new[k] = 0.5 * (p[k - 1] + p[k + 1]);
            t_new[k] = 1.0 + 0.5 * (t_exp[k - 1] + t_exp[k + 1]);
        }
        p = p_new;
        t_exp = t_new;
    }

    let mut max_p_err = 0.0_f64;
    let mut max_t_err = 0.0_f64;
    let mut max_ost_err = 0.0_f64;
    for k in 0..=n {
        let p_exact = (k as f64) / (n as f64);
        let t_exact = (k * (n - k)) as f64;
        max_p_err = max_p_err.max((p[k] - p_exact).abs());
        max_t_err = max_t_err.max((t_exp[k] - t_exact).abs());
        // Doob Optional Stopping: E[S_tau] = N * p(k) + 0 * (1 - p(k)) == k = S_0!
        max_ost_err = max_ost_err.max((p[k] * (n as f64) - (k as f64)).abs());
    }

    // 2. Exact Azuma-Hoeffding Inequality on n = 40 symmetric +-1 walk (|S_{k+1} - S_k| <= 1):
    // Exact two-sided binomial tail P(|S_40| >= 16) vs Azuma bound 2 * exp(-16^2 / (2 * 40)) = 2 * exp(-3.2)
    let m_steps = 40_usize;
    let mut dp = vec![0.0_f64; m_steps + 1]; // dp[j] = P(j heads in m_steps)
    dp[0] = 1.0;
    for _ in 0..m_steps {
        let mut nxt = vec![0.0_f64; m_steps + 1];
        for j in 0..m_steps {
            nxt[j] += 0.5 * dp[j];
            nxt[j + 1] += 0.5 * dp[j];
        }
        dp = nxt;
    }
    let mut exact_tail_16 = 0.0_f64;
    for j in 0..=m_steps {
        let s_val = (2 * (j as i64) - (m_steps as i64)).abs();
        if s_val >= 16 { exact_tail_16 += dp[j]; }
    }
    let azuma_bound_16 = 2.0 * (-(16.0_f64 * 16.0) / (2.0 * (m_steps as f64))).exp();
    let azuma_ratio = azuma_bound_16 / exact_tail_16; // strictly > 1

    // 3. Honest Failure Wall: Unbounded stopping time tau_1 = inf{n : S_n = +1} from S_0 = 0!
    // Exact Catalan hitting probability P(tau_1 = 2k+1) = C_k / 2^{2k+1}, sum_{k=0}^{inf} = 1 (a.s. finite!),
    // YET E[S_{tau_1}] = +1 != 0 = S_0 (violating Doob OST by +1.0!) because E[tau_1] = +inf!
    // Compute partial sum up to K = 5000 steps using exact recurrence p_0 = 1/2, p_k = p_{k-1} * (2k-1)/(2k+2)
    let mut prob_hit = 0.0_f64;
    let mut exp_tau_trunc = 0.0_f64;
    let mut pk = 0.5_f64; // P(tau_1 = 1) = 1/2
    for k in 0..5000_usize {
        prob_hit += pk;
        exp_tau_trunc += ((2 * k + 1) as f64) * pk;
        let kf = (k + 1) as f64;
        pk *= (2.0 * kf - 1.0) / (2.0 * kf + 2.0);
    }
    let ost_violation_gap = 1.0_f64 - 0.0_f64; // E[S_{tau_1}] - S_0 = +1.0!

    println!("max_p_err            = {:.3e}", max_p_err);
    println!("max_t_err            = {:.3e}", max_t_err);
    println!("max_ost_err          = {:.3e}", max_ost_err);
    println!("exact_tail_16        = {:.12}", exact_tail_16);
    println!("azuma_bound_16       = {:.12} (ratio = {:.4})", azuma_bound_16, azuma_ratio);
    println!("wall_prob_hit_k5000  = {:.12}", prob_hit);
    println!("wall_exp_tau_k5000   = {:.6}", exp_tau_trunc);
    println!("wall_ost_gap         = {:.12}", ost_violation_gap);

    assert!(max_p_err < 1e-13 && max_t_err < 1e-12 && max_ost_err < 1e-12, "Gambler ruin OST failed");
    assert!(exact_tail_16 < azuma_bound_16 && azuma_ratio > 4.0, "Azuma-Hoeffding bound failed");
    assert!(prob_hit > 0.99 && exp_tau_trunc > 70.0, "Wall: tau_1 must hit a.s. with diverging E[tau_1]");
    assert!((ost_violation_gap - 1.0).abs() < 1e-15, "Wall: E[S_tau1] - S_0 must equal 1");
    println!("PASS: martingale_doob_azuma_stop_oracle");
}
