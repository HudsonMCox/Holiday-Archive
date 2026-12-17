fn main() {
    // 1. Doob Optional Stopping Theorem for bounded two-sided barrier [-a, +b], a = 4, b = 6
    // Solve exact harmonic system p_i = 0.5*(p_{i-1} + p_{i+1}) and mean hitting time t_i = 1 + 0.5*(t_{i-1} + t_{i+1})
    // via Gauss-Seidel/Jacobi on interior states i = 1..9 (0 -> -4, 4 -> 0, 10 -> +6)
    let a = 4usize;
    let b = 6usize;
    let m = a + b; // 10
    let mut p = vec![0.0_f64; m + 1];
    p[m] = 1.0;
    let mut t = vec![0.0_f64; m + 1];
    for _ in 0..4000 {
        for i in 1..m {
            p[i] = 0.5 * (p[i - 1] + p[i + 1]);
            t[i] = 1.0 + 0.5 * (t[i - 1] + t[i + 1]);
        }
    }
    let prob_b = p[a]; // exact a/(a+b) = 4/10 = 0.4
    let e_s_tau = (b as f64) * prob_b - (a as f64) * (1.0 - prob_b); // exact 0.0
    let e_s2_tau = ((b * b) as f64) * prob_b + ((a * a) as f64) * (1.0 - prob_b); // exact a*b = 24.0
    let e_tau = t[a]; // exact a*b = 24.0
    let ost_mean_err = e_s_tau.abs();
    let ost_quad_err = (e_s2_tau - e_tau).abs().max((e_tau - 24.0).abs());

    // 2. Exact exhaustive Doob L^2 maximal inequality across ALL 2^12 = 4096 paths of length N = 12:
    // P(max_{k <= N} |S_k| >= lam) <= E[S_N^2] / lam^2 = N / lam^2, and E[max S_k^2] <= 4 E[S_N^2]
    let n_paths = 1usize << 12;
    let mut hit_lam6 = 0usize;
    let mut sum_max_sq = 0.0_f64;
    let mut sum_end_sq = 0.0_f64;
    for mask in 0..n_paths {
        let mut s = 0i32;
        let mut max_abs = 0i32;
        for step in 0..12 {
            if (mask >> step) & 1 == 1 { s += 1; } else { s -= 1; }
            if s.abs() > max_abs { max_abs = s.abs(); }
        }
        if max_abs >= 6 { hit_lam6 += 1; }
        sum_max_sq += (max_abs * max_abs) as f64;
        sum_end_sq += (s * s) as f64;
    }
    let p_max_ge6 = (hit_lam6 as f64) / (n_paths as f64);
    let doob_markov_bound = 12.0 / 36.0; // 1/3 = 0.333333
    let e_max_sq = sum_max_sq / (n_paths as f64);
    let e_end_sq = sum_end_sq / (n_paths as f64); // exact 12.0
    let doob_l2_ratio = e_max_sq / e_end_sq; // MUST be <= 4.0

    // 3. Honest Failure Wall (Unbounded Stopping Time tau_1 = inf{n : S_n = +1}):
    // P(tau_1 < inf) = 1 => E[S_{tau_1}] = +1 != 0 = S_0 (violates OST by 1.0!)
    // Why? E[tau_1] = +infty: exact survival P(tau_1 > 2k) = C(2k, k) 2^{-2k} gives
    // partial expectation sum_{n=0}^{2K-1} P(tau_1 > n) diverging as O(sqrt(K)):
    // K = 50 -> ~16, K = 500 -> ~50, K = 5000 -> ~159!
    let mut central = 1.0_f64; // C(0,0) * 2^0 = 1
    let mut e_tau_50 = 0.0_f64;
    let mut e_tau_500 = 0.0_f64;
    let mut e_tau_5000 = 0.0_f64;
    let mut acc = 0.0_f64;
    for k in 0..5000usize {
        // P(tau_1 > 2k) = central, P(tau_1 > 2k + 1) = central (since S_{2k+1} is odd, hits 1 on odd steps)
        // More precisely: P(tau_1 > 2k) = C(2k, k) 2^{-2k}, P(tau_1 > 2k+1) = C(2k+2, k+1) 2^{-(2k+2)}?
        // Actually P(max_{m <= n} S_m < 1) = P(S_n = 0) + P(S_n = -1) -> for n=2k: C(2k,k)2^{-2k}; for n=2k+1: C(2k+1,k)2^{-(2k+1)} = C(2k,k)2^{-2k}!
        acc += 2.0 * central;
        if k + 1 == 50 { e_tau_50 = acc; }
        if k + 1 == 500 { e_tau_500 = acc; }
        if k + 1 == 5000 { e_tau_5000 = acc; }
        let kf = (k + 1) as f64;
        central *= (2.0 * kf - 1.0) / (2.0 * kf);
    }
    let wall_ost_viol = 1.0_f64; // E[S_{tau_1}] - S_0 = 1 - 0 = 1.0!
    let wall_tau_growth = e_tau_5000 / e_tau_50; // ~10.0x (sqrt(100) = 10!)

    println!(
        "DOOB_MARTINGALE_ORACLE: ost_err={:.3e} quad_err={:.3e} e_tau={:.6} p_ge6={:.6} bound={:.6} l2_ratio={:.4} wall_viol={:.1} wall_etau=[{:.2},{:.2},{:.2}] growth={:.4}",
        ost_mean_err, ost_quad_err, e_tau, p_max_ge6, doob_markov_bound, doob_l2_ratio, wall_ost_viol, e_tau_50, e_tau_500, e_tau_5000, wall_tau_growth
    );

    assert!(ost_mean_err < 1e-13);
    assert!(ost_quad_err < 1e-12);
    assert!(p_max_ge6 <= doob_markov_bound);
    assert!((e_end_sq - 12.0).abs() < 1e-14);
    assert!(doob_l2_ratio <= 4.0);
    assert!(e_tau_5000 > 150.0);
    assert!(wall_tau_growth > 9.5);
    println!("DOOB_MARTINGALE_OPTIMAL_ORACLE_PASS");
}
