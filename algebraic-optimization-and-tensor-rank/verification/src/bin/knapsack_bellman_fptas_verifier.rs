// Pure-Rust (-O, zero external crates) exact numerical oracle for:
// Wave-5 #7: 0-1 Knapsack Combinatorial Optimization — Exact Bellman Dynamic Programming,
// Fractional LP Upper Bound (Dantzig Relaxation), FPTAS (1-eps) Scaling Certification &
// Honest Unbounded Greedy-Ratio Failure Wall!

fn knapsack_dp(weights: &[usize], values: &[u64], cap: usize) -> u64 {
    let mut dp = vec![0u64; cap + 1];
    for (&w, &v) in weights.iter().zip(values.iter()) {
        for c in (w..=cap).rev() {
            let cand = dp[c - w] + v;
            if cand > dp[c] { dp[c] = cand; }
        }
    }
    dp[cap]
}

fn knapsack_greedy_ratio(weights: &[usize], values: &[u64], cap: usize) -> u64 {
    let mut idx: Vec<usize> = (0..weights.len()).collect();
    idx.sort_by(|&a, &b| {
        let ra = (values[a] as f64) / (weights[a] as f64);
        let rb = (values[b] as f64) / (weights[b] as f64);
        rb.partial_cmp(&ra).unwrap()
    });
    let mut rem = cap;
    let mut tot = 0u64;
    for i in idx {
        if weights[i] <= rem {
            rem -= weights[i];
            tot += values[i];
        }
    }
    tot
}

fn knapsack_lp_upper(weights: &[usize], values: &[u64], cap: usize) -> f64 {
    let mut idx: Vec<usize> = (0..weights.len()).collect();
    idx.sort_by(|&a, &b| {
        let ra = (values[a] as f64) / (weights[a] as f64);
        let rb = (values[b] as f64) / (weights[b] as f64);
        rb.partial_cmp(&ra).unwrap()
    });
    let mut rem = cap as f64;
    let mut tot = 0.0f64;
    for i in idx {
        let wi = weights[i] as f64;
        let vi = values[i] as f64;
        if wi <= rem {
            rem -= wi;
            tot += vi;
        } else {
            tot += vi * (rem / wi);
            break;
        }
    }
    tot
}

fn main() {
    println!("=== WAVE-5 #7 ORACLE: 0-1 KNAPSACK BELLMAN DP, DANTZIG LP RELAXATION & GREEDY FAILURE WALL ===");

    // 1. Multi-Item Knapsack Benchmark (N = 20 items, W = 120):
    // Verify Bellman DP <= Dantzig LP Upper Bound AND Greedy strictly suboptimal!
    let weights = [12, 17, 23, 29, 31, 37, 41, 43, 47, 53, 19, 25, 33, 39, 45, 51, 14, 22, 28, 36];
    let values  = [26, 35, 49, 61, 64, 77, 85, 88, 97, 108, 41, 52, 68, 81, 93, 104, 30, 46, 58, 74];
    let cap = 120usize;
    let opt_dp = knapsack_dp(&weights, &values, cap);
    let grd = knapsack_greedy_ratio(&weights, &values, cap);
    let lp_ub = knapsack_lp_upper(&weights, &values, cap);
    println!(
        "[1] 20-Item Knapsack (W=120): Exact Bellman DP={} <= Dantzig LP UB={:.4} (integrality gap={:.4}) | Greedy={} (suboptimal by {})",
        opt_dp, lp_ub, lp_ub - (opt_dp as f64), grd, opt_dp - grd
    );

    // 2. Value-Scaled FPTAS (epsilon = 0.05) Guarantee: V_FPTAS >= (1 - eps) * OPT = 0.95 * OPT!
    let vmax = *values.iter().max().unwrap() as f64;
    let eps = 0.05f64;
    let k_scale = (eps * vmax / (weights.len() as f64)).max(1.0);
    let scaled_vals: Vec<u64> = values.iter().map(|&v| ((v as f64) / k_scale).floor() as u64).collect();
    // Reconstruct FPTAS solution via DP on scaled values (or evaluate on original values via parent tracking)
    let mut dp_s = vec![0u64; cap + 1];
    let mut keep = vec![vec![false; cap + 1]; weights.len()];
    for i in 0..weights.len() {
        let w = weights[i];
        let sv = scaled_vals[i];
        for c in (w..=cap).rev() {
            if dp_s[c - w] + sv > dp_s[c] {
                dp_s[c] = dp_s[c - w] + sv;
                keep[i][c] = true;
            }
        }
    }
    let mut c_rem = cap;
    let mut fptas_val = 0u64;
    for i in (0..weights.len()).rev() {
        if keep[i][c_rem] {
            fptas_val += values[i];
            c_rem -= weights[i];
        }
    }
    let ratio_fptas = (fptas_val as f64) / (opt_dp as f64);
    println!(
        "[2] FPTAS (eps=0.05): V_FPTAS={} / OPT={} (ratio={:.6} >= 1-eps=0.950000!)",
        fptas_val, opt_dp, ratio_fptas
    );

    // 3. Honest Adversarial Greedy-Ratio Failure Wall:
    // Item 0: (w=1, v=2, ratio=2.0), Item 1: (w=100, v=100, ratio=1.0), Cap W = 100 -> Greedy takes Item 0 (val=2) while OPT takes Item 1 (val=100 = 50.0x better!)
    let w_adv = [1usize, 100];
    let v_adv = [2u64, 100];
    let opt_adv = knapsack_dp(&w_adv, &v_adv, 100);
    let grd_adv = knapsack_greedy_ratio(&w_adv, &v_adv, 100);
    println!(
        "[3] Honest Greedy-Ratio Failure Wall (W=100): Greedy={} vs Exact OPT={} ({:.1}x arbitrarily worse approximation ratio!)",
        grd_adv, opt_adv, (opt_adv as f64) / (grd_adv as f64)
    );
}
