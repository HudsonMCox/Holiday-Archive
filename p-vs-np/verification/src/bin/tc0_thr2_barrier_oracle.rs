// Exact THR o THR (#SAT Pruning, Walsh-Fourier Spectrum & Correlation Barrier) Oracle
// Front #2 of P vs NP (NEXP not subset of TC^0) — Ground-Truth Evaluator for Holiday (:8799)
//
// Evaluates exact Boolean truth tables on n in {6, 8, 10, 12, 14} inputs for depth-2 linear
// threshold circuits THR o THR with k hidden gates (k = 2..16) across three weight regimes:
//   mode 0: Balanced small weights (MAJ o MAJ regime, w in {-2,-1,1,2}, v in {-1,1})
//   mode 1: Fibonacci exponential weights with per-gate variable permutations (non-dictator phi^n, phi^k)
//   mode 2: Super-exponential power-of-2 paired weights (2^n bottom, paired 2^{j/2} top)
//
// Computes exact:
//   - Walsh-Fourier spectral mass W_{<=1}, W_{<=2}, W_{<=3} (via exact O(n 2^n) FWHT)
//   - Spectral L1 norm ||f_hat||_1, Parseval checksum sum f_hat(S)^2 == 1.0
//   - Total influence I(f) = sum |S| f_hat(S)^2 vs sum_j I(g_j) (weight-independent structural invariant!)
//   - Exact correlations with Parity PAR_n, Inner Product IP_2, max Fourier coeff, and Discriminator max_j |E[f*g_j]|
//   - Exact #SAT top-down halfspace-feasibility restriction-tree pruning savings (verified against exact truth table!)
//
// CLI:
//   ./tc0_thr2_barrier_oracle --sweep
//   ./tc0_thr2_barrier_oracle --query-thr2 <n> <k> [weight_mode=1] [seed=777] [trials=5]

use std::env;

struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    fn new(seed: u64) -> Self {
        Self { state: seed }
    }
    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }
    fn next_sign(&mut self) -> i64 {
        if (self.next_u64() & 1) == 0 { 1 } else { -1 }
    }
    fn next_usize(&mut self, bound: usize) -> usize {
        (self.next_u64() as usize) % bound
    }
}

fn fib(m: usize) -> i64 {
    // fib(0)=1, fib(1)=2, fib(2)=3, fib(3)=5, ...
    let mut a: i64 = 1;
    let mut b: i64 = 2;
    if m == 0 {
        return a;
    }
    if m == 1 {
        return b;
    }
    for _ in 2..=m {
        let c = a + b;
        a = b;
        b = c;
    }
    b
}

struct Thr2Circuit {
    n: usize,
    k: usize,
    _weight_mode: usize,
    // Doubled weights and odd thresholds for strictly tie-free integer evaluation:
    // gate j outputs +1 iff sum_i w[j][i] * x_i >= theta[j], where x_i in {-1, +1}.
    w: Vec<Vec<i64>>,
    theta: Vec<i64>,
    v: Vec<i64>,
    top_theta: i64,
    // Precomputed suffix absolute weight sums: rem[j][d] = sum_{i=d}^{n-1} |w[j][i]|
    rem: Vec<Vec<i64>>,
    w1_total: i64,
    w2_total: i64,
}

impl Thr2Circuit {
    fn generate(n: usize, k: usize, weight_mode: usize, seed: u64) -> Self {
        let mix = seed
            .wrapping_mul(0x517cc1b727220a95)
            ^ ((n as u64) << 32)
            ^ ((k as u64) << 16)
            ^ (weight_mode as u64).wrapping_mul(0x9e3779b9);
        let mut rng = SplitMix64::new(mix);

        let mut w = vec![vec![0i64; n]; k];
        let mut theta = vec![0i64; k];
        let mut v = vec![0i64; k];

        let mut w1_total: i64 = 0;
        for j in 0..k {
            // Per-gate random permutation of variable indices 0..n
            let mut perm: Vec<usize> = (0..n).collect();
            for i in (1..n).rev() {
                let r = rng.next_usize(i + 1);
                perm.swap(i, r);
            }
            for i in 0..n {
                let sgn = rng.next_sign();
                let mag: i64 = match weight_mode {
                    0 => {
                        // Balanced small weights in {1, 2}
                        1 + (rng.next_u64() & 1) as i64
                    }
                    1 => {
                        // Fibonacci exponential weights: F_{perm[i]+2}
                        fib(perm[i])
                    }
                    _ => {
                        // Super-exponential power-of-2 weights: 2^{perm[i]}
                        1i64 << (perm[i].min(30))
                    }
                };
                w[j][i] = 2 * sgn * mag; // doubled for tie-free odd threshold
                w1_total += mag;
            }
            // Small offset threshold so each bottom gate is near-balanced and strictly tie-free (odd!)
            let raw_t: i64 = match weight_mode {
                0 => ((rng.next_u64() % 3) as i64) - 1,
                1 => rng.next_sign() * (fib(n / 2) / 2),
                _ => rng.next_sign() * (1i64 << ((n / 2).min(20))),
            };
            theta[j] = 2 * raw_t + 1;
        }

        let mut w2_total: i64 = 0;
        for j in 0..k {
            let sgn = rng.next_sign();
            let mag: i64 = match weight_mode {
                0 => 1,
                1 => fib(j),
                _ => 1i64 << ((j / 2).min(25)),
            };
            v[j] = 2 * sgn * mag;
            w2_total += mag;
        }
        let top_theta = 1i64; // tie-free near-zero threshold

        let mut rem = vec![vec![0i64; n + 1]; k];
        for j in 0..k {
            let mut acc = 0i64;
            for i in (0..n).rev() {
                acc += w[j][i].abs();
                rem[j][i] = acc;
            }
        }

        Self {
            n,
            k,
            _weight_mode: weight_mode,
            w,
            theta,
            v,
            top_theta,
            rem,
            w1_total,
            w2_total,
        }
    }

    /// Exact O(n 2^n) evaluation of all k bottom gates + top gate truth table,
    /// using bit-0 -> x_i = +1, bit-1 -> x_i = -1 (matches standard Walsh-Fourier basis).
    fn eval_truth_tables(&self) -> (Vec<i8>, Vec<Vec<i8>>) {
        let size = 1usize << self.n;
        let mut f_tt = vec![0i8; size];
        let mut g_tts = vec![vec![0i8; size]; self.k];

        // Compute bottom gate partial sums recursively (O(k * 2^n) total additions!)
        fn dfs_eval(
            c: &Thr2Circuit,
            depth: usize,
            mask: usize,
            psums: &mut [i64],
            f_tt: &mut [i8],
            g_tts: &mut [Vec<i8>],
        ) {
            if depth == c.n {
                let mut top_sum: i64 = 0;
                for j in 0..c.k {
                    let gval: i8 = if psums[j] >= c.theta[j] { 1 } else { -1 };
                    g_tts[j][mask] = gval;
                    top_sum += c.v[j] * (gval as i64);
                }
                f_tt[mask] = if top_sum >= c.top_theta { 1 } else { -1 };
                return;
            }
            // Branch bit = 0 => x_depth = +1
            for j in 0..c.k {
                psums[j] += c.w[j][depth];
            }
            dfs_eval(c, depth + 1, mask, psums, f_tt, g_tts);
            // Branch bit = 1 => x_depth = -1 (delta = -2 * w)
            for j in 0..c.k {
                psums[j] -= 2 * c.w[j][depth];
            }
            dfs_eval(c, depth + 1, mask | (1usize << depth), psums, f_tt, g_tts);
            // Restore
            for j in 0..c.k {
                psums[j] += c.w[j][depth];
            }
        }

        let mut psums = vec![0i64; self.k];
        dfs_eval(self, 0, 0, &mut psums, &mut f_tt, &mut g_tts);
        (f_tt, g_tts)
    }

    /// Exact #SAT restriction-tree with halfspace-feasibility pruning.
    /// Returns (sat_count, terminal_leaves, total_nodes, avg_freeze_depth).
    fn eval_sharp_sat_pruning(&self) -> (u64, u64, u64, f64) {
        struct Stats {
            sat_count: u64,
            terminal_leaves: u64,
            total_nodes: u64,
            weighted_depth_sum: f64,
        }
        fn dfs_prune(
            c: &Thr2Circuit,
            depth: usize,
            psums: &mut [i64],
            stats: &mut Stats,
        ) {
            stats.total_nodes += 1;
            let mut top_forced: i64 = 0;
            let mut top_rem: i64 = 0;
            for j in 0..c.k {
                let r = c.rem[j][depth];
                if psums[j] - r >= c.theta[j] {
                    top_forced += c.v[j];
                } else if psums[j] + r < c.theta[j] {
                    top_forced -= c.v[j];
                } else {
                    top_rem += c.v[j].abs();
                }
            }
            let subcube = 1u64 << (c.n - depth);
            if top_forced - top_rem >= c.top_theta {
                stats.sat_count += subcube;
                stats.terminal_leaves += 1;
                stats.weighted_depth_sum += (depth as f64) * (subcube as f64);
                return;
            }
            if top_forced + top_rem < c.top_theta {
                stats.terminal_leaves += 1;
                stats.weighted_depth_sum += (depth as f64) * (subcube as f64);
                return;
            }
            // Must branch (depth < c.n is guaranteed since at depth == n, r == 0 and top_rem == 0)
            for j in 0..c.k {
                psums[j] += c.w[j][depth];
            }
            dfs_prune(c, depth + 1, psums, stats);
            for j in 0..c.k {
                psums[j] -= 2 * c.w[j][depth];
            }
            dfs_prune(c, depth + 1, psums, stats);
            for j in 0..c.k {
                psums[j] += c.w[j][depth];
            }
        }

        let mut psums = vec![0i64; self.k];
        let mut stats = Stats {
            sat_count: 0,
            terminal_leaves: 0,
            total_nodes: 0,
            weighted_depth_sum: 0.0,
        };
        dfs_prune(self, 0, &mut psums, &mut stats);
        let avg_depth = stats.weighted_depth_sum / ((1u64 << self.n) as f64);
        (stats.sat_count, stats.terminal_leaves, stats.total_nodes, avg_depth)
    }
}

/// Exact in-place Fast Walsh-Hadamard Transform returning f_hat(S) for all S in 0..2^n.
fn fwht_normalized(tt: &[i8], n: usize) -> Vec<f64> {
    let size = 1usize << n;
    let mut a: Vec<f64> = tt.iter().map(|&v| v as f64).collect();
    for bit in 0..n {
        let step = 1usize << bit;
        let mut i = 0;
        while i < size {
            for j in i..(i + step) {
                let u = a[j];
                let v = a[j + step];
                a[j] = u + v;
                a[j + step] = u - v;
            }
            i += step << 1;
        }
    }
    let inv = 1.0 / (size as f64);
    for x in &mut a {
        *x *= inv;
    }
    a
}

#[derive(Default, Clone)]
struct CircuitMetrics {
    w_le_1: f64,
    w_le_2: f64,
    w_le_3: f64,
    l1_norm: f64,
    parseval_err: f64,
    total_inf_f: f64,
    sum_inf_g: f64,
    inf_ratio: f64,
    corr_par: f64,
    corr_ip2: f64,
    max_fourier: f64,
    disc_corr: f64,
    disc_small_wt_lb: f64,
    sharp_sat_savings: f64,
    terminal_leaf_frac: f64,
    avg_freeze_depth: f64,
    sat_frac: f64,
    w1_avg: f64,
    w2_total: f64,
}

fn eval_single_circuit(n: usize, k: usize, weight_mode: usize, seed: u64) -> CircuitMetrics {
    let c = Thr2Circuit::generate(n, k, weight_mode, seed);
    let (f_tt, g_tts) = c.eval_truth_tables();
    let size = 1usize << n;

    // Exact #SAT from full truth table
    let exact_sat: u64 = f_tt.iter().filter(|&&v| v == 1).count() as u64;
    let (pruned_sat, terminal_leaves, _total_nodes, avg_freeze_depth) = c.eval_sharp_sat_pruning();
    assert_eq!(
        exact_sat, pruned_sat,
        "FATAL: #SAT pruning mismatch at n={} k={} mode={} seed={}",
        n, k, weight_mode, seed
    );

    // Exact FWHT of f
    let f_hat = fwht_normalized(&f_tt, n);
    let mut w_le_1 = 0.0;
    let mut w_le_2 = 0.0;
    let mut w_le_3 = 0.0;
    let mut l1_norm = 0.0;
    let mut parseval = 0.0;
    let mut total_inf_f = 0.0;
    let mut max_fourier = 0.0f64;

    for (mask, &coeff) in f_hat.iter().enumerate() {
        let deg = mask.count_ones() as usize;
        let sq = coeff * coeff;
        let ab = coeff.abs();
        parseval += sq;
        l1_norm += ab;
        total_inf_f += (deg as f64) * sq;
        if deg <= 1 {
            w_le_1 += sq;
        }
        if deg <= 2 {
            w_le_2 += sq;
        }
        if deg <= 3 {
            w_le_3 += sq;
        }
        if ab > max_fourier {
            max_fourier = ab;
        }
    }
    let parseval_err = (parseval - 1.0).abs();

    // Exact Parity correlation |f_hat([n])|
    let corr_par = f_hat[size - 1].abs();

    // Exact Inner Product IP_2 correlation (max over adjacent pairs & split-half pairs)
    let half = n / 2;
    let mut ip_adj_sum: i64 = 0;
    let mut ip_split_sum: i64 = 0;
    for mask in 0..size {
        let fv = f_tt[mask] as i64;
        // Adjacent pairs: (0,1), (2,3), ...
        let mut p_adj = 0u32;
        for m in 0..half {
            let b0 = (mask >> (2 * m)) & 1;
            let b1 = (mask >> (2 * m + 1)) & 1;
            p_adj ^= (b0 & b1) as u32;
        }
        ip_adj_sum += if p_adj == 0 { fv } else { -fv };

        // Split-half pairs: (0, half), (1, half+1), ...
        let mut p_spl = 0u32;
        for m in 0..half {
            let b0 = (mask >> m) & 1;
            let b1 = (mask >> (half + m)) & 1;
            p_spl ^= (b0 & b1) as u32;
        }
        ip_split_sum += if p_spl == 0 { fv } else { -fv };
    }
    let corr_ip2 = ((ip_adj_sum.abs().max(ip_split_sum.abs())) as f64) / (size as f64);

    // Exact Discriminator correlation max_j |E[f * g_j]| and sum_j I(g_j)
    let mut disc_corr = 0.0f64;
    let mut sum_inf_g = 0.0f64;
    for j in 0..k {
        let mut dot: i64 = 0;
        for mask in 0..size {
            dot += (f_tt[mask] as i64) * (g_tts[j][mask] as i64);
        }
        let c_j = (dot.abs() as f64) / (size as f64);
        if c_j > disc_corr {
            disc_corr = c_j;
        }
        // Exact total influence of bottom gate g_j via direct neighbor-flip count (O(n 2^n), fast!)
        let mut flips: u64 = 0;
        for i in 0..n {
            let bit = 1usize << i;
            for mask in 0..size {
                if (mask & bit) == 0 && g_tts[j][mask] != g_tts[j][mask | bit] {
                    flips += 2;
                }
            }
        }
        sum_inf_g += (flips as f64) / (size as f64);
    }

    let terminal_leaf_frac = (terminal_leaves as f64) / (size as f64);
    let sharp_sat_savings = 1.0 - terminal_leaf_frac;

    CircuitMetrics {
        w_le_1,
        w_le_2,
        w_le_3,
        l1_norm,
        parseval_err,
        total_inf_f,
        sum_inf_g,
        inf_ratio: if sum_inf_g > 1e-12 { total_inf_f / sum_inf_g } else { 0.0 },
        corr_par,
        corr_ip2,
        max_fourier,
        disc_corr,
        disc_small_wt_lb: 1.0 / (c.w2_total as f64),
        sharp_sat_savings,
        terminal_leaf_frac,
        avg_freeze_depth,
        sat_frac: (exact_sat as f64) / (size as f64),
        w1_avg: (c.w1_total as f64) / (k as f64),
        w2_total: c.w2_total as f64,
    }
}

fn eval_ensemble(n: usize, k: usize, weight_mode: usize, seed: u64, trials: usize) -> CircuitMetrics {
    let mut acc = CircuitMetrics::default();
    let t = trials.max(1);
    for tr in 0..t {
        let m = eval_single_circuit(n, k, weight_mode, seed.wrapping_add((tr as u64).wrapping_mul(10007)));
        acc.w_le_1 += m.w_le_1;
        acc.w_le_2 += m.w_le_2;
        acc.w_le_3 += m.w_le_3;
        acc.l1_norm += m.l1_norm;
        if m.parseval_err > acc.parseval_err {
            acc.parseval_err = m.parseval_err;
        }
        acc.total_inf_f += m.total_inf_f;
        acc.sum_inf_g += m.sum_inf_g;
        acc.inf_ratio += m.inf_ratio;
        acc.corr_par += m.corr_par;
        acc.corr_ip2 += m.corr_ip2;
        acc.max_fourier += m.max_fourier;
        acc.disc_corr += m.disc_corr;
        acc.disc_small_wt_lb += m.disc_small_wt_lb;
        acc.sharp_sat_savings += m.sharp_sat_savings;
        acc.terminal_leaf_frac += m.terminal_leaf_frac;
        acc.avg_freeze_depth += m.avg_freeze_depth;
        acc.sat_frac += m.sat_frac;
        acc.w1_avg += m.w1_avg;
        acc.w2_total += m.w2_total;
    }
    let inv = 1.0 / (t as f64);
    acc.w_le_1 *= inv;
    acc.w_le_2 *= inv;
    acc.w_le_3 *= inv;
    acc.l1_norm *= inv;
    acc.total_inf_f *= inv;
    acc.sum_inf_g *= inv;
    acc.inf_ratio *= inv;
    acc.corr_par *= inv;
    acc.corr_ip2 *= inv;
    acc.max_fourier *= inv;
    acc.disc_corr *= inv;
    acc.disc_small_wt_lb *= inv;
    acc.sharp_sat_savings *= inv;
    acc.terminal_leaf_frac *= inv;
    acc.avg_freeze_depth *= inv;
    acc.sat_frac *= inv;
    acc.w1_avg *= inv;
    acc.w2_total *= inv;
    acc
}

fn print_json_query(n: usize, k: usize, weight_mode: usize, seed: u64, trials: usize) {
    let m = eval_ensemble(n, k, weight_mode, seed, trials);
    println!(
        "{{\"n\":{},\"k\":{},\"weight_mode\":{},\"seed\":{},\"trials\":{},\"w_le_1\":{:.8},\"w_le_2\":{:.8},\"w_le_3\":{:.8},\"l1_norm\":{:.8},\"parseval_err\":{:.3e},\"total_inf_f\":{:.8},\"sum_inf_g\":{:.8},\"inf_ratio\":{:.8},\"corr_par\":{:.8},\"corr_ip2\":{:.8},\"max_fourier\":{:.8},\"disc_corr\":{:.8},\"disc_small_wt_lb\":{:.8e},\"sharp_sat_savings\":{:.8},\"terminal_leaf_frac\":{:.8},\"avg_freeze_depth\":{:.6},\"sat_frac\":{:.6},\"w1_avg\":{:.2},\"w2_total\":{:.2}}}",
        n, k, weight_mode, seed, trials,
        m.w_le_1, m.w_le_2, m.w_le_3, m.l1_norm, m.parseval_err,
        m.total_inf_f, m.sum_inf_g, m.inf_ratio,
        m.corr_par, m.corr_ip2, m.max_fourier,
        m.disc_corr, m.disc_small_wt_lb,
        m.sharp_sat_savings, m.terminal_leaf_frac, m.avg_freeze_depth,
        m.sat_frac, m.w1_avg, m.w2_total
    );
}

fn run_sweep() {
    println!("mode,n,k,W1_avg,W2_tot,W_le1,W_le2,W_le3,L1,Inf_f,SumInf_g,InfRatio,CorrPAR,CorrIP2,MaxFour,DiscCorr,DiscLB,SharpSATSav,AvgDepth,ParsevalErr");
    for &mode in &[0usize, 1, 2] {
        for &n in &[6usize, 8, 10, 12, 14] {
            for &k in &[2usize, 4, 6, 8, 10, 12, 14, 16] {
                let m = eval_ensemble(n, k, mode, 777, 5);
                println!(
                    "{},{},{},{:.1},{:.1},{:.6},{:.6},{:.6},{:.4},{:.4},{:.4},{:.5},{:.6},{:.6},{:.6},{:.6},{:.3e},{:.6},{:.3},{:.2e}",
                    mode, n, k, m.w1_avg, m.w2_total,
                    m.w_le_1, m.w_le_2, m.w_le_3, m.l1_norm,
                    m.total_inf_f, m.sum_inf_g, m.inf_ratio,
                    m.corr_par, m.corr_ip2, m.max_fourier,
                    m.disc_corr, m.disc_small_wt_lb,
                    m.sharp_sat_savings, m.avg_freeze_depth, m.parseval_err
                );
            }
        }
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 2 && args[1] == "--query-thr2" {
        let n: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(10).clamp(4, 14);
        let k: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(8).clamp(2, 16);
        let mode: usize = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(1).min(2);
        let seed: u64 = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(777);
        let trials: usize = args.get(6).and_then(|s| s.parse().ok()).unwrap_or(5).clamp(1, 20);
        print_json_query(n, k, mode, seed, trials);
    } else {
        run_sweep();
    }
}
