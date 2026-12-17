// Round 2 Exact Regular/Balanced MAJ o MAJ (#SAT, Random-Restriction, PTF & Comm-Rank) Oracle
// Front #2 of P vs NP (NEXP not in TC^0 / THR o THR) — Ground-Truth Evaluator for Holiday (:8799)
//
// Targets the TRUE hard bottleneck identified in Round 1: regular/balanced-weight MAJ o MAJ
// circuits (w_{j,i} in {-1,+1}, adversarial expander-like low-correlation rows, v_j in {-1,+1})
// with superlinear gate counts k = n, 1.5n, 2n, 3n (and k = 4..32) on n = 8, 10, 12, 14.
//
// Exact metrics computed (with runtime assertions verifying pruned #SAT == exact brute-force #SAT):
//   1. Naive sequential #SAT restriction-tree savings (1 - L_naive / 2^n)
//   2. Margin-pressure guided dynamic branching (ordering only, no collapse)
//   3. Margin-pressure guided dynamic branching + exact <=2-gate O(r^2) DP collapse (dyn_full_savings)
//   4. Random-restriction shrinkage (r = n/2): avg live-gate fraction k_live/k, circuit-frozen frac,
//      and post-restriction l2 error err_d(f|_rho) for d = 2, 3, 4
//   5. Exact l2 polynomial approx error err_d(f) = 1 - W_{<=d}(f) for d = 1, 2, 3, 4
//   6. Exact PTF sign-approximation error Pr[sgn(f^{<=d}(x)) != f(x)] for d = 2, 3
//   7. Exact communication matrix rank rk_{F_65521}(M_f) on 2^{n/2} x 2^{n/2} split (vs IP_2 full rank 2^{n/2})
//   8. Exact correlations with PAR_n and IP_2
//
// CLI:
//   ./tc0_r2_regular_maj2_oracle --sweep
//   ./tc0_r2_regular_maj2_oracle --query-r2 <n> <k> [seed=777] [trials=5]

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

struct Pascal {
    c: [[u64; 20]; 20],
}

impl Pascal {
    fn new() -> Self {
        let mut c = [[0u64; 20]; 20];
        for n in 0..20 {
            c[n][0] = 1;
            for k in 1..=n {
                c[n][k] = c[n - 1][k - 1] + c[n - 1][k];
            }
        }
        Self { c }
    }
}

struct RegularMaj2 {
    n: usize,
    k: usize,
    // Doubled weights w[j][i] in {-2, +2}, odd thresholds theta[j] in {-1, +1} -> strictly tie-free!
    w: Vec<Vec<i64>>,
    // Bitmask of positive weights per gate (for O(1) popcount in <=2-gate DP collapse!)
    pos_mask: Vec<u32>,
    theta: Vec<i64>,
    v: Vec<i64>,
    top_theta: i64,
}

impl RegularMaj2 {
    /// Generates an adversarial expander-like balanced MAJ o MAJ circuit:
    /// each bottom row has exact zero sum (equal +1 and -1 entries for even n),
    /// selected as the lowest max-inner-product candidate among 8 balanced draws
    /// against previously chosen gates (maximizing linear independence / critical index).
    fn generate(n: usize, k: usize, seed: u64) -> Self {
        let mix = seed
            .wrapping_mul(0x517cc1b727220a95)
            ^ ((n as u64) << 32)
            ^ ((k as u64) << 16)
            ^ 0x243f6a8885a308d3;
        let mut rng = SplitMix64::new(mix);

        let mut raw_rows: Vec<Vec<i64>> = Vec::with_capacity(k);
        let mut w = Vec::with_capacity(k);
        let mut pos_mask = Vec::with_capacity(k);
        let mut theta = Vec::with_capacity(k);

        let half = n / 2;
        for _j in 0..k {
            let mut best_row: Vec<i64> = Vec::new();
            let mut best_score = i64::MAX;
            for _cand in 0..8 {
                let mut row = vec![-1i64; n];
                for i in 0..half {
                    row[i] = 1;
                }
                if n % 2 == 1 && (rng.next_u64() & 1) == 0 {
                    row[half] = 1;
                }
                for i in (1..n).rev() {
                    let r = rng.next_usize(i + 1);
                    row.swap(i, r);
                }
                // Expander-like dispersion: minimize max |<row, prev>| + sum <row, prev>^2
                let mut max_dot = 0i64;
                let mut sq_dot = 0i64;
                for prev in &raw_rows {
                    let mut d = 0i64;
                    for i in 0..n {
                        d += row[i] * prev[i];
                    }
                    let ad = d.abs();
                    if ad > max_dot {
                        max_dot = ad;
                    }
                    sq_dot += d * d;
                }
                let score = max_dot * 1000 + sq_dot;
                if score < best_score {
                    best_score = score;
                    best_row = row;
                }
            }
            let mut pm = 0u32;
            let mut wrow = vec![0i64; n];
            for i in 0..n {
                wrow[i] = 2 * best_row[i];
                if best_row[i] > 0 {
                    pm |= 1u32 << i;
                }
            }
            raw_rows.push(best_row);
            w.push(wrow);
            pos_mask.push(pm);
            // Strictly balanced odd threshold: +1 or -1 (mean ~0, maximum sensitivity!)
            theta.push(if (rng.next_u64() & 1) == 0 { 1 } else { -1 });
        }

        // Balanced top weights v_j in {-2, +2} (exact half +2, half -2)
        let mut v = vec![-2i64; k];
        for j in 0..(k / 2) {
            v[j] = 2;
        }
        if k % 2 == 1 {
            v[k / 2] = 2 * rng.next_sign();
        }
        for j in (1..k).rev() {
            let r = rng.next_usize(j + 1);
            v.swap(j, r);
        }
        let top_theta = 1i64;

        Self {
            n,
            k,
            w,
            pos_mask,
            theta,
            v,
            top_theta,
        }
    }

    fn eval_truth_table(&self) -> Vec<i8> {
        let size = 1usize << self.n;
        let mut f_tt = vec![0i8; size];
        fn dfs(c: &RegularMaj2, depth: usize, mask: usize, psums: &mut [i64], f_tt: &mut [i8]) {
            if depth == c.n {
                let mut top_sum = 0i64;
                for j in 0..c.k {
                    top_sum += if psums[j] >= c.theta[j] { c.v[j] } else { -c.v[j] };
                }
                f_tt[mask] = if top_sum >= c.top_theta { 1 } else { -1 };
                return;
            }
            for j in 0..c.k {
                psums[j] += c.w[j][depth];
            }
            dfs(c, depth + 1, mask, psums, f_tt);
            for j in 0..c.k {
                psums[j] -= 2 * c.w[j][depth];
            }
            dfs(c, depth + 1, mask | (1usize << depth), psums, f_tt);
            for j in 0..c.k {
                psums[j] += c.w[j][depth];
            }
        }
        let mut psums = vec![0i64; self.k];
        dfs(self, 0, 0, &mut psums, &mut f_tt);
        f_tt
    }

    /// (a) Baseline: naive sequential variable ordering, pruning only on top-gate freeze.
    fn sharp_sat_naive(&self) -> (u64, u64) {
        fn dfs(c: &RegularMaj2, depth: usize, psums: &mut [i64], leaves: &mut u64) -> u64 {
            let rem = 2 * ((c.n - depth) as i64);
            let mut top_forced = 0i64;
            let mut top_rem = 0i64;
            for j in 0..c.k {
                if psums[j] - rem >= c.theta[j] {
                    top_forced += c.v[j];
                } else if psums[j] + rem < c.theta[j] {
                    top_forced -= c.v[j];
                } else {
                    top_rem += c.v[j].abs();
                }
            }
            if top_forced - top_rem >= c.top_theta {
                *leaves += 1;
                return 1u64 << (c.n - depth);
            }
            if top_forced + top_rem < c.top_theta {
                *leaves += 1;
                return 0;
            }
            for j in 0..c.k {
                psums[j] += c.w[j][depth];
            }
            let c0 = dfs(c, depth + 1, psums, leaves);
            for j in 0..c.k {
                psums[j] -= 2 * c.w[j][depth];
            }
            let c1 = dfs(c, depth + 1, psums, leaves);
            for j in 0..c.k {
                psums[j] += c.w[j][depth];
            }
            c0 + c1
        }
        let mut psums = vec![0i64; self.k];
        let mut leaves = 0u64;
        let sat = dfs(self, 0, &mut psums, &mut leaves);
        (sat, leaves)
    }

    /// (b) Variance/Margin-Pressure Guided Dynamic Variable Ordering,
    ///     with optional exact <=2-gate O(r^2) DP collapse!
    fn sharp_sat_dynamic(&self, enable_collapse: bool, pascal: &Pascal) -> (u64, u64) {
        fn dfs(
            c: &RegularMaj2,
            unfixed: u32,
            psums: &mut [i64],
            enable_collapse: bool,
            pascal: &Pascal,
            leaves: &mut u64,
        ) -> u64 {
            let r = unfixed.count_ones() as usize;
            let rem = 2 * (r as i64);
            let mut top_forced = 0i64;
            let mut top_rem = 0i64;
            let mut live_idx = [0usize; 64];
            let mut live_cnt = 0usize;

            for j in 0..c.k {
                if psums[j] - rem >= c.theta[j] {
                    top_forced += c.v[j];
                } else if psums[j] + rem < c.theta[j] {
                    top_forced -= c.v[j];
                } else {
                    top_rem += c.v[j].abs();
                    live_idx[live_cnt] = j;
                    live_cnt += 1;
                }
            }

            if top_forced - top_rem >= c.top_theta {
                *leaves += 1;
                return 1u64 << r;
            }
            if top_forced + top_rem < c.top_theta {
                *leaves += 1;
                return 0;
            }

            // Exact O(1) 1-gate collapse & O(r^2) 2-gate DP collapse
            if enable_collapse && live_cnt == 1 {
                let j0 = live_idx[0];
                let mut sat = 0u64;
                for t in 0..=r {
                    // t of the r unfixed vars contribute +2, (r - t) contribute -2
                    let s = psums[j0] + 2 * (2 * (t as i64) - (r as i64));
                    let g0 = if s >= c.theta[j0] { c.v[j0] } else { -c.v[j0] };
                    if top_forced + g0 >= c.top_theta {
                        sat += pascal.c[r][t];
                    }
                }
                *leaves += 1;
                return sat;
            }
            if enable_collapse && live_cnt == 2 {
                let j0 = live_idx[0];
                let j1 = live_idx[1];
                // Partition unfixed variables into agree (w0 == w1) vs disagree (w0 == -w1)
                let same_mask = !(c.pos_mask[j0] ^ c.pos_mask[j1]) & unfixed;
                let a = same_mask.count_ones() as usize;
                let b = r - a;
                let mut sat = 0u64;
                for ta in 0..=a {
                    let da = 2 * (2 * (ta as i64) - (a as i64));
                    let ca = pascal.c[a][ta];
                    for tb in 0..=b {
                        let db = 2 * (2 * (tb as i64) - (b as i64));
                        let s0 = psums[j0] + da + db;
                        let s1 = psums[j1] + da - db;
                        let g0 = if s0 >= c.theta[j0] { c.v[j0] } else { -c.v[j0] };
                        let g1 = if s1 >= c.theta[j1] { c.v[j1] } else { -c.v[j1] };
                        if top_forced + g0 + g1 >= c.top_theta {
                            sat += ca * pascal.c[b][tb];
                        }
                    }
                }
                *leaves += 1;
                return sat;
            }

            // Margin-pressure + coherent top-gate alignment variable selection
            // Pick unfixed variable i maximizing:
            //   immediate-freeze pressure + coherent |sum_{live j} v_j * w_{j,i} / (1 + slack_j)|
            let mut best_var = unfixed.trailing_zeros() as usize;
            let mut best_score = -1.0f64;
            let rem_next = rem - 2;
            let mut m = unfixed;
            while m != 0 {
                let i = m.trailing_zeros() as usize;
                m &= m - 1;
                let mut freeze_bonus = 0.0f64;
                let mut coherent_top = 0.0f64;
                let mut margin_push_pos = 0.0f64;
                let mut margin_push_neg = 0.0f64;
                for idx in 0..live_cnt {
                    let j = live_idx[idx];
                    let pj = psums[j];
                    let tj = c.theta[j];
                    let wji = c.w[j][i];
                    let slack = (rem - (pj - tj).abs()).max(0) as f64;
                    let inv_slack = 1.0 / (1.0 + 0.5 * slack);

                    let p_pos = pj + wji;
                    let p_neg = pj - wji;
                    if p_pos - rem_next >= tj || p_pos + rem_next < tj {
                        freeze_bonus += 2.0 * inv_slack;
                    }
                    if p_neg - rem_next >= tj || p_neg + rem_next < tj {
                        freeze_bonus += 2.0 * inv_slack;
                    }
                    coherent_top += (c.v[j] as f64) * (wji as f64) * inv_slack;
                    // Check how much |p - theta| increases in each branch
                    let cur_dist = (pj - tj).abs() as f64;
                    margin_push_pos += ((p_pos - tj).abs() as f64 - cur_dist) * inv_slack;
                    margin_push_neg += ((p_neg - tj).abs() as f64 - cur_dist) * inv_slack;
                }
                let score = freeze_bonus
                    + 0.35 * coherent_top.abs()
                    + 0.15 * (margin_push_pos.abs() + margin_push_neg.abs());
                if score > best_score {
                    best_score = score;
                    best_var = i;
                }
            }

            let next_unfixed = unfixed & !(1u32 << best_var);
            for j in 0..c.k {
                psums[j] += c.w[j][best_var];
            }
            let c0 = dfs(c, next_unfixed, psums, enable_collapse, pascal, leaves);
            for j in 0..c.k {
                psums[j] -= 2 * c.w[j][best_var];
            }
            let c1 = dfs(c, next_unfixed, psums, enable_collapse, pascal, leaves);
            for j in 0..c.k {
                psums[j] += c.w[j][best_var];
            }
            c0 + c1
        }

        let mut psums = vec![0i64; self.k];
        let mut leaves = 0u64;
        let full_mask = (1u32 << self.n) - 1;
        let sat = dfs(self, full_mask, &mut psums, enable_collapse, pascal, &mut leaves);
        (sat, leaves)
    }

    /// (c) Random-restriction shrinkage at r fixed variables:
    /// returns (avg_live_gate_frac, circuit_frozen_frac, err_le2_post, err_le3_post, err_le4_post).
    fn eval_random_restrictions(&self, r_fix: usize, samples: usize, seed: u64) -> (f64, f64, f64, f64, f64) {
        let mut rng = SplitMix64::new(seed ^ 0xabcdef1234567890);
        let rem_vars = self.n - r_fix;
        let rem_bound = 2 * (rem_vars as i64);
        let sub_size = 1usize << rem_vars;

        let mut live_frac_sum = 0.0;
        let mut frozen_cnt = 0usize;
        let mut err2_sum = 0.0;
        let mut err3_sum = 0.0;
        let mut err4_sum = 0.0;

        for _s in 0..samples {
            let mut perm: Vec<usize> = (0..self.n).collect();
            for i in (1..self.n).rev() {
                let idx = rng.next_usize(i + 1);
                perm.swap(i, idx);
            }
            let fixed = &perm[0..r_fix];
            let free = &perm[r_fix..self.n];

            let mut base_psums = vec![0i64; self.k];
            for &v_i in fixed {
                let x_i = rng.next_sign();
                for j in 0..self.k {
                    base_psums[j] += self.w[j][v_i] * x_i;
                }
            }

            let mut live_gates = 0usize;
            let mut top_forced = 0i64;
            let mut top_rem = 0i64;
            for j in 0..self.k {
                if base_psums[j] - rem_bound >= self.theta[j] {
                    top_forced += self.v[j];
                } else if base_psums[j] + rem_bound < self.theta[j] {
                    top_forced -= self.v[j];
                } else {
                    live_gates += 1;
                    top_rem += self.v[j].abs();
                }
            }
            live_frac_sum += (live_gates as f64) / (self.k as f64);

            let top_is_frozen = (top_forced - top_rem >= self.top_theta)
                || (top_forced + top_rem < self.top_theta);
            if top_is_frozen {
                frozen_cnt += 1;
                // Constant function has 0 error for all d >= 0!
                continue;
            }

            // Evaluate restricted truth table on the remaining rem_vars free variables
            let mut sub_tt = vec![0i8; sub_size];
            for mask in 0..sub_size {
                let mut top_sum = 0i64;
                for j in 0..self.k {
                    let mut p = base_psums[j];
                    for (bit_pos, &v_i) in free.iter().enumerate() {
                        let x_i = if ((mask >> bit_pos) & 1) == 0 { 1 } else { -1 };
                        p += self.w[j][v_i] * x_i;
                    }
                    top_sum += if p >= self.theta[j] { self.v[j] } else { -self.v[j] };
                }
                sub_tt[mask] = if top_sum >= self.top_theta { 1 } else { -1 };
            }
            let fhat = fwht_normalized(&sub_tt, rem_vars);
            let mut w2 = 0.0;
            let mut w3 = 0.0;
            let mut w4 = 0.0;
            for (mask, &c) in fhat.iter().enumerate() {
                let deg = mask.count_ones() as usize;
                let sq = c * c;
                if deg <= 2 { w2 += sq; }
                if deg <= 3 { w3 += sq; }
                if deg <= 4 { w4 += sq; }
            }
            err2_sum += (1.0 - w2).max(0.0);
            err3_sum += (1.0 - w3).max(0.0);
            err4_sum += (1.0 - w4).max(0.0);
        }

        let inv = 1.0 / (samples as f64);
        (
            live_frac_sum * inv,
            (frozen_cnt as f64) * inv,
            err2_sum * inv,
            err3_sum * inv,
            err4_sum * inv,
        )
    }
}

fn fwht_inplace(a: &mut [f64], n: usize) {
    let size = 1usize << n;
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
}

fn fwht_normalized(tt: &[i8], n: usize) -> Vec<f64> {
    let size = 1usize << n;
    let mut a: Vec<f64> = tt.iter().map(|&v| v as f64).collect();
    fwht_inplace(&mut a, n);
    let inv = 1.0 / (size as f64);
    for x in &mut a {
        *x *= inv;
    }
    a
}

/// Exact PTF sign-approximation disagreement Pr[sgn(f^{<=d}(x)) != f(x)] via inverse FWHT.
fn ptf_trunc_disagreement(tt: &[i8], f_hat: &[f64], n: usize, max_deg: usize) -> f64 {
    let size = 1usize << n;
    let mut poly: Vec<f64> = f_hat
        .iter()
        .enumerate()
        .map(|(mask, &c)| if (mask.count_ones() as usize) <= max_deg { c } else { 0.0 })
        .collect();
    // Inverse FWHT (unnormalized, since f(x) = sum_S f_hat(S) chi_S(x))
    fwht_inplace(&mut poly, n);
    let mut disagree = 0usize;
    for mask in 0..size {
        let pred: i8 = if poly[mask] >= 0.0 { 1 } else { -1 };
        if pred != tt[mask] {
            disagree += 1;
        }
    }
    (disagree as f64) / (size as f64)
}

/// Exact communication matrix rank over F_65521 for M_f(x_L, x_R) of size 2^{n/2} x 2^{n/2}.
fn comm_rank_mod_p(tt: &[i8], n: usize) -> usize {
    const P: i64 = 65521;
    fn mod_inv(mut a: i64) -> i64 {
        let mut e = P - 2;
        let mut res = 1i64;
        a = a.rem_euclid(P);
        while e > 0 {
            if (e & 1) == 1 {
                res = (res * a) % P;
            }
            a = (a * a) % P;
            e >>= 1;
        }
        res
    }

    let half = n / 2;
    let rows = 1usize << half;
    let cols = 1usize << (n - half);
    let mut mat = vec![vec![0i64; cols]; rows];
    let col_mask = cols - 1;
    for mask in 0..(1usize << n) {
        let r = mask >> (n - half);
        let c = mask & col_mask;
        mat[r][c] = if tt[mask] == 1 { 1 } else { P - 1 };
    }

    let mut rank = 0usize;
    for col in 0..cols {
        if rank == rows {
            break;
        }
        let mut piv = None;
        for r in rank..rows {
            if mat[r][col] != 0 {
                piv = Some(r);
                break;
            }
        }
        let p = match piv {
            Some(r) => r,
            None => continue,
        };
        mat.swap(rank, p);
        let inv = mod_inv(mat[rank][col]);
        for c in col..cols {
            mat[rank][c] = (mat[rank][c] * inv) % P;
        }
        for r in (rank + 1)..rows {
            let f = mat[r][col];
            if f != 0 {
                for c in col..cols {
                    let v = mat[r][c] - (f * mat[rank][c]) % P;
                    mat[r][c] = if v < 0 { v + P } else { v };
                }
            }
        }
        rank += 1;
    }
    rank
}

#[derive(Default, Clone)]
struct R2Metrics {
    naive_savings: f64,
    dyn_order_savings: f64,
    dyn_full_savings: f64,
    leaf_speedup_ratio: f64,
    rr_live_gate_frac: f64,
    rr_frozen_frac: f64,
    rr_err2: f64,
    rr_err3: f64,
    rr_err4: f64,
    err1: f64,
    err2: f64,
    err3: f64,
    err4: f64,
    ptf_err2: f64,
    ptf_err3: f64,
    l1_norm: f64,
    total_inf: f64,
    corr_par: f64,
    corr_ip2: f64,
    comm_rank: f64,
    comm_rank_ratio: f64,
    ip2_err3: f64,
    ip2_comm_rank: f64,
}

fn eval_single_r2(n: usize, k: usize, seed: u64, pascal: &Pascal) -> R2Metrics {
    let c = RegularMaj2::generate(n, k, seed);
    let tt = c.eval_truth_table();
    let size = 1usize << n;
    let exact_sat: u64 = tt.iter().filter(|&&v| v == 1).count() as u64;

    let (sat_naive, leaves_naive) = c.sharp_sat_naive();
    let (sat_order, leaves_order) = c.sharp_sat_dynamic(false, pascal);
    let (sat_full, leaves_full) = c.sharp_sat_dynamic(true, pascal);

    assert_eq!(exact_sat, sat_naive, "Naive #SAT mismatch n={} k={}", n, k);
    assert_eq!(exact_sat, sat_order, "DynOrder #SAT mismatch n={} k={}", n, k);
    assert_eq!(exact_sat, sat_full, "DynFull #SAT mismatch n={} k={}", n, k);

    let f_hat = fwht_normalized(&tt, n);
    let mut w1 = 0.0;
    let mut w2 = 0.0;
    let mut w3 = 0.0;
    let mut w4 = 0.0;
    let mut l1_norm = 0.0;
    let mut total_inf = 0.0;
    for (mask, &coeff) in f_hat.iter().enumerate() {
        let deg = mask.count_ones() as usize;
        let sq = coeff * coeff;
        l1_norm += coeff.abs();
        total_inf += (deg as f64) * sq;
        if deg <= 1 { w1 += sq; }
        if deg <= 2 { w2 += sq; }
        if deg <= 3 { w3 += sq; }
        if deg <= 4 { w4 += sq; }
    }

    let ptf_err2 = ptf_trunc_disagreement(&tt, &f_hat, n, 2);
    let ptf_err3 = ptf_trunc_disagreement(&tt, &f_hat, n, 3);
    let corr_par = f_hat[size - 1].abs();

    // Exact IP_2 truth table (split-half pairs (i, i + n/2)) and correlation
    let half = n / 2;
    let mut ip_dot: i64 = 0;
    for mask in 0..size {
        let mut p = 0u32;
        for m in 0..half {
            p ^= (((mask >> m) & 1) & ((mask >> (half + m)) & 1)) as u32;
        }
        ip_dot += if p == 0 { tt[mask] as i64 } else { -(tt[mask] as i64) };
    }
    let corr_ip2 = (ip_dot.abs() as f64) / (size as f64);

    // Exact IP_2 theoretical W_{<=3} = (C(n,0)+C(n,1)+C(n,2)+C(n,3)) / 2^n, full rank = 2^{n/2}
    let ip2_w3 = ((pascal.c[n][0] + pascal.c[n][1] + pascal.c[n][2] + pascal.c[n][3]) as f64) / (size as f64);
    let ip2_err3 = (1.0 - ip2_w3).max(0.0);
    let ip2_comm_rank = (1usize << half) as f64;

    let comm_rank = comm_rank_mod_p(&tt, n) as f64;
    let comm_rank_ratio = comm_rank / ip2_comm_rank;

    let (rr_live, rr_froz, rr_e2, rr_e3, rr_e4) = c.eval_random_restrictions(half, 32, seed);

    let size_f = size as f64;
    R2Metrics {
        naive_savings: 1.0 - (leaves_naive as f64) / size_f,
        dyn_order_savings: 1.0 - (leaves_order as f64) / size_f,
        dyn_full_savings: 1.0 - (leaves_full as f64) / size_f,
        leaf_speedup_ratio: (leaves_naive as f64) / (leaves_full.max(1) as f64),
        rr_live_gate_frac: rr_live,
        rr_frozen_frac: rr_froz,
        rr_err2: rr_e2,
        rr_err3: rr_e3,
        rr_err4: rr_e4,
        err1: (1.0 - w1).max(0.0),
        err2: (1.0 - w2).max(0.0),
        err3: (1.0 - w3).max(0.0),
        err4: (1.0 - w4).max(0.0),
        ptf_err2,
        ptf_err3,
        l1_norm,
        total_inf,
        corr_par,
        corr_ip2,
        comm_rank,
        comm_rank_ratio,
        ip2_err3,
        ip2_comm_rank,
    }
}

fn eval_ensemble_r2(n: usize, k: usize, seed: u64, trials: usize) -> R2Metrics {
    let pascal = Pascal::new();
    let t = trials.max(1);
    let mut acc = R2Metrics::default();
    for tr in 0..t {
        let m = eval_single_r2(n, k, seed.wrapping_add((tr as u64).wrapping_mul(10007)), &pascal);
        acc.naive_savings += m.naive_savings;
        acc.dyn_order_savings += m.dyn_order_savings;
        acc.dyn_full_savings += m.dyn_full_savings;
        acc.leaf_speedup_ratio += m.leaf_speedup_ratio;
        acc.rr_live_gate_frac += m.rr_live_gate_frac;
        acc.rr_frozen_frac += m.rr_frozen_frac;
        acc.rr_err2 += m.rr_err2;
        acc.rr_err3 += m.rr_err3;
        acc.rr_err4 += m.rr_err4;
        acc.err1 += m.err1;
        acc.err2 += m.err2;
        acc.err3 += m.err3;
        acc.err4 += m.err4;
        acc.ptf_err2 += m.ptf_err2;
        acc.ptf_err3 += m.ptf_err3;
        acc.l1_norm += m.l1_norm;
        acc.total_inf += m.total_inf;
        acc.corr_par += m.corr_par;
        acc.corr_ip2 += m.corr_ip2;
        acc.comm_rank += m.comm_rank;
        acc.comm_rank_ratio += m.comm_rank_ratio;
        acc.ip2_err3 = m.ip2_err3;
        acc.ip2_comm_rank = m.ip2_comm_rank;
    }
    let inv = 1.0 / (t as f64);
    acc.naive_savings *= inv;
    acc.dyn_order_savings *= inv;
    acc.dyn_full_savings *= inv;
    acc.leaf_speedup_ratio *= inv;
    acc.rr_live_gate_frac *= inv;
    acc.rr_frozen_frac *= inv;
    acc.rr_err2 *= inv;
    acc.rr_err3 *= inv;
    acc.rr_err4 *= inv;
    acc.err1 *= inv;
    acc.err2 *= inv;
    acc.err3 *= inv;
    acc.err4 *= inv;
    acc.ptf_err2 *= inv;
    acc.ptf_err3 *= inv;
    acc.l1_norm *= inv;
    acc.total_inf *= inv;
    acc.corr_par *= inv;
    acc.corr_ip2 *= inv;
    acc.comm_rank *= inv;
    acc.comm_rank_ratio *= inv;
    acc
}

fn print_json_query(n: usize, k: usize, seed: u64, trials: usize) {
    let m = eval_ensemble_r2(n, k, seed, trials);
    println!(
        "{{\"n\":{},\"k\":{},\"seed\":{},\"trials\":{},\"naive_savings\":{:.8},\"dyn_order_savings\":{:.8},\"dyn_full_savings\":{:.8},\"leaf_speedup_ratio\":{:.4},\"rr_live_gate_frac\":{:.6},\"rr_frozen_frac\":{:.6},\"rr_err2\":{:.6},\"rr_err3\":{:.6},\"rr_err4\":{:.6},\"err1\":{:.6},\"err2\":{:.6},\"err3\":{:.6},\"err4\":{:.6},\"ptf_err2\":{:.6},\"ptf_err3\":{:.6},\"l1_norm\":{:.4},\"total_inf\":{:.6},\"corr_par\":{:.6},\"corr_ip2\":{:.6},\"comm_rank\":{:.2},\"comm_rank_ratio\":{:.6},\"ip2_err3\":{:.6},\"ip2_comm_rank\":{:.1}}}",
        n, k, seed, trials,
        m.naive_savings, m.dyn_order_savings, m.dyn_full_savings, m.leaf_speedup_ratio,
        m.rr_live_gate_frac, m.rr_frozen_frac, m.rr_err2, m.rr_err3, m.rr_err4,
        m.err1, m.err2, m.err3, m.err4, m.ptf_err2, m.ptf_err3,
        m.l1_norm, m.total_inf, m.corr_par, m.corr_ip2,
        m.comm_rank, m.comm_rank_ratio, m.ip2_err3, m.ip2_comm_rank
    );
}

fn run_sweep() {
    println!("n,k,k_over_n,NaiveSav,DynOrdSav,DynFullSav,LeafSpeedup,RRLiveFrac,RRFrozFrac,RRErr2,RRErr3,Err1,Err2,Err3,Err4,PTFErr2,PTFErr3,L1,Inf,CorrPAR,CorrIP2,CommRank,RankRatio,IP2Err3");
    for &n in &[8usize, 10, 12, 14] {
        let mut ks = vec![4usize, n / 2, n, (3 * n) / 2, 2 * n, 3 * n];
        if n <= 12 {
            ks.push(32);
        }
        ks.sort_unstable();
        ks.dedup();
        for &k in &ks {
            let k_clamped = k.min(42);
            let m = eval_ensemble_r2(n, k_clamped, 777, 5);
            println!(
                "{},{},{:.2},{:.6},{:.6},{:.6},{:.3},{:.5},{:.5},{:.5},{:.5},{:.5},{:.5},{:.5},{:.5},{:.5},{:.5},{:.2},{:.4},{:.6},{:.6},{:.1},{:.5},{:.5}",
                n, k_clamped, (k_clamped as f64) / (n as f64),
                m.naive_savings, m.dyn_order_savings, m.dyn_full_savings, m.leaf_speedup_ratio,
                m.rr_live_gate_frac, m.rr_frozen_frac, m.rr_err2, m.rr_err3,
                m.err1, m.err2, m.err3, m.err4, m.ptf_err2, m.ptf_err3,
                m.l1_norm, m.total_inf, m.corr_par, m.corr_ip2,
                m.comm_rank, m.comm_rank_ratio, m.ip2_err3
            );
        }
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 2 && args[1] == "--query-r2" {
        let n: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(10).clamp(6, 14);
        let k: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(12).clamp(2, 42);
        let seed: u64 = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(777);
        let trials: usize = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(5).clamp(1, 20);
        print_json_query(n, k, seed, trials);
    } else {
        run_sweep();
    }
}
