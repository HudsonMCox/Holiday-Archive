// Round 6 Exact Servedio Critical-Index + Laplace-Newman Closure & Depth-3 TC^0_3 Probe Oracle
// Front #2 of P vs NP (NEXP not in TC^0) — Ground-Truth Evaluator for Dedicated Holiday (:8822)
//
// Part A (mode = servedio): Worst-Case 2^n Carry-Chain + GHR Hybrid THR o THR (dynamic range [2^{-n}, 1])
//   - Raw Laplace-Newman (L=5) WITHOUT Servedio preprocessing (exposes 2^{-n} dynamic-range failure!)
//   - Actual end-to-end Servedio Critical-Index Head-Branching (regularity threshold eps_reg = 0.52)
//     + Laplace-Newman Rank-1 Leaf Batcher (L=5) on every regular leaf, with exact leaf Jacobi-SVD
//     ranks and total effective work = sum_leaf (1_frozen + 1_live * 2 * R_svd * 2^{ceil(m_rem/2)}) vs 2^n!
//
// Part B (mode = depth3): First Exact Probe of Depth-3 MAJ o MAJ o MAJ (TC^0_3!)
//   - Layer widths (k1, k2, 1) with k1 in {n, 1.5n, 2n}, k2 in {4, n/2, n} on n in {8, 10, 12, 14}
//   - Exact Err3 (FWHT), exact F_65521 comm-rank, AND head-to-head comparison of:
//       (i)  2-stage Sine-Composed Laplace-Newman (L1=4, L2=4) CAPP error + SVD ranks (L1, L2, L3)
//       (ii) Hybrid Poly-Middle (Layer-1 Laplace-Newman L1=4 -> Layer-2 smooth deg-3 poly -> Layer-3 Q3)
//            CAPP error + SVD ranks (testing whether poly-middle avoids Jacobi-Anger phase blowup!)
//
// CLI:
//   ./tc0_r6_servedio_depth3_oracle --sweep
//   ./tc0_r6_servedio_depth3_oracle --query-r6 <n> <k> [mode=servedio|depth3] [seed=777] [trials=3]

use std::env;
use std::f64::consts::PI;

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

fn solve_linear_system(mut a: Vec<Vec<f64>>, mut b: Vec<f64>) -> Vec<f64> {
    let n = b.len();
    for col in 0..n {
        let mut piv = col;
        let mut max_v = a[col][col].abs();
        for r in (col + 1)..n {
            if a[r][col].abs() > max_v {
                max_v = a[r][col].abs();
                piv = r;
            }
        }
        a.swap(col, piv);
        b.swap(col, piv);
        let diag = a[col][col];
        if diag.abs() < 1e-15 { continue; }
        for r in (col + 1)..n {
            let f = a[r][col] / diag;
            for c in col..n { a[r][c] -= f * a[col][c]; }
            b[r] -= f * b[col];
        }
    }
    let mut x = vec![0.0f64; n];
    for i in (0..n).rev() {
        let mut s = b[i];
        for c in (i + 1)..n { s -= a[i][c] * x[c]; }
        x[i] = if a[i][i].abs() > 1e-15 { s / a[i][i] } else { 0.0 };
    }
    x
}

fn laplace_newman_coeffs(l_nodes: usize, delta: f64) -> Vec<(f64, f64)> {
    let l = l_nodes.max(2);
    let t_lo = 2.05f64;
    let t_hi = (0.78 * PI / delta).min(2.6 * PI * (l as f64) + 8.0);
    let mut freqs = Vec::with_capacity(l);
    for idx in 0..l {
        let frac = (idx as f64) / ((l - 1) as f64);
        freqs.push(t_lo * (t_hi / t_lo).powf(frac.powf(1.05)));
    }
    let m_grid = 250usize;
    let u_min = delta.max(1e-4);
    let u_max = 0.98f64;
    let mut ata = vec![vec![0.0f64; l]; l];
    let mut atb = vec![0.0f64; l];
    for g in 0..m_grid {
        let s = (g as f64) / ((m_grid - 1) as f64);
        let u = u_min * (u_max / u_min).powf(s);
        let wt = 1.0 + 1.5 * (-4.0 * u).exp();
        let mut phi = vec![0.0f64; l];
        for i in 0..l { phi[i] = (freqs[i] * u).sin(); }
        for i in 0..l {
            atb[i] += wt * phi[i];
            for j in 0..l { ata[i][j] += wt * phi[i] * phi[j]; }
        }
    }
    for i in 0..l { ata[i][i] += 1e-3 * (m_grid as f64) * 1e-2; }
    let w = solve_linear_system(ata, atb);
    w.into_iter().zip(freqs.into_iter()).collect()
}

fn eval_ln_sign(u: f64, coeffs: &[(f64, f64)]) -> f64 {
    let mut s = 0.0;
    for &(w, f) in coeffs { s += w * (f * u).sin(); }
    s
}

fn poly_deg3_smooth(z: f64) -> f64 {
    0.92 * z - 0.075 * z * z * z
}

/// Exact SVD epsilon-rank and 99%-energy rank for rectangular rows x cols matrix (using smaller dim Gram).
fn exact_svd_ranks_rect(mat: &[f64], rows: usize, cols: usize, eps_rel: f64) -> (usize, usize) {
    if rows == 0 || cols == 0 {
        return (0, 0);
    }
    let (m, gram) = if cols <= rows {
        let mut g = vec![0.0f64; cols * cols];
        for r in 0..rows {
            let rr = &mat[r * cols..(r + 1) * cols];
            for i in 0..cols {
                let a = rr[i];
                if a == 0.0 { continue; }
                let gi = i * cols;
                for j in i..cols { g[gi + j] += a * rr[j]; }
            }
        }
        for i in 0..cols { for j in 0..i { g[i * cols + j] = g[j * cols + i]; } }
        (cols, g)
    } else {
        let mut g = vec![0.0f64; rows * rows];
        for i in 0..rows {
            let ri = &mat[i * cols..(i + 1) * cols];
            for j in i..rows {
                let rj = &mat[j * cols..(j + 1) * cols];
                let mut s = 0.0;
                for c in 0..cols { s += ri[c] * rj[c]; }
                g[i * rows + j] = s;
                g[j * rows + i] = s;
            }
        }
        (rows, g)
    };
    let mut g = gram;
    let mut diag_scale = 0.0f64;
    for i in 0..m { diag_scale += g[i * m + i].abs(); }
    let tol = (diag_scale * 1e-12).max(1e-18);
    for _sweep in 0..10 {
        let mut max_off = 0.0f64;
        for p in 0..m {
            for q in (p + 1)..m {
                let apq = g[p * m + q];
                if apq.abs() > max_off { max_off = apq.abs(); }
                if apq.abs() <= tol { continue; }
                let app = g[p * m + p];
                let aqq = g[q * m + q];
                let tau = (aqq - app) / (2.0 * apq);
                let t = if tau >= 0.0 {
                    1.0 / (tau + (1.0 + tau * tau).sqrt())
                } else {
                    -1.0 / (-tau + (1.0 + tau * tau).sqrt())
                };
                let c = 1.0 / (1.0 + t * t).sqrt();
                let s = t * c;
                g[p * m + p] = app - t * apq;
                g[q * m + q] = aqq + t * apq;
                g[p * m + q] = 0.0;
                g[q * m + p] = 0.0;
                for r in 0..m {
                    if r != p && r != q {
                        let arp = g[r * m + p];
                        let arq = g[r * m + q];
                        let nrp = c * arp - s * arq;
                        let nrq = s * arp + c * arq;
                        g[r * m + p] = nrp; g[p * m + r] = nrp;
                        g[r * m + q] = nrq; g[q * m + r] = nrq;
                    }
                }
            }
        }
        if max_off <= tol { break; }
    }
    let mut lambdas: Vec<f64> = (0..m).map(|i| g[i * m + i].max(0.0)).collect();
    lambdas.sort_by(|a, b| b.partial_cmp(a).unwrap_or(std::cmp::Ordering::Equal));
    let l_max = lambdas.first().copied().unwrap_or(0.0);
    if l_max <= 1e-18 { return (0, 0); }
    let thresh = l_max * eps_rel * eps_rel;
    let eps_rk = lambdas.iter().filter(|&&lam| lam > thresh).count();
    let tot: f64 = lambdas.iter().sum();
    let mut acc = 0.0;
    let mut e99 = 0usize;
    for &lam in &lambdas {
        acc += lam;
        e99 += 1;
        if acc >= 0.99 * tot { break; }
    }
    (eps_rk, e99)
}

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
    for x in &mut a { *x *= inv; }
    a
}

fn comm_rank_mod_p(tt: &[i8], n: usize) -> usize {
    const P: i64 = 65521;
    fn mod_inv(mut a: i64) -> i64 {
        let mut e = P - 2;
        let mut res = 1i64;
        a = a.rem_euclid(P);
        while e > 0 {
            if (e & 1) == 1 { res = (res * a) % P; }
            a = (a * a) % P;
            e >>= 1;
        }
        res
    }
    let half = n / 2;
    let rows = 1usize << half;
    let cols = 1usize << (n - half);
    let mut mat = vec![vec![0i64; cols]; rows];
    let cm = cols - 1;
    for mask in 0..(1usize << n) {
        let r = mask >> (n - half);
        let c = mask & cm;
        mat[r][c] = if tt[mask] == 1 { 1 } else { P - 1 };
    }
    let mut rank = 0usize;
    for col in 0..cols {
        if rank == rows { break; }
        let piv = (rank..rows).find(|&r| mat[r][col] != 0);
        let p = match piv { Some(r) => r, None => continue };
        mat.swap(rank, p);
        let inv = mod_inv(mat[rank][col]);
        for c in col..cols { mat[rank][c] = (mat[rank][c] * inv) % P; }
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

// =========================================================================
// PART A: WORST-CASE 2^n CARRY-CHAIN + GHR HYBRID WITH SERVEDIO + LN BATCHER
// =========================================================================

struct CarryChainHybrid {
    n: usize,
    k: usize,
    w: Vec<Vec<i64>>,
    theta: Vec<i64>,
    v: Vec<i64>,
    top_theta: i64,
}

impl CarryChainHybrid {
    /// Worst-case 2^n carry-chain + GHR hybrid THR o THR:
    /// - Heavy gates (j < k/2): top 3 head variables carry giant exponential weights 2^{n-1}, 2^{n-2}, 2^{n-3}
    ///   (shared/permuted across the first 4 head positions so dynamic range is [2^{-n}, 1]!), while tail
    ///   variables carry balanced/small weights +-1..+-2; threshold theta_j is placed so when the top
    ///   head bits cancel (e.g. +2^{n-1} - 2^{n-2} - 2^{n-3} ~ small), the light tail decides the gate!
    /// - Regular/GHR gates (j >= k/2): balanced +-1 GHR/expander gates with biased shifted thresholds.
    fn generate(n: usize, k: usize, seed: u64) -> Self {
        let mix = seed
            .wrapping_mul(0x517cc1b727220a95)
            ^ ((n as u64) << 32)
            ^ ((k as u64) << 16)
            ^ 0x77771234abcd5678;
        let mut rng = SplitMix64::new(mix);

        let mut w = Vec::with_capacity(k);
        let mut theta = Vec::with_capacity(k);
        let mut v = Vec::with_capacity(k);

        let heavy_cnt = (k / 2).max(1);
        for j in 0..k {
            let mut row = vec![0i64; n];
            if j < heavy_cnt {
                // Adversarial 2^n carry-chain gate:
                // 3 heavy head variables in {0, 1, 2, 3} with weights 2^{n-1}, 2^{n-2}, 2^{n-2} (exact cancellation possible!)
                // + remaining variables with small weights +-1, +-2 -> dynamic range ~ 2^n : 1!
                let p_hi = 1i64 << (n - 1).min(24);
                let p_md = 1i64 << (n - 2).min(23);
                let skip = j % 4;
                let mut h_idx = 0usize;
                for i in 0..n {
                    if i < 4 && i != skip {
                        let mag = if h_idx == 0 { p_hi } else { p_md };
                        row[i] = 2 * rng.next_sign() * mag;
                        h_idx += 1;
                    } else {
                        let small = 1 + (rng.next_u64() & 1) as i64;
                        row[i] = 2 * rng.next_sign() * small;
                    }
                }
                // Threshold right at the cancellation plane (small odd offset!), so the 2^{-n} light tail decides!
                let tj = 2 * ((rng.next_u64() % 3) as i64 - 1) + 1;
                theta.push(tj);
            } else {
                // Balanced +-1 regular gate (GHR/expander style)
                for i in 0..n {
                    row[i] = 2 * rng.next_sign();
                }
                let choices = [-3i64, -1, 1, 3, 5];
                theta.push(choices[rng.next_usize(choices.len())]);
            }
            w.push(row);
            v.push(if j % 3 == 0 { -2 } else { 2 });
        }
        // Biased top threshold so mu_true in [0.15, 0.45] is strictly nontrivial
        let mag = ((0.50 * 2.0 * (k as f64).sqrt()).round() as i64).max(2);
        let top_theta = if mag % 2 == 0 { mag + 1 } else { mag };
        Self { n, k, w, theta, v, top_theta }
    }

    fn eval_servedio_vs_raw(&self) -> ServedioStats {
        let size = 1usize << self.n;
        let delta = 1.0 / ((4 * self.n + 2) as f64);
        let ln_coeffs = laplace_newman_coeffs(5, delta);

        // 1. Exact truth table & Raw Laplace-Newman (L=5) WITHOUT Servedio preprocessing
        let bot_full_scale: Vec<f64> = (0..self.k)
            .map(|j| {
                let l1: i64 = self.w[j].iter().map(|x| x.abs()).sum();
                (l1 as f64) + (self.theta[j].abs() as f64) + 2.0
            })
            .collect();

        let mut true_sat = 0u64;
        let mut raw_ln_sat = 0u64;
        let mut raw_ln_dis = 0u64;
        for mask in 0..size {
            let mut exact_top = 0i64;
            let mut raw_top = 0.0f64;
            for j in 0..self.k {
                let mut p = 0i64;
                for i in 0..self.n {
                    let xi = if ((mask >> i) & 1) == 0 { 1 } else { -1 };
                    p += self.w[j][i] * xi;
                }
                exact_top += if p >= self.theta[j] { self.v[j] } else { -self.v[j] };
                let u = ((p - self.theta[j]) as f64) / bot_full_scale[j];
                raw_top += (self.v[j] as f64) * eval_ln_sign(u, &ln_coeffs);
            }
            let fval: i8 = if exact_top >= self.top_theta { 1 } else { -1 };
            if fval == 1 { true_sat += 1; }
            let rpred: i8 = if raw_top >= (self.top_theta as f64) { 1 } else { -1 };
            if rpred == 1 { raw_ln_sat += 1; }
            if rpred != fval { raw_ln_dis += 1; }
        }
        let size_f = size as f64;
        let mu_true = (true_sat as f64) / size_f;
        let raw_ln_capp_err = (mu_true - (raw_ln_sat as f64) / size_f).abs();
        let raw_ln_dis_rate = (raw_ln_dis as f64) / size_f;

        // 2. End-to-End Servedio Critical-Index Head-Branching + Laplace-Newman Rank-1 Leaf Batcher!
        struct TreeAcc {
            est_sat_sum: f64,
            n_leaves: usize,
            n_frozen_leaves: usize,
            total_work: f64,
            svd_rank_sum: f64,
            live_leaves: usize,
            max_depth_hit: usize,
        }

        fn dfs_servedio(
            c: &CarryChainHybrid,
            unfixed: u32,
            depth: usize,
            tau_max: usize,
            psums: &mut [i64],
            ln_coeffs: &[(f64, f64)],
            acc: &mut TreeAcc,
        ) {
            if depth > acc.max_depth_hit { acc.max_depth_hit = depth; }
            let rem_vars: Vec<usize> = (0..c.n).filter(|&i| ((unfixed >> i) & 1) == 1).collect();
            let m_rem = rem_vars.len();
            let subcube = (1u64 << m_rem) as f64;

            // Check halfspace freezing on all k gates
            let mut top_forced = 0i64;
            let mut top_rem = 0i64;
            let mut live_gates = Vec::new();
            let mut rem_l1 = vec![0i64; c.k];

            for j in 0..c.k {
                let mut l1 = 0i64;
                for &i in &rem_vars { l1 += c.w[j][i].abs(); }
                rem_l1[j] = l1;
                if psums[j] - l1 >= c.theta[j] {
                    top_forced += c.v[j];
                } else if psums[j] + l1 < c.theta[j] {
                    top_forced -= c.v[j];
                } else {
                    top_rem += c.v[j].abs();
                    live_gates.push(j);
                }
            }

            // Prune if top gate is completely frozen!
            if top_forced - top_rem >= c.top_theta {
                acc.est_sat_sum += subcube;
                acc.n_leaves += 1;
                acc.n_frozen_leaves += 1;
                acc.total_work += 1.0;
                return;
            }
            if top_forced + top_rem < c.top_theta {
                acc.n_leaves += 1;
                acc.n_frozen_leaves += 1;
                acc.total_work += 1.0;
                return;
            }

            // Servedio critical-index regularity check: max_i |w_{j,i}| / ||w_j||_2 > eps_reg (0.52)
            let eps_reg = 0.52f64;
            if depth < tau_max && m_rem >= 4 {
                let mut var_irreg_score = vec![0.0f64; c.n];
                let mut has_irregular = false;
                for &j in &live_gates {
                    let mut l2_sq = 0.0f64;
                    let mut max_w = 0.0f64;
                    for &i in &rem_vars {
                        let wi = c.w[j][i].abs() as f64;
                        l2_sq += wi * wi;
                        if wi > max_w { max_w = wi; }
                    }
                    let rho = if l2_sq > 0.0 { max_w / l2_sq.sqrt() } else { 0.0 };
                    if rho > eps_reg {
                        has_irregular = true;
                        for &i in &rem_vars {
                            let wi = c.w[j][i].abs() as f64;
                            if wi >= 0.5 * max_w {
                                var_irreg_score[i] += wi / l2_sq.sqrt();
                            }
                        }
                    }
                }
                if has_irregular {
                    let mut best_var = rem_vars[0];
                    let mut best_sc = -1.0f64;
                    for &i in &rem_vars {
                        if var_irreg_score[i] > best_sc {
                            best_sc = var_irreg_score[i];
                            best_var = i;
                        }
                    }
                    let next_u = unfixed & !(1u32 << best_var);
                    for j in 0..c.k { psums[j] += c.w[j][best_var]; }
                    dfs_servedio(c, next_u, depth + 1, tau_max, psums, ln_coeffs, acc);
                    for j in 0..c.k { psums[j] -= 2 * c.w[j][best_var]; }
                    dfs_servedio(c, next_u, depth + 1, tau_max, psums, ln_coeffs, acc);
                    for j in 0..c.k { psums[j] += c.w[j][best_var]; }
                    return;
                }
            }

            // Regular leaf! Run Round 5 Laplace-Newman Rank-1 Leaf Batcher on the remaining m_rem variables!
            let half_l = m_rem / 2;
            let half_r = m_rem - half_l;
            let nl = 1usize << half_l;
            let nr = 1usize << half_r;
            let left_vars = &rem_vars[0..half_l];
            let right_vars = &rem_vars[half_l..m_rem];

            // Build leaf bottom-layer matrix S_leaf(xl, xr) with re-normalized regular scale!
            let mut s_mat = vec![0.0f64; nl * nr];
            for &j in &live_gates {
                let vj = c.v[j] as f64;
                // Re-normalized remaining scale (heavy head bits are ALREADY fixed -> dynamic range clamped!)
                let eff_scale = (rem_l1[j] as f64) + ((psums[j] - c.theta[j]).abs() as f64) + 2.0;
                let inv_sc = 1.0 / eff_scale;
                let base_shift = (psums[j] - c.theta[j]) as f64;

                let mut ls = vec![0.0f64; nl];
                let mut rs = vec![0.0f64; nr];
                for xl in 0..nl {
                    let mut s = base_shift;
                    for (bp, &vi) in left_vars.iter().enumerate() {
                        let xi = if ((xl >> bp) & 1) == 0 { 1.0 } else { -1.0 };
                        s += (c.w[j][vi] as f64) * xi;
                    }
                    ls[xl] = s * inv_sc;
                }
                for xr in 0..nr {
                    let mut s = 0.0;
                    for (bp, &vi) in right_vars.iter().enumerate() {
                        let xi = if ((xr >> bp) & 1) == 0 { 1.0 } else { -1.0 };
                        s += (c.w[j][vi] as f64) * xi;
                    }
                    rs[xr] = s * inv_sc;
                }
                for &(wl, freq) in ln_coeffs {
                    let vc = vj * wl;
                    for xl in 0..nl {
                        let a = freq * ls[xl];
                        let us = vc * a.sin();
                        let uc = vc * a.cos();
                        let row = &mut s_mat[xl * nr..(xl + 1) * nr];
                        for xr in 0..nr {
                            let b = freq * rs[xr];
                            row[xr] += us * b.cos() + uc * b.sin();
                        }
                    }
                }
            }

            let offset = (top_forced - c.top_theta) as f64;
            let mut leaf_sat = 0u64;
            for &val in &s_mat {
                if val + offset >= 0.0 { leaf_sat += 1; }
            }
            let (rk_eps, _rk99) = exact_svd_ranks_rect(&s_mat, nl, nr, 1e-2);
            let leaf_work = 2.0 * (rk_eps.max(1) as f64) * (nl.max(nr) as f64);

            acc.est_sat_sum += leaf_sat as f64;
            acc.n_leaves += 1;
            acc.live_leaves += 1;
            acc.svd_rank_sum += rk_eps as f64;
            acc.total_work += leaf_work;
        }

        let mut psums = vec![0i64; self.k];
        let mut acc = TreeAcc {
            est_sat_sum: 0.0,
            n_leaves: 0,
            n_frozen_leaves: 0,
            total_work: 0.0,
            svd_rank_sum: 0.0,
            live_leaves: 0,
            max_depth_hit: 0,
        };
        let full_mask = (1u32 << self.n) - 1;
        dfs_servedio(self, full_mask, 0, 4, &mut psums, &ln_coeffs, &mut acc);

        let servedio_mu = acc.est_sat_sum / size_f;
        let servedio_ln_capp_err = (mu_true - servedio_mu).abs();
        let avg_leaf_svd = if acc.live_leaves > 0 {
            acc.svd_rank_sum / (acc.live_leaves as f64)
        } else {
            0.0
        };

        ServedioStats {
            mu_true,
            raw_ln_capp_err,
            raw_ln_dis_rate,
            servedio_ln_capp_err,
            n_leaves: acc.n_leaves as f64,
            n_frozen_leaves: acc.n_frozen_leaves as f64,
            avg_leaf_svd,
            work_ratio: acc.total_work / size_f,
            max_depth: acc.max_depth_hit as f64,
        }
    }
}

#[derive(Default, Clone)]
struct ServedioStats {
    mu_true: f64,
    raw_ln_capp_err: f64,
    raw_ln_dis_rate: f64,
    servedio_ln_capp_err: f64,
    n_leaves: f64,
    n_frozen_leaves: f64,
    avg_leaf_svd: f64,
    work_ratio: f64,
    max_depth: f64,
}

// =========================================================================
// PART B: DEPTH-3 MAJ o MAJ o MAJ (TC^0_3) COMPOSITIONAL PROBE
// =========================================================================

struct Depth3Maj3 {
    n: usize,
    k1: usize,
    k2: usize,
    w1: Vec<Vec<i64>>,
    th1: Vec<i64>,
    w2: Vec<Vec<i64>>,
    th2: Vec<i64>,
    v3: Vec<i64>,
    th3: i64,
}

impl Depth3Maj3 {
    fn generate(n: usize, k1: usize, k2: usize, seed: u64) -> Self {
        let mix = seed
            .wrapping_mul(0x517cc1b727220a95)
            ^ ((n as u64) << 32)
            ^ ((k1 as u64) << 16)
            ^ ((k2 as u64) << 8)
            ^ 0x33333333aaaa5555;
        let mut rng = SplitMix64::new(mix);

        let mut w1 = Vec::with_capacity(k1);
        let mut th1 = Vec::with_capacity(k1);
        let half = n / 2;
        for _j in 0..k1 {
            let mut row = vec![-2i64; n];
            for i in 0..half { row[i] = 2; }
            for i in (1..n).rev() {
                let r = rng.next_usize(i + 1);
                row.swap(i, r);
            }
            w1.push(row);
            let choices = [-3i64, -1, 1, 3];
            th1.push(choices[rng.next_usize(choices.len())]);
        }

        let mut w2 = Vec::with_capacity(k2);
        let mut th2 = Vec::with_capacity(k2);
        for _r in 0..k2 {
            let mut row = vec![-2i64; k1];
            for j in 0..(k1 / 2) { row[j] = 2; }
            for j in (1..k1).rev() {
                let idx = rng.next_usize(j + 1);
                row.swap(j, idx);
            }
            w2.push(row);
            let choices = [-3i64, -1, 1, 3];
            th2.push(choices[rng.next_usize(choices.len())]);
        }

        let mut v3 = vec![-2i64; k2];
        for r in 0..((k2 * 45) / 100).max(1).min(k2) { v3[r] = 2; }
        for r in (1..k2).rev() {
            let idx = rng.next_usize(r + 1);
            v3.swap(r, idx);
        }
        let mag = ((0.50 * 2.0 * (k2 as f64).sqrt()).round() as i64).max(2);
        let th3 = if mag % 2 == 0 { mag + 1 } else { mag };

        Self { n, k1, k2, w1, th1, w2, th2, v3, th3 }
    }

    fn eval_depth3_probe(&self) -> Depth3Stats {
        let half = self.n / 2;
        let m = 1usize << half;
        let size = m * m;

        let ln1 = laplace_newman_coeffs(4, 1.0 / ((4 * self.n + 2) as f64));
        let ln2 = laplace_newman_coeffs(4, 1.0 / ((4 * self.k1 + 2) as f64));

        let mut f_tt = vec![0i8; size];
        let mut s_l1_mat = vec![0.0f64; size];       // Representative Layer-1 sum feeding Layer-2 gate 0
        let mut s_l2_sin_mat = vec![0.0f64; size];   // Sine-composed Layer-2 -> Layer-3 sum
        let mut s_l2_poly_mat = vec![0.0f64; size];  // Poly-middle Layer-2 -> Layer-3 sum
        let mut q3_sin_mat = vec![0.0f64; size];
        let mut q3_poly_mat = vec![0.0f64; size];

        let sc1: Vec<f64> = (0..self.k1).map(|j| (2 * self.n) as f64 + (self.th1[j].abs() as f64) + 2.0).collect();
        let sc2: Vec<f64> = (0..self.k2).map(|r| (2 * self.k1) as f64 + (self.th2[r].abs() as f64) + 2.0).collect();
        let inv_sig2 = 1.0 / (2.0 * (self.k1 as f64).sqrt());
        let inv_sig3 = 1.0 / (2.0 * (self.k2 as f64).sqrt());

        let mut true_sat = 0u64;
        let mut sin_ptf_sat = 0u64;
        let mut sin_q3_sum = 0.0f64;
        let mut poly_ptf_sat = 0u64;
        let mut poly_q3_sum = 0.0f64;

        let mut g1_exact = vec![0i64; self.k1];
        let mut g1_ln = vec![0.0f64; self.k1];

        for xl in 0..m {
            for xr in 0..m {
                let idx = xl * m + xr;
                let mask = (xl << half) | xr;
                // Layer 1
                for j in 0..self.k1 {
                    let mut p = 0i64;
                    for i in 0..self.n {
                        let xi = if ((mask >> i) & 1) == 0 { 1 } else { -1 };
                        p += self.w1[j][i] * xi;
                    }
                    g1_exact[j] = if p >= self.th1[j] { 1 } else { -1 };
                    let u1 = ((p - self.th1[j]) as f64) / sc1[j];
                    g1_ln[j] = eval_ln_sign(u1, &ln1);
                }

                // Layer 2
                let mut exact_l3 = 0i64;
                let mut sin_l3 = 0.0f64;
                let mut poly_l3 = 0.0f64;
                for r in 0..self.k2 {
                    let mut p2_ex = 0i64;
                    let mut p2_ln = 0.0f64;
                    for j in 0..self.k1 {
                        p2_ex += self.w2[r][j] * g1_exact[j];
                        p2_ln += (self.w2[r][j] as f64) * g1_ln[j];
                    }
                    let g2_ex = if p2_ex >= self.th2[r] { 1 } else { -1 };
                    exact_l3 += self.v3[r] * g2_ex;

                    let sh2 = p2_ln - (self.th2[r] as f64);
                    if r == 0 {
                        s_l1_mat[idx] = sh2;
                    }
                    let g2_sin = eval_ln_sign(sh2 / sc2[r], &ln2);
                    let g2_poly = poly_deg3_smooth(sh2 * inv_sig2);
                    sin_l3 += (self.v3[r] as f64) * g2_sin;
                    poly_l3 += (self.v3[r] as f64) * g2_poly;
                }

                // Layer 3
                let fval: i8 = if exact_l3 >= self.th3 { 1 } else { -1 };
                f_tt[mask] = fval;
                if fval == 1 { true_sat += 1; }

                let sh3_sin = sin_l3 - (self.th3 as f64);
                let sh3_poly = poly_l3 - (self.th3 as f64);
                s_l2_sin_mat[idx] = sh3_sin;
                s_l2_poly_mat[idx] = sh3_poly;

                if sh3_sin >= 0.0 { sin_ptf_sat += 1; }
                if sh3_poly >= 0.0 { poly_ptf_sat += 1; }

                let q_sin = poly_deg3_smooth(sh3_sin * inv_sig3);
                let q_poly = poly_deg3_smooth(sh3_poly * inv_sig3);
                q3_sin_mat[idx] = q_sin;
                q3_poly_mat[idx] = q_poly;
                sin_q3_sum += q_sin;
                poly_q3_sum += q_poly;
            }
        }

        let size_f = size as f64;
        let mu_true = (true_sat as f64) / size_f;

        let fhat = fwht_normalized(&f_tt, self.n);
        let w3: f64 = fhat
            .iter()
            .enumerate()
            .filter(|(mask, _)| (mask.count_ones() as usize) <= 3)
            .map(|(_, &c)| c * c)
            .sum();
        let err3 = (1.0 - w3).max(0.0);
        let comm_rk = comm_rank_mod_p(&f_tt, self.n) as f64;

        let (rk_l1, rk_l1_99) = exact_svd_ranks_rect(&s_l1_mat, m, m, 1e-2);
        let (rk_l2_sin, rk_l2_sin_99) = exact_svd_ranks_rect(&s_l2_sin_mat, m, m, 1e-2);
        let (rk_l2_poly, rk_l2_poly_99) = exact_svd_ranks_rect(&s_l2_poly_mat, m, m, 1e-2);
        let (rk_l3_sin, _) = exact_svd_ranks_rect(&q3_sin_mat, m, m, 1e-2);
        let (rk_l3_poly, _) = exact_svd_ranks_rect(&q3_poly_mat, m, m, 1e-2);

        let m_f = m as f64;
        Depth3Stats {
            mu_true,
            err3,
            comm_rank_ratio: comm_rk / m_f,
            sin_ptf_capp_err: (mu_true - (sin_ptf_sat as f64) / size_f).abs(),
            sin_q3_capp_err: (mu_true - 0.5 * (1.0 + sin_q3_sum / size_f)).abs(),
            poly_ptf_capp_err: (mu_true - (poly_ptf_sat as f64) / size_f).abs(),
            poly_q3_capp_err: (mu_true - 0.5 * (1.0 + poly_q3_sum / size_f)).abs(),
            half_dim: m_f,
            rk_l1_ratio: (rk_l1 as f64) / m_f,
            rk_l1_99_ratio: (rk_l1_99 as f64) / m_f,
            rk_l2_sin_ratio: (rk_l2_sin as f64) / m_f,
            rk_l2_sin_99_ratio: (rk_l2_sin_99 as f64) / m_f,
            rk_l2_poly_ratio: (rk_l2_poly as f64) / m_f,
            rk_l2_poly_99_ratio: (rk_l2_poly_99 as f64) / m_f,
            rk_l3_sin_ratio: (rk_l3_sin as f64) / m_f,
            rk_l3_poly_ratio: (rk_l3_poly as f64) / m_f,
        }
    }
}

#[derive(Default, Clone)]
struct Depth3Stats {
    mu_true: f64,
    err3: f64,
    comm_rank_ratio: f64,
    sin_ptf_capp_err: f64,
    sin_q3_capp_err: f64,
    poly_ptf_capp_err: f64,
    poly_q3_capp_err: f64,
    half_dim: f64,
    rk_l1_ratio: f64,
    rk_l1_99_ratio: f64,
    rk_l2_sin_ratio: f64,
    rk_l2_sin_99_ratio: f64,
    rk_l2_poly_ratio: f64,
    rk_l2_poly_99_ratio: f64,
    rk_l3_sin_ratio: f64,
    rk_l3_poly_ratio: f64,
}

fn eval_servedio_ensemble(n: usize, k: usize, seed: u64, trials: usize) -> ServedioStats {
    let t = trials.max(1);
    let mut acc = ServedioStats::default();
    for tr in 0..t {
        let c = CarryChainHybrid::generate(n, k, seed.wrapping_add((tr as u64).wrapping_mul(10007)));
        let m = c.eval_servedio_vs_raw();
        acc.mu_true += m.mu_true;
        acc.raw_ln_capp_err += m.raw_ln_capp_err;
        acc.raw_ln_dis_rate += m.raw_ln_dis_rate;
        acc.servedio_ln_capp_err += m.servedio_ln_capp_err;
        acc.n_leaves += m.n_leaves;
        acc.n_frozen_leaves += m.n_frozen_leaves;
        acc.avg_leaf_svd += m.avg_leaf_svd;
        acc.work_ratio += m.work_ratio;
        acc.max_depth += m.max_depth;
    }
    let inv = 1.0 / (t as f64);
    acc.mu_true *= inv;
    acc.raw_ln_capp_err *= inv;
    acc.raw_ln_dis_rate *= inv;
    acc.servedio_ln_capp_err *= inv;
    acc.n_leaves *= inv;
    acc.n_frozen_leaves *= inv;
    acc.avg_leaf_svd *= inv;
    acc.work_ratio *= inv;
    acc.max_depth *= inv;
    acc
}

fn eval_depth3_ensemble(n: usize, k1: usize, k2: usize, seed: u64, trials: usize) -> Depth3Stats {
    let t = trials.max(1);
    let mut acc = Depth3Stats::default();
    for tr in 0..t {
        let c = Depth3Maj3::generate(n, k1, k2, seed.wrapping_add((tr as u64).wrapping_mul(10007)));
        let m = c.eval_depth3_probe();
        acc.mu_true += m.mu_true;
        acc.err3 += m.err3;
        acc.comm_rank_ratio += m.comm_rank_ratio;
        acc.sin_ptf_capp_err += m.sin_ptf_capp_err;
        acc.sin_q3_capp_err += m.sin_q3_capp_err;
        acc.poly_ptf_capp_err += m.poly_ptf_capp_err;
        acc.poly_q3_capp_err += m.poly_q3_capp_err;
        acc.half_dim = m.half_dim;
        acc.rk_l1_ratio += m.rk_l1_ratio;
        acc.rk_l1_99_ratio += m.rk_l1_99_ratio;
        acc.rk_l2_sin_ratio += m.rk_l2_sin_ratio;
        acc.rk_l2_sin_99_ratio += m.rk_l2_sin_99_ratio;
        acc.rk_l2_poly_ratio += m.rk_l2_poly_ratio;
        acc.rk_l2_poly_99_ratio += m.rk_l2_poly_99_ratio;
        acc.rk_l3_sin_ratio += m.rk_l3_sin_ratio;
        acc.rk_l3_poly_ratio += m.rk_l3_poly_ratio;
    }
    let inv = 1.0 / (t as f64);
    acc.mu_true *= inv;
    acc.err3 *= inv;
    acc.comm_rank_ratio *= inv;
    acc.sin_ptf_capp_err *= inv;
    acc.sin_q3_capp_err *= inv;
    acc.poly_ptf_capp_err *= inv;
    acc.poly_q3_capp_err *= inv;
    acc.rk_l1_ratio *= inv;
    acc.rk_l1_99_ratio *= inv;
    acc.rk_l2_sin_ratio *= inv;
    acc.rk_l2_sin_99_ratio *= inv;
    acc.rk_l2_poly_ratio *= inv;
    acc.rk_l2_poly_99_ratio *= inv;
    acc.rk_l3_sin_ratio *= inv;
    acc.rk_l3_poly_ratio *= inv;
    acc
}

fn run_sweep() {
    println!("# PART_A_SERVEDIO");
    println!("n,k,MuTrue,RawLNErr,RawLNDis,ServLNErr,Leaves,FrozLeaves,AvgLeafSVD,WorkRatio,MaxDepth");
    for &n in &[8usize, 10, 12, 14] {
        for &k in &[4usize, n, 2 * n, 3 * n] {
            let m = eval_servedio_ensemble(n, k, 777, 4);
            println!(
                "{},{},{:.4},{:.5},{:.5},{:.5},{:.1},{:.1},{:.2},{:.4},{:.1}",
                n, k, m.mu_true, m.raw_ln_capp_err, m.raw_ln_dis_rate, m.servedio_ln_capp_err,
                m.n_leaves, m.n_frozen_leaves, m.avg_leaf_svd, m.work_ratio, m.max_depth
            );
        }
    }
    println!("# PART_B_DEPTH3");
    println!("n,k1,k2,HalfDim,MuTrue,Err3,CommRkRat,SinPTFErr,SinQ3Err,PolyPTFErr,PolyQ3Err,RkL1,RkL1_99,RkL2Sin,RkL2Sin99,RkL2Poly,RkL2Poly99,RkL3Sin,RkL3Poly");
    for &n in &[8usize, 10, 12, 14] {
        for &k1 in &[n, (3 * n) / 2, 2 * n] {
            for &k2 in &[4usize, n / 2, n] {
                if k2 == 4 && n / 2 == 4 { continue; }
                let m = eval_depth3_ensemble(n, k1, k2, 777, 3);
                println!(
                    "{},{},{},{:.0},{:.4},{:.5},{:.4},{:.5},{:.5},{:.5},{:.5},{:.4},{:.4},{:.4},{:.4},{:.4},{:.4},{:.4},{:.4}",
                    n, k1, k2, m.half_dim, m.mu_true, m.err3, m.comm_rank_ratio,
                    m.sin_ptf_capp_err, m.sin_q3_capp_err, m.poly_ptf_capp_err, m.poly_q3_capp_err,
                    m.rk_l1_ratio, m.rk_l1_99_ratio, m.rk_l2_sin_ratio, m.rk_l2_sin_99_ratio,
                    m.rk_l2_poly_ratio, m.rk_l2_poly_99_ratio, m.rk_l3_sin_ratio, m.rk_l3_poly_ratio
                );
            }
        }
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 2 && args[1] == "--query-r6" {
        let mut n: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(12).clamp(8, 14);
        if n % 2 == 1 { n += 1; }
        let k: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(18).clamp(4, 42);
        let mode = args.get(4).map(|s| s.as_str()).unwrap_or("depth3");
        let seed: u64 = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(777);
        let trials: usize = args.get(6).and_then(|s| s.parse().ok()).unwrap_or(3).clamp(1, 10);
        if mode == "servedio" {
            let m = eval_servedio_ensemble(n, k, seed, trials);
            println!(
                "{{\"mode\":\"servedio\",\"n\":{},\"k\":{},\"mu_true\":{:.6},\"raw_ln_capp_err\":{:.6},\"raw_ln_dis_rate\":{:.6},\"servedio_ln_capp_err\":{:.6},\"n_leaves\":{:.2},\"n_frozen_leaves\":{:.2},\"avg_leaf_svd\":{:.3},\"work_ratio\":{:.6},\"max_depth\":{:.2}}}",
                n, k, m.mu_true, m.raw_ln_capp_err, m.raw_ln_dis_rate, m.servedio_ln_capp_err,
                m.n_leaves, m.n_frozen_leaves, m.avg_leaf_svd, m.work_ratio, m.max_depth
            );
        } else {
            let k2 = (n / 2).max(4);
            let m = eval_depth3_ensemble(n, k, k2, seed, trials);
            println!(
                "{{\"mode\":\"depth3\",\"n\":{},\"k1\":{},\"k2\":{},\"half_dim\":{:.1},\"mu_true\":{:.6},\"err3\":{:.6},\"comm_rank_ratio\":{:.6},\"sin_ptf_capp_err\":{:.6},\"sin_q3_capp_err\":{:.6},\"poly_ptf_capp_err\":{:.6},\"poly_q3_capp_err\":{:.6},\"rk_l1_ratio\":{:.6},\"rk_l1_99_ratio\":{:.6},\"rk_l2_sin_ratio\":{:.6},\"rk_l2_sin_99_ratio\":{:.6},\"rk_l2_poly_ratio\":{:.6},\"rk_l2_poly_99_ratio\":{:.6},\"rk_l3_sin_ratio\":{:.6},\"rk_l3_poly_ratio\":{:.6}}}",
                n, k, k2, m.half_dim, m.mu_true, m.err3, m.comm_rank_ratio,
                m.sin_ptf_capp_err, m.sin_q3_capp_err, m.poly_ptf_capp_err, m.poly_q3_capp_err,
                m.rk_l1_ratio, m.rk_l1_99_ratio, m.rk_l2_sin_ratio, m.rk_l2_sin_99_ratio,
                m.rk_l2_poly_ratio, m.rk_l2_poly_99_ratio, m.rk_l3_sin_ratio, m.rk_l3_poly_ratio
            );
        }
    } else {
        run_sweep();
    }
}
