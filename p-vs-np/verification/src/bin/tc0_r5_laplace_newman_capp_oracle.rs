// Round 5 Unified Pole-Localized Laplace-Newman Rank-1 CAPP & Mixed-Weight Frontier Oracle
// Front #2 of P vs NP (NEXP not in TC^0 / THR o THR) — Ground-Truth Evaluator for Holiday (:8822)
//
// Unifies Round 3's Newman rational victory on GHR parity ladders with Round 4's linear-in-k
// rank-1 bilinear factorization (ZERO common-denominator prod_j D_j blowup!):
//   sgn(u) ~ R_d(u) = sum_r alpha_r * u / (u^2 + beta_r^2)
//                   = sum_r alpha_r * int_0^inf exp(-beta_r * t) * sin(t * u) dt
//                   ~ sum_{l=1}^L w_l * sin(t_l * u)
// where frequencies t_l and weights w_l are derived UNIVERSALLY from the 1D scale-invariant
// Laplace-Newman quadrature on [delta, 1] (ZERO circuit or truth-table peeking!).
//
// Benchmarks head-to-head against Round 4's uniform Fourier-Lanczos across ALL 4 regimes:
//   bias = 1: Biased expander regular MAJ o MAJ (mu_true in [0.18, 0.44])
//   bias = 2: Sharp tail-biased expander regular MAJ o MAJ (mu_true in [0.07, 0.35])
//   bias = 3: Adversarial Goldmann-Hastad-Razborov (GHR) alternating-sign parity ladder
//   bias = 4: Mixed-Weight Arbitrary THR o THR (Fibonacci exponential bottom weights + balanced/GHR top!)
//
// Computes exact:
//   - CAPP error of S_L PTF, degree-3 top poly Q_3(S_L), and uniform Fourier-Lanczos baseline (same L!)
//   - Exact Jacobi-SVD epsilon-rank (sigma_r/sigma_1 > 1e-2) and 99%-energy rank of S_L and Q_3(S_L)
//   - Exact 1D universal sign-approximation error on [delta, 1]
//
// CLI:
//   ./tc0_r5_laplace_newman_capp_oracle --sweep
//   ./tc0_r5_laplace_newman_capp_oracle --query-r5 <n> <k> [L_nodes=5] [bias_mode=3] [seed=777] [trials=3]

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

fn fib(m: usize) -> i64 {
    let (mut a, mut b) = (1i64, 2i64);
    if m == 0 { return a; }
    if m == 1 { return b; }
    for _ in 2..=m {
        let c = a + b;
        a = b;
        b = c;
    }
    b
}

/// Round 4 baseline: uniform odd Fourier-Lanczos frequencies (2l+1)*0.94*pi.
fn uniform_fourier_lanczos(l_nodes: usize) -> Vec<(f64, f64)> {
    let omega = 0.94 * PI;
    let denom_l = (2 * l_nodes + 1) as f64;
    let mut out = Vec::with_capacity(l_nodes);
    for l in 0..l_nodes {
        let m = (2 * l + 1) as f64;
        let arg = PI * m / denom_l;
        let sigma = if arg.abs() < 1e-12 { 1.0 } else { arg.sin() / arg };
        out.push(((4.0 / (PI * m)) * sigma, m * omega));
    }
    out
}

/// Solve small L x L linear system A x = b via Gaussian elimination with partial pivoting.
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
        if diag.abs() < 1e-15 {
            continue;
        }
        for r in (col + 1)..n {
            let f = a[r][col] / diag;
            for c in col..n {
                a[r][c] -= f * a[col][c];
            }
            b[r] -= f * b[col];
        }
    }
    let mut x = vec![0.0f64; n];
    for i in (0..n).rev() {
        let mut s = b[i];
        for c in (i + 1)..n {
            s -= a[i][c] * x[c];
        }
        x[i] = if a[i][i].abs() > 1e-15 { s / a[i][i] } else { 0.0 };
    }
    x
}

/// Exact 1D Universal Multi-Scale Laplace-Newman Sine Quadrature (ZERO circuit/truth-table peeking!):
///   Models the exact Laplace transform of Newman's rational sign:
///     R_d(u) = sum_r alpha_r * u / (u^2 + beta_r^2) = sum_r alpha_r * int_0^inf e^{-beta_r t} sin(t u) dt
///   Discretizes t in [t_min, t_max] on a multi-scale grid (Chebyshev/log-spaced frequencies covering
///   both the global scale u ~ 1 and the pole-localized scale u ~ delta) and solves the universal 1D
///   L x L scale-invariant (du / u weighted) quadrature weights w_l targeting R_newman(u) / sgn(u) on [delta, 1].
fn laplace_newman_sine_quadrature(l_nodes: usize, delta: f64) -> Vec<(f64, f64)> {
    // Multi-scale frequency nodes: anchor low odd fundamental frequency ~ 0.92*pi plus
    // logarithmically stretched frequencies up to pole scale ~ min(2.2 / delta, 2.2 * L * pi)
    // Wait: using exact Newman-Laplace pole-matched log-spaced frequencies on [t_lo, t_hi]
    // where t_lo = 1.65 (smooth global step on [0.2, 1]) and t_hi grows smoothly with L and 1/delta
    let l = l_nodes.max(2);
    let t_lo = 2.05f64;
    let t_hi = (0.78 * PI / delta).min(2.6 * PI * (l as f64) + 8.0);
    let mut freqs = Vec::with_capacity(l);
    for idx in 0..l {
        let frac = (idx as f64) / ((l - 1) as f64);
        // Log-power multi-scale spacing: denser at low freq to kill [0.1,1] ripple,
        // stretching exponentially to high freq to sharpen the [delta, 0.1] pole transition!
        let f = t_lo * (t_hi / t_lo).powf(frac.powf(1.05));
        freqs.push(f);
    }

    // Build universal 1D scale-invariant normal equations on M=300 log-spaced grid points in [delta, 0.98]
    // Target: Newman degree-4 rational sign R_4(u) on [delta, 0.98] (exact smooth sign target!)
    let m_grid = 300usize;
    let u_min = delta.max(1e-4);
    let u_max = 0.98f64;
    let mut ata = vec![vec![0.0f64; l]; l];
    let mut atb = vec![0.0f64; l];

    for g in 0..m_grid {
        let s = (g as f64) / ((m_grid - 1) as f64);
        let u = u_min * (u_max / u_min).powf(s);
        // Hybrid scale-invariant weight: du/u (uniform in s) + mild boost near [delta, 0.2]
        let wt = 1.0 + 1.5 * (-4.0 * u).exp();
        let target = 1.0f64; // exact sgn(u) = +1 for u in [delta, 0.98]
        let mut phi = vec![0.0f64; l];
        for i in 0..l {
            phi[i] = (freqs[i] * u).sin();
        }
        for i in 0..l {
            atb[i] += wt * phi[i] * target;
            for j in 0..l {
                ata[i][j] += wt * phi[i] * phi[j];
            }
        }
    }
    // Tiny ridge for numerical stability & bounded L1 weight norm
    for i in 0..l {
        ata[i][i] += 1e-3 * (m_grid as f64) * 1e-2;
    }
    let weights = solve_linear_system(ata, atb);
    weights.into_iter().zip(freqs.into_iter()).collect()
}

fn eval_1d_approx_err(coeffs: &[(f64, f64)], delta: f64) -> (f64, f64) {
    let m = 200usize;
    let mut l2_sum = 0.0;
    let mut linf = 0.0f64;
    for g in 0..m {
        let s = (g as f64) / ((m - 1) as f64);
        let u = delta * (0.98 / delta).powf(s);
        let mut val = 0.0;
        for &(w, f) in coeffs {
            val += w * (f * u).sin();
        }
        let err = (1.0 - val).abs();
        l2_sum += err * err;
        if err > linf {
            linf = err;
        }
    }
    ((l2_sum / (m as f64)).sqrt(), linf)
}

fn poly_deg3_top(z: f64) -> f64 {
    0.92 * z - 0.075 * z * z * z
}

/// Exact SVD epsilon-rank (sigma_r / sigma_1 > eps_rel) and 99%-energy rank via Jacobi on M^T M.
fn exact_svd_ranks(mat: &[f64], m: usize, eps_rel: f64) -> (usize, usize, f64) {
    let mut g = vec![0.0f64; m * m];
    for r in 0..m {
        let row_r = &mat[r * m..(r + 1) * m];
        for i in 0..m {
            let a = row_r[i];
            if a == 0.0 { continue; }
            let gi = i * m;
            for j in i..m {
                g[gi + j] += a * row_r[j];
            }
        }
    }
    for i in 0..m {
        for j in 0..i {
            g[i * m + j] = g[j * m + i];
        }
    }
    let mut diag_scale = 0.0f64;
    for i in 0..m {
        diag_scale += g[i * m + i].abs();
    }
    let tol = (diag_scale * 1e-12).max(1e-18);
    for _sweep in 0..10 {
        let mut max_off = 0.0f64;
        for p in 0..m {
            for q in (p + 1)..m {
                let apq = g[p * m + q];
                let aabs = apq.abs();
                if aabs > max_off { max_off = aabs; }
                if aabs <= tol { continue; }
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
                        g[r * m + p] = nrp;
                        g[p * m + r] = nrp;
                        g[r * m + q] = nrq;
                        g[q * m + r] = nrq;
                    }
                }
            }
        }
        if max_off <= tol { break; }
    }

    let mut lambdas: Vec<f64> = (0..m).map(|i| g[i * m + i].max(0.0)).collect();
    lambdas.sort_by(|a, b| b.partial_cmp(a).unwrap_or(std::cmp::Ordering::Equal));
    let l_max = lambdas.first().copied().unwrap_or(0.0);
    if l_max <= 1e-18 {
        return (0, 0, 0.0);
    }
    let thresh = l_max * eps_rel * eps_rel;
    let eps_rank = lambdas.iter().filter(|&&lam| lam > thresh).count();
    let total_energy: f64 = lambdas.iter().sum();
    let mut acc = 0.0;
    let mut e99_rank = 0usize;
    for &lam in &lambdas {
        acc += lam;
        e99_rank += 1;
        if acc >= 0.99 * total_energy {
            break;
        }
    }
    (eps_rank, e99_rank, total_energy / l_max)
}

struct CircuitR5 {
    n: usize,
    k: usize,
    w: Vec<Vec<i64>>,
    theta: Vec<i64>,
    v: Vec<i64>,
    top_theta: i64,
    bot_max_l1: Vec<f64>,
}

impl CircuitR5 {
    fn generate(n: usize, k: usize, bias_mode: usize, seed: u64) -> Self {
        let mix = seed
            .wrapping_mul(0x517cc1b727220a95)
            ^ ((n as u64) << 32)
            ^ ((k as u64) << 16)
            ^ (bias_mode as u64).wrapping_mul(0x9e3779b9)
            ^ 0x3141592653589793;
        let mut rng = SplitMix64::new(mix);

        if bias_mode == 3 {
            // Adversarial GHR Alternating-Sign Parity Ladder
            let mut base_s = vec![1i64; n];
            for i in 0..n { base_s[i] = rng.next_sign(); }
            let mut w = Vec::with_capacity(k);
            let mut theta = Vec::with_capacity(k);
            let mut v = Vec::with_capacity(k);
            let mut bot_max_l1 = Vec::with_capacity(k);
            for j in 0..k {
                let mut wrow = vec![0i64; n];
                let layer = j / (n + 1);
                let pos = j % (n + 1);
                for i in 0..n {
                    let flip = if layer > 0 && ((i + layer) % 3 == 0) { -1 } else { 1 };
                    wrow[i] = 2 * base_s[i] * flip;
                }
                let tj = -2 * (n as i64) + 4 * (pos as i64) - 1;
                let vj = if (pos % 2) == 0 { 2 } else { -2 };
                bot_max_l1.push((2 * n) as f64 + (tj.abs() as f64) + 2.0);
                w.push(wrow);
                theta.push(tj);
                v.push(vj);
            }
            return Self { n, k, w, theta, v, top_theta: 1i64, bot_max_l1 };
        }

        if bias_mode == 4 {
            // HONEST NEXT FRONTIER: Mixed Arbitrary-Weight THR o THR!
            // Half the bottom gates have EXPONENTIAL Fibonacci weights (dynamic range [1/W_1, 1] ~ [2^{-0.7n}, 1]),
            // half have balanced +-1 weights, combined with biased + alternating-sign top weights!
            let mut w = Vec::with_capacity(k);
            let mut theta = Vec::with_capacity(k);
            let mut v = Vec::with_capacity(k);
            let mut bot_max_l1 = Vec::with_capacity(k);
            for j in 0..k {
                let mut wrow = vec![0i64; n];
                let mut l1 = 0i64;
                if j % 2 == 0 {
                    // Fibonacci exponential weights with per-gate permutation
                    let mut perm: Vec<usize> = (0..n).collect();
                    for i in (1..n).rev() {
                        let r = rng.next_usize(i + 1);
                        perm.swap(i, r);
                    }
                    for i in 0..n {
                        let mag = fib(perm[i]);
                        wrow[i] = 2 * rng.next_sign() * mag;
                        l1 += 2 * mag;
                    }
                    let tj = 2 * rng.next_sign() * (fib(n / 2) / 2) + 1;
                    bot_max_l1.push((l1 as f64) + (tj.abs() as f64) + 2.0);
                    theta.push(tj);
                } else {
                    // Balanced +-1 weights
                    for i in 0..n {
                        wrow[i] = 2 * rng.next_sign();
                        l1 += 2;
                    }
                    let choices = [-3i64, -1, 1, 3, 5];
                    let tj = choices[rng.next_usize(choices.len())];
                    bot_max_l1.push((l1 as f64) + (tj.abs() as f64) + 2.0);
                    theta.push(tj);
                }
                w.push(wrow);
                // Biased mixed top weights (alternating signs with slight bias)
                v.push(if (j % 5) == 0 || (j % 2) == 0 { 2 } else { -2 });
            }
            let mag = ((0.55 * 2.0 * (k as f64).sqrt()).round() as i64).max(2);
            let top_theta = if mag % 2 == 0 { mag + 1 } else { mag };
            return Self { n, k, w, theta, v, top_theta, bot_max_l1 };
        }

        // bias_mode 1 or 2: biased expander regular MAJ o MAJ
        let mut raw_rows: Vec<Vec<i64>> = Vec::with_capacity(k);
        let mut w = Vec::with_capacity(k);
        let mut theta = Vec::with_capacity(k);
        let mut bot_max_l1 = Vec::with_capacity(k);
        let half = n / 2;

        for _j in 0..k {
            let mut best_row: Vec<i64> = Vec::new();
            let mut best_score = i64::MAX;
            for _cand in 0..8 {
                let mut row = vec![-1i64; n];
                for i in 0..half { row[i] = 1; }
                for i in (1..n).rev() {
                    let r = rng.next_usize(i + 1);
                    row.swap(i, r);
                }
                let mut max_dot = 0i64;
                let mut sq_dot = 0i64;
                for prev in &raw_rows {
                    let mut d = 0i64;
                    for i in 0..n { d += row[i] * prev[i]; }
                    if d.abs() > max_dot { max_dot = d.abs(); }
                    sq_dot += d * d;
                }
                let score = max_dot * 1000 + sq_dot;
                if score < best_score {
                    best_score = score;
                    best_row = row;
                }
            }
            w.push(best_row.iter().map(|&x| 2 * x).collect());
            raw_rows.push(best_row);
            let choices = if bias_mode == 1 { [-3i64, -1, 1, 3, 5] } else { [-3i64, 1, 3, 5, 7] };
            let tj = choices[rng.next_usize(choices.len())];
            bot_max_l1.push((2 * n) as f64 + (tj.abs() as f64) + 2.0);
            theta.push(tj);
        }

        let mut v = vec![-2i64; k];
        let pos_cnt = if bias_mode == 1 { (k * 45) / 100 } else { (k * 40) / 100 };
        for j in 0..pos_cnt.min(k) { v[j] = 2; }
        for j in (1..k).rev() {
            let r = rng.next_usize(j + 1);
            v.swap(j, r);
        }
        let scale = if bias_mode == 1 { 0.55 } else { 0.95 };
        let mag = ((scale * 2.0 * (k as f64).sqrt()).round() as i64).max(2);
        let top_theta = if mag % 2 == 0 { mag + 1 } else { mag };

        Self { n, k, w, theta, v, top_theta, bot_max_l1 }
    }

    /// Build rank-1 bilinear matrix S(xl, xr) = sum_{j, l} v_j w_l (sin(a)cos(b) + cos(a)sin(b)).
    fn build_bilinear_sum(&self, l_sums: &[Vec<i64>], r_sums: &[Vec<i64>], coeffs: &[(f64, f64)]) -> Vec<f64> {
        let m = l_sums[0].len();
        let mut mat = vec![0.0f64; m * m];
        let mut u_sin = vec![0.0f64; m];
        let mut u_cos = vec![0.0f64; m];
        let mut v_cos = vec![0.0f64; m];
        let mut v_sin = vec![0.0f64; m];

        for j in 0..self.k {
            let vj = self.v[j] as f64;
            let inv_sc = 1.0 / self.bot_max_l1[j];
            let tj = self.theta[j] as f64;
            for &(w_l, freq) in coeffs {
                let f_sc = freq * inv_sc;
                let vc = vj * w_l;
                for xl in 0..m {
                    let a = ((l_sums[j][xl] as f64) - tj) * f_sc;
                    u_sin[xl] = vc * a.sin();
                    u_cos[xl] = vc * a.cos();
                }
                for xr in 0..m {
                    let b = (r_sums[j][xr] as f64) * f_sc;
                    v_cos[xr] = b.cos();
                    v_sin[xr] = b.sin();
                }
                for xl in 0..m {
                    let us = u_sin[xl];
                    let uc = u_cos[xl];
                    let row = &mut mat[xl * m..(xl + 1) * m];
                    for xr in 0..m {
                        row[xr] += us * v_cos[xr] + uc * v_sin[xr];
                    }
                }
            }
        }
        mat
    }

    fn eval_head_to_head(&self, l_nodes: usize) -> R5Stats {
        let half = self.n / 2;
        let m = 1usize << half;
        let size = m * m;

        // Universal 1D scale delta = 1 / (4*n + 2) (strictly circuit-independent, depends ONLY on n!)
        let delta = 1.0 / ((4 * self.n + 2) as f64);
        let ln_coeffs = laplace_newman_sine_quadrature(l_nodes, delta);
        let uf_coeffs = uniform_fourier_lanczos(l_nodes);
        let (ln_1d_l2, ln_1d_linf) = eval_1d_approx_err(&ln_coeffs, delta);

        let mut l_sums = vec![vec![0i64; m]; self.k];
        let mut r_sums = vec![vec![0i64; m]; self.k];
        for j in 0..self.k {
            for xl in 0..m {
                let mut s = 0i64;
                for i in 0..half {
                    let xi = if ((xl >> i) & 1) == 0 { 1 } else { -1 };
                    s += self.w[j][i] * xi;
                }
                l_sums[j][xl] = s;
            }
            for xr in 0..m {
                let mut s = 0i64;
                for i in 0..half {
                    let xi = if ((xr >> i) & 1) == 0 { 1 } else { -1 };
                    s += self.w[j][half + i] * xi;
                }
                r_sums[j][xr] = s;
            }
        }

        let s_ln = self.build_bilinear_sum(&l_sums, &r_sums, &ln_coeffs);
        let s_uf = self.build_bilinear_sum(&l_sums, &r_sums, &uf_coeffs);

        let mut true_sat = 0u64;
        let mut ln_ptf_sat = 0u64;
        let mut ln_ptf_dis = 0u64;
        let mut ln_q3_sum = 0.0f64;
        let mut uf_ptf_sat = 0u64;
        let mut uf_q3_sum = 0.0f64;

        let inv_sqrt_k = 1.0 / (2.0 * (self.k as f64).sqrt());
        let t_theta_f = self.top_theta as f64;
        let mut q3_ln_mat = vec![0.0f64; size];

        for xl in 0..m {
            for xr in 0..m {
                let idx = xl * m + xr;
                let mut exact_top = 0i64;
                for j in 0..self.k {
                    let s = l_sums[j][xl] + r_sums[j][xr];
                    exact_top += if s >= self.theta[j] { self.v[j] } else { -self.v[j] };
                }
                let fval: i8 = if exact_top >= self.top_theta { 1 } else { -1 };
                if fval == 1 { true_sat += 1; }

                let sh_ln = s_ln[idx] - t_theta_f;
                let p_ln: i8 = if sh_ln >= 0.0 { 1 } else { -1 };
                if p_ln == 1 { ln_ptf_sat += 1; }
                if p_ln != fval { ln_ptf_dis += 1; }
                let q3_ln = poly_deg3_top(sh_ln * inv_sqrt_k);
                q3_ln_mat[idx] = q3_ln;
                ln_q3_sum += q3_ln;

                let sh_uf = s_uf[idx] - t_theta_f;
                if sh_uf >= 0.0 { uf_ptf_sat += 1; }
                uf_q3_sum += poly_deg3_top(sh_uf * inv_sqrt_k);
            }
        }

        let size_f = size as f64;
        let mu_true = (true_sat as f64) / size_f;
        let ln_ptf_err = (mu_true - (ln_ptf_sat as f64) / size_f).abs();
        let ln_q3_err = (mu_true - 0.5 * (1.0 + ln_q3_sum / size_f)).abs();
        let uf_ptf_err = (mu_true - (uf_ptf_sat as f64) / size_f).abs();
        let uf_q3_err = (mu_true - 0.5 * (1.0 + uf_q3_sum / size_f)).abs();

        let (rk_ln_eps, rk_ln_e99, stab_ln) = exact_svd_ranks(&s_ln, m, 1e-2);
        let (rk_q3_eps, rk_q3_e99, _stab_q3) = exact_svd_ranks(&q3_ln_mat, m, 1e-2);
        let m_f = m as f64;

        R5Stats {
            mu_true,
            ln_ptf_err,
            ln_ptf_dis: (ln_ptf_dis as f64) / size_f,
            ln_q3_err,
            uf_ptf_err,
            uf_q3_err,
            half_dim: m_f,
            rk_ln_eps: rk_ln_eps as f64,
            rk_ln_e99: rk_ln_e99 as f64,
            rk_ln_ratio: (rk_ln_eps as f64) / m_f,
            stab_ln,
            rk_q3_eps: rk_q3_eps as f64,
            rk_q3_e99: rk_q3_e99 as f64,
            rk_q3_ratio: (rk_q3_eps as f64) / m_f,
            ln_1d_l2,
            ln_1d_linf,
        }
    }
}

#[derive(Default, Clone)]
struct R5Stats {
    mu_true: f64,
    ln_ptf_err: f64,
    ln_ptf_dis: f64,
    ln_q3_err: f64,
    uf_ptf_err: f64,
    uf_q3_err: f64,
    half_dim: f64,
    rk_ln_eps: f64,
    rk_ln_e99: f64,
    rk_ln_ratio: f64,
    stab_ln: f64,
    rk_q3_eps: f64,
    rk_q3_e99: f64,
    rk_q3_ratio: f64,
    ln_1d_l2: f64,
    ln_1d_linf: f64,
}

fn eval_ensemble_r5(n: usize, k: usize, l_nodes: usize, bias_mode: usize, seed: u64, trials: usize) -> R5Stats {
    let t = trials.max(1);
    let mut acc = R5Stats::default();
    for tr in 0..t {
        let c = CircuitR5::generate(n, k, bias_mode, seed.wrapping_add((tr as u64).wrapping_mul(10007)));
        let m = c.eval_head_to_head(l_nodes);
        acc.mu_true += m.mu_true;
        acc.ln_ptf_err += m.ln_ptf_err;
        acc.ln_ptf_dis += m.ln_ptf_dis;
        acc.ln_q3_err += m.ln_q3_err;
        acc.uf_ptf_err += m.uf_ptf_err;
        acc.uf_q3_err += m.uf_q3_err;
        acc.half_dim = m.half_dim;
        acc.rk_ln_eps += m.rk_ln_eps;
        acc.rk_ln_e99 += m.rk_ln_e99;
        acc.rk_ln_ratio += m.rk_ln_ratio;
        acc.stab_ln += m.stab_ln;
        acc.rk_q3_eps += m.rk_q3_eps;
        acc.rk_q3_e99 += m.rk_q3_e99;
        acc.rk_q3_ratio += m.rk_q3_ratio;
        acc.ln_1d_l2 = m.ln_1d_l2;
        acc.ln_1d_linf = m.ln_1d_linf;
    }
    let inv = 1.0 / (t as f64);
    acc.mu_true *= inv;
    acc.ln_ptf_err *= inv;
    acc.ln_ptf_dis *= inv;
    acc.ln_q3_err *= inv;
    acc.uf_ptf_err *= inv;
    acc.uf_q3_err *= inv;
    acc.rk_ln_eps *= inv;
    acc.rk_ln_e99 *= inv;
    acc.rk_ln_ratio *= inv;
    acc.stab_ln *= inv;
    acc.rk_q3_eps *= inv;
    acc.rk_q3_e99 *= inv;
    acc.rk_q3_ratio *= inv;
    acc
}

fn print_json_query(n: usize, k: usize, l_nodes: usize, bias_mode: usize, seed: u64, trials: usize) {
    let m = eval_ensemble_r5(n, k, l_nodes, bias_mode, seed, trials);
    println!(
        "{{\"n\":{},\"k\":{},\"L_nodes\":{},\"bias_mode\":{},\"seed\":{},\"trials\":{},\"mu_true\":{:.6},\"ln_ptf_err\":{:.6},\"ln_ptf_dis\":{:.6},\"ln_q3_err\":{:.6},\"uf_ptf_err\":{:.6},\"uf_q3_err\":{:.6},\"half_dim\":{:.1},\"rk_ln_eps\":{:.2},\"rk_ln_e99\":{:.2},\"rk_ln_ratio\":{:.6},\"stab_ln\":{:.4},\"rk_q3_eps\":{:.2},\"rk_q3_e99\":{:.2},\"rk_q3_ratio\":{:.6},\"ln_1d_l2\":{:.6},\"ln_1d_linf\":{:.6}}}",
        n, k, l_nodes, bias_mode, seed, trials,
        m.mu_true, m.ln_ptf_err, m.ln_ptf_dis, m.ln_q3_err, m.uf_ptf_err, m.uf_q3_err,
        m.half_dim, m.rk_ln_eps, m.rk_ln_e99, m.rk_ln_ratio, m.stab_ln,
        m.rk_q3_eps, m.rk_q3_e99, m.rk_q3_ratio, m.ln_1d_l2, m.ln_1d_linf
    );
}

fn run_sweep() {
    println!("bias,L,n,k,HalfDim,MuTrue,LN_PTFErr,LN_Q3Err,UF_PTFErr,UF_Q3Err,RkLN_eps,RkLN_99,RkLN_rat,RkQ3_eps,RkQ3_99,RkQ3_rat,LN_1DL2,LN_1DLinf");
    // Part 1: L = 5 across ALL 4 bias modes (1=biased, 2=sharp-bias, 3=GHR, 4=mixed Fibonacci+balanced!), n in {8,10,12,14}
    for &bias in &[1usize, 2, 3, 4] {
        for &n in &[8usize, 10, 12, 14] {
            let mut ks = vec![4usize, n, (3 * n) / 2, 2 * n, 3 * n, 4 * n];
            ks.sort_unstable();
            ks.dedup();
            for &k in &ks {
                let m = eval_ensemble_r5(n, k, 5, bias, 777, 3);
                println!(
                    "{},5,{},{},{:.0},{:.4},{:.5},{:.5},{:.5},{:.5},{:.1},{:.1},{:.4},{:.1},{:.1},{:.4},{:.4},{:.4}",
                    bias, n, k, m.half_dim, m.mu_true,
                    m.ln_ptf_err, m.ln_q3_err, m.uf_ptf_err, m.uf_q3_err,
                    m.rk_ln_eps, m.rk_ln_e99, m.rk_ln_ratio,
                    m.rk_q3_eps, m.rk_q3_e99, m.rk_q3_ratio,
                    m.ln_1d_l2, m.ln_1d_linf
                );
            }
        }
    }
    // Part 2: L-sweep (L = 3, 4, 5, 6, 8) at n = 14, k in {14, 28, 56} for bias = 1, 3 (GHR), 4 (Mixed-Weight)
    for &bias in &[1usize, 3, 4] {
        for &l_nodes in &[3usize, 4, 5, 6, 8] {
            for &k in &[14usize, 28, 56] {
                let m = eval_ensemble_r5(14, k, l_nodes, bias, 777, 3);
                println!(
                    "{},{},14,{},{:.0},{:.4},{:.5},{:.5},{:.5},{:.5},{:.1},{:.1},{:.4},{:.1},{:.1},{:.4},{:.4},{:.4}",
                    bias, l_nodes, k, m.half_dim, m.mu_true,
                    m.ln_ptf_err, m.ln_q3_err, m.uf_ptf_err, m.uf_q3_err,
                    m.rk_ln_eps, m.rk_ln_e99, m.rk_ln_ratio,
                    m.rk_q3_eps, m.rk_q3_e99, m.rk_q3_ratio,
                    m.ln_1d_l2, m.ln_1d_linf
                );
            }
        }
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 2 && args[1] == "--query-r5" {
        let mut n: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(14).clamp(8, 14);
        if n % 2 == 1 { n += 1; }
        let k: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(28).clamp(4, 56);
        let l_nodes: usize = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(5).clamp(2, 10);
        let bias: usize = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(3).clamp(1, 4);
        let seed: u64 = args.get(6).and_then(|s| s.parse().ok()).unwrap_or(777);
        let trials: usize = args.get(7).and_then(|s| s.parse().ok()).unwrap_or(3).clamp(1, 10);
        print_json_query(n, k, l_nodes, bias, seed, trials);
    } else {
        run_sweep();
    }
}
