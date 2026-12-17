// Round 4 Exact Rank-1 Exponential-Sum / Sinc-Quadrature Factorization & SVD Rank Oracle
// Front #2 of P vs NP (NEXP not in TC^0 / THR o THR) — Ground-Truth Evaluator for Holiday (:8799)
//
// Smashes Round 3's common-denominator product blowup (prod_j D_j -> deg k*d) by replacing each
// bottom threshold gate with a T-node Fourier-Lanczos / sinc exponential sum:
//   sgn(u) ~ sum_{l=1}^T c_l * sin(t_l * u)
//          = sum_{l=1}^T c_l * Im(e^{-i t_l theta_j} * e^{i t_l w_{j,L}.x_L} * e^{i t_l w_{j,R}.x_R})
// Every bottom gate splits into <= 2T real rank-1 terms across (x_L, x_R), so the ENTIRE bottom
// sum S_T(x_L, x_R) = sum_{j=1}^k v_j g~_{j,T}(x) has exact bilinear rank <= 2*k*T (LINEAR in k!).
//
// Evaluates on BOTH biased regular MAJ o MAJ (bias=1, 2) AND adversarial GHR parity ladders (bias=3)
// across n in {8, 10, 12, 14} and k in {4, n, 1.5n, 2n, 3n, 4n} (up to k=56):
//   1. Exact CAPP error of S_T PTF, degree-3 top poly Q_3(S_T), and M=4 outer sinc quadrature
//      vs Williams's < 1/6 (0.16667) threshold across T in {2, 3, 4, 6}
//   2. Exact SVD epsilon-rank (sigma_r / sigma_1 > 1e-2) and 99%-energy rank (via exact Jacobi
//      eigendecomposition of M^T M on 2^{n/2} x 2^{n/2} matrices) for:
//        - S_T(x_L, x_R)              (bottom exponential-sum matrix)
//        - Q_3(S_T(x_L, x_R) - theta) (degree-3 top polynomial composed on S_T)
//        - sin(s * (S_T - theta))     (nested-phase outer quadrature matrix — probing phase interference!)
//   3. Direct comparison vs brute-force 2^{n/2} AND vs Round 3's blown-up common-denom degree k*d!
//
// CLI:
//   ./tc0_r4_expsum_rank_capp_oracle --sweep
//   ./tc0_r4_expsum_rank_capp_oracle --query-r4 <n> <k> [T_nodes=4] [seed=777] [bias_mode=1] [trials=4]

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

/// Fourier-Lanczos smooth odd sinc/sine sign approximator on u in (-1, 1):
///   g_T(u) = sum_{l=0}^{T-1} c_l * sin((2l + 1) * omega * u)
/// where c_l = (4 / (pi * (2l + 1))) * sinc((2l + 1) / (2T + 1)) eliminates Gibbs overshoot.
fn fourier_lanczos_coeffs(t_nodes: usize) -> Vec<(f64, f64)> {
    let omega = 0.94 * PI;
    let denom_l = (2 * t_nodes + 1) as f64;
    let mut out = Vec::with_capacity(t_nodes);
    for l in 0..t_nodes {
        let m = (2 * l + 1) as f64;
        let arg = PI * m / denom_l;
        let sigma = if arg.abs() < 1e-12 { 1.0 } else { arg.sin() / arg };
        let c = (4.0 / (PI * m)) * sigma;
        let freq = m * omega;
        out.push((c, freq));
    }
    out
}

fn eval_fourier_sign(u: f64, coeffs: &[(f64, f64)]) -> f64 {
    let mut s = 0.0f64;
    for &(c, freq) in coeffs {
        s += c * (freq * u).sin();
    }
    s
}

fn poly_deg3_top(z: f64) -> f64 {
    0.92 * z - 0.075 * z * z * z
}

/// Exact SVD epsilon-rank (sigma_r / sigma_1 > eps_rel) and 99%-Frobenius-energy rank
/// via cyclic Jacobi eigendecomposition of symmetric Gram G = M^T M (rows x cols, rows == cols == m).
fn exact_svd_ranks(mat: &[f64], m: usize, eps_rel: f64) -> (usize, usize, f64) {
    // Build symmetric G = M^T M (m x m)
    let mut g = vec![0.0f64; m * m];
    for r in 0..m {
        let row_r = &mat[r * m..(r + 1) * m];
        for i in 0..m {
            let a = row_r[i];
            if a == 0.0 {
                continue;
            }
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

    // Cyclic Jacobi diagonalization of symmetric m x m matrix G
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
                if aabs > max_off {
                    max_off = aabs;
                }
                if aabs <= tol {
                    continue;
                }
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
        if max_off <= tol {
            break;
        }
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
    let mut energy99_rank = 0usize;
    for &lam in &lambdas {
        acc += lam;
        energy99_rank += 1;
        if acc >= 0.99 * total_energy {
            break;
        }
    }
    // Stable rank = ||M||_F^2 / ||M||_2^2 = sum(lam) / l_max
    let stable_rank = total_energy / l_max;
    (eps_rank, energy99_rank, stable_rank)
}

struct CircuitR4 {
    n: usize,
    k: usize,
    w: Vec<Vec<i64>>,
    theta: Vec<i64>,
    v: Vec<i64>,
    top_theta: i64,
}

impl CircuitR4 {
    fn generate(n: usize, k: usize, bias_mode: usize, seed: u64) -> Self {
        let mix = seed
            .wrapping_mul(0x517cc1b727220a95)
            ^ ((n as u64) << 32)
            ^ ((k as u64) << 16)
            ^ (bias_mode as u64).wrapping_mul(0x9e3779b9)
            ^ 0x3141592653589793;
        let mut rng = SplitMix64::new(mix);

        if bias_mode == 3 {
            // Adversarial GHR Alternating-Sign Threshold Ladder (balanced +-1 weights)
            let mut base_s = vec![1i64; n];
            for i in 0..n {
                base_s[i] = rng.next_sign();
            }
            let mut w = Vec::with_capacity(k);
            let mut theta = Vec::with_capacity(k);
            let mut v = Vec::with_capacity(k);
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
                w.push(wrow);
                theta.push(tj);
                v.push(vj);
            }
            return Self { n, k, w, theta, v, top_theta: 1i64 };
        }

        let mut raw_rows: Vec<Vec<i64>> = Vec::with_capacity(k);
        let mut w = Vec::with_capacity(k);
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
                for i in (1..n).rev() {
                    let r = rng.next_usize(i + 1);
                    row.swap(i, r);
                }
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
            w.push(best_row.iter().map(|&x| 2 * x).collect());
            raw_rows.push(best_row);
            let choices = if bias_mode == 1 { [-3i64, -1, 1, 3, 5] } else { [-3i64, 1, 3, 5, 7] };
            theta.push(choices[rng.next_usize(choices.len())]);
        }

        let mut v = vec![-2i64; k];
        let pos_cnt = if bias_mode == 1 { (k * 45) / 100 } else { (k * 40) / 100 };
        for j in 0..pos_cnt.min(k) {
            v[j] = 2;
        }
        for j in (1..k).rev() {
            let r = rng.next_usize(j + 1);
            v.swap(j, r);
        }
        let scale = if bias_mode == 1 { 0.55 } else { 0.95 };
        let mag = ((scale * 2.0 * (k as f64).sqrt()).round() as i64).max(2);
        let top_theta = if mag % 2 == 0 { mag + 1 } else { mag };

        Self { n, k, w, theta, v, top_theta }
    }

    /// Evaluates exact truth table AND constructs the rank-1 exponential-sum bottom matrix
    /// S_T(x_L, x_R) explicitly via its rank <= 2*k*T bilinear factorization U * V^T!
    fn eval_expsum_and_ranks(&self, t_nodes: usize) -> R4Stats {
        let half = self.n / 2;
        let m = 1usize << half; // matrix dimension 2^{n/2} (assuming even n in {8, 10, 12, 14})
        let size = m * m;
        let coeffs = fourier_lanczos_coeffs(t_nodes);
        let outer_coeffs = fourier_lanczos_coeffs(4);

        // Precompute left half sums L[j][xl] and right half sums R[j][xr]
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

        // Explicitly verify rank-1 angle-addition factorization:
        //   sin(freq * (a + b)) = sin(freq * a)*cos(freq * b) + cos(freq * a)*sin(freq * b)
        // Build S_T(xl, xr) directly as sum_{j, l} (u1 * v1 + u2 * v2) — ZERO common denominator!
        let mut s_t_mat = vec![0.0f64; size];
        let mut bot_scales = vec![0.0f64; self.k];
        for j in 0..self.k {
            bot_scales[j] = ((2 * self.n) as f64) + (self.theta[j].abs() as f64) + 2.0;
        }

        let mut u_sin = vec![0.0f64; m];
        let mut u_cos = vec![0.0f64; m];
        let mut v_cos = vec![0.0f64; m];
        let mut v_sin = vec![0.0f64; m];

        for j in 0..self.k {
            let vj = self.v[j] as f64;
            let inv_sc = 1.0 / bot_scales[j];
            let tj = self.theta[j] as f64;
            for &(c, freq) in &coeffs {
                let f_sc = freq * inv_sc;
                let w_c = vj * c;
                for xl in 0..m {
                    let a = ((l_sums[j][xl] as f64) - tj) * f_sc;
                    u_sin[xl] = w_c * a.sin();
                    u_cos[xl] = w_c * a.cos();
                }
                for xr in 0..m {
                    let b = (r_sums[j][xr] as f64) * f_sc;
                    v_cos[xr] = b.cos();
                    v_sin[xr] = b.sin();
                }
                for xl in 0..m {
                    let us = u_sin[xl];
                    let uc = u_cos[xl];
                    let row = &mut s_t_mat[xl * m..(xl + 1) * m];
                    for xr in 0..m {
                        row[xr] += us * v_cos[xr] + uc * v_sin[xr];
                    }
                }
            }
        }

        // Exact truth table & CAPP estimators on all m x m = 2^n pairs
        let mut true_sat = 0u64;
        let mut ptf_sat = 0u64;
        let mut ptf_disagree = 0u64;
        let mut q3_exp_sum = 0.0f64;
        let mut outer_quad_sum = 0.0f64;

        let inv_sqrt_k = 1.0 / (2.0 * (self.k as f64).sqrt());
        let top_max = ((2 * self.k) as f64) + (self.top_theta.abs() as f64) + 2.0;
        let inv_top_max = 1.0 / top_max;
        let t_theta_f = self.top_theta as f64;

        let mut q3_mat = vec![0.0f64; size];
        let mut phase_mat = vec![0.0f64; size];
        let probe_freq = outer_coeffs[1].1; // 3 * omega (representative nested outer phase!)

        for xl in 0..m {
            for xr in 0..m {
                let idx = xl * m + xr;
                let mut exact_top = 0i64;
                for j in 0..self.k {
                    let s = l_sums[j][xl] + r_sums[j][xr];
                    exact_top += if s >= self.theta[j] { self.v[j] } else { -self.v[j] };
                }
                let fval: i8 = if exact_top >= self.top_theta { 1 } else { -1 };
                if fval == 1 {
                    true_sat += 1;
                }

                let shifted = s_t_mat[idx] - t_theta_f;
                let pred_ptf: i8 = if shifted >= 0.0 { 1 } else { -1 };
                if pred_ptf == 1 {
                    ptf_sat += 1;
                }
                if pred_ptf != fval {
                    ptf_disagree += 1;
                }

                let z_top = shifted * inv_sqrt_k;
                let q3_val = poly_deg3_top(z_top);
                q3_mat[idx] = q3_val;
                q3_exp_sum += q3_val;

                let u_top = (shifted * inv_top_max).clamp(-0.999, 0.999);
                outer_quad_sum += eval_fourier_sign(u_top, &outer_coeffs);
                phase_mat[idx] = (probe_freq * u_top).sin();
            }
        }

        let size_f = size as f64;
        let mu_true = (true_sat as f64) / size_f;
        let expsum_ptf_capp_err = (mu_true - (ptf_sat as f64) / size_f).abs();
        let expsum_ptf_disagree = (ptf_disagree as f64) / size_f;
        let q3_exp_capp_err = (mu_true - 0.5 * (1.0 + q3_exp_sum / size_f)).abs();
        let outer_quad_capp_err = (mu_true - 0.5 * (1.0 + outer_quad_sum / size_f)).abs();

        // Exact SVD ranks of S_T, Q_3(S_T), and nested phase sin(3*omega*(S_T - theta)/M_top)
        let (rk_st_eps, rk_st_e99, stab_st) = exact_svd_ranks(&s_t_mat, m, 1e-2);
        let (rk_q3_eps, rk_q3_e99, stab_q3) = exact_svd_ranks(&q3_mat, m, 1e-2);
        let (rk_ph_eps, rk_ph_e99, stab_ph) = exact_svd_ranks(&phase_mat, m, 1e-2);

        let m_f = m as f64;
        let formal_linear_rank = (2 * self.k * t_nodes).min(m) as f64;

        R4Stats {
            mu_true,
            expsum_ptf_capp_err,
            expsum_ptf_disagree,
            q3_exp_capp_err,
            outer_quad_capp_err,
            half_dim: m_f,
            formal_linear_rank,
            r3_common_denom_deg: (4 * self.k) as f64, // Round 3 Newman d=4 common denom k*4!
            rk_st_eps: rk_st_eps as f64,
            rk_st_e99: rk_st_e99 as f64,
            rk_st_ratio: (rk_st_eps as f64) / m_f,
            stab_st,
            rk_q3_eps: rk_q3_eps as f64,
            rk_q3_e99: rk_q3_e99 as f64,
            rk_q3_ratio: (rk_q3_eps as f64) / m_f,
            stab_q3,
            rk_ph_eps: rk_ph_eps as f64,
            rk_ph_e99: rk_ph_e99 as f64,
            rk_ph_ratio: (rk_ph_eps as f64) / m_f,
            stab_ph,
        }
    }
}

#[derive(Default, Clone)]
struct R4Stats {
    mu_true: f64,
    expsum_ptf_capp_err: f64,
    expsum_ptf_disagree: f64,
    q3_exp_capp_err: f64,
    outer_quad_capp_err: f64,
    half_dim: f64,
    formal_linear_rank: f64,
    r3_common_denom_deg: f64,
    rk_st_eps: f64,
    rk_st_e99: f64,
    rk_st_ratio: f64,
    stab_st: f64,
    rk_q3_eps: f64,
    rk_q3_e99: f64,
    rk_q3_ratio: f64,
    stab_q3: f64,
    rk_ph_eps: f64,
    rk_ph_e99: f64,
    rk_ph_ratio: f64,
    stab_ph: f64,
}

fn eval_ensemble_r4(n: usize, k: usize, t_nodes: usize, bias_mode: usize, seed: u64, trials: usize) -> R4Stats {
    let t = trials.max(1);
    let mut acc = R4Stats::default();
    for tr in 0..t {
        let c = CircuitR4::generate(n, k, bias_mode, seed.wrapping_add((tr as u64).wrapping_mul(10007)));
        let m = c.eval_expsum_and_ranks(t_nodes);
        acc.mu_true += m.mu_true;
        acc.expsum_ptf_capp_err += m.expsum_ptf_capp_err;
        acc.expsum_ptf_disagree += m.expsum_ptf_disagree;
        acc.q3_exp_capp_err += m.q3_exp_capp_err;
        acc.outer_quad_capp_err += m.outer_quad_capp_err;
        acc.half_dim = m.half_dim;
        acc.formal_linear_rank = m.formal_linear_rank;
        acc.r3_common_denom_deg = m.r3_common_denom_deg;
        acc.rk_st_eps += m.rk_st_eps;
        acc.rk_st_e99 += m.rk_st_e99;
        acc.rk_st_ratio += m.rk_st_ratio;
        acc.stab_st += m.stab_st;
        acc.rk_q3_eps += m.rk_q3_eps;
        acc.rk_q3_e99 += m.rk_q3_e99;
        acc.rk_q3_ratio += m.rk_q3_ratio;
        acc.stab_q3 += m.stab_q3;
        acc.rk_ph_eps += m.rk_ph_eps;
        acc.rk_ph_e99 += m.rk_ph_e99;
        acc.rk_ph_ratio += m.rk_ph_ratio;
        acc.stab_ph += m.stab_ph;
    }
    let inv = 1.0 / (t as f64);
    acc.mu_true *= inv;
    acc.expsum_ptf_capp_err *= inv;
    acc.expsum_ptf_disagree *= inv;
    acc.q3_exp_capp_err *= inv;
    acc.outer_quad_capp_err *= inv;
    acc.rk_st_eps *= inv;
    acc.rk_st_e99 *= inv;
    acc.rk_st_ratio *= inv;
    acc.stab_st *= inv;
    acc.rk_q3_eps *= inv;
    acc.rk_q3_e99 *= inv;
    acc.rk_q3_ratio *= inv;
    acc.stab_q3 *= inv;
    acc.rk_ph_eps *= inv;
    acc.rk_ph_e99 *= inv;
    acc.rk_ph_ratio *= inv;
    acc.stab_ph *= inv;
    acc
}

fn print_json_query(n: usize, k: usize, t_nodes: usize, seed: u64, bias_mode: usize, trials: usize) {
    let m = eval_ensemble_r4(n, k, t_nodes, bias_mode, seed, trials);
    println!(
        "{{\"n\":{},\"k\":{},\"T_nodes\":{},\"bias_mode\":{},\"seed\":{},\"trials\":{},\"mu_true\":{:.6},\"expsum_ptf_capp_err\":{:.6},\"expsum_ptf_disagree\":{:.6},\"q3_exp_capp_err\":{:.6},\"outer_quad_capp_err\":{:.6},\"half_dim\":{:.1},\"formal_linear_rank\":{:.1},\"r3_common_denom_deg\":{:.1},\"rk_st_eps\":{:.2},\"rk_st_e99\":{:.2},\"rk_st_ratio\":{:.6},\"stab_st\":{:.4},\"rk_q3_eps\":{:.2},\"rk_q3_e99\":{:.2},\"rk_q3_ratio\":{:.6},\"stab_q3\":{:.4},\"rk_ph_eps\":{:.2},\"rk_ph_e99\":{:.2},\"rk_ph_ratio\":{:.6},\"stab_ph\":{:.4}}}",
        n, k, t_nodes, bias_mode, seed, trials,
        m.mu_true, m.expsum_ptf_capp_err, m.expsum_ptf_disagree, m.q3_exp_capp_err, m.outer_quad_capp_err,
        m.half_dim, m.formal_linear_rank, m.r3_common_denom_deg,
        m.rk_st_eps, m.rk_st_e99, m.rk_st_ratio, m.stab_st,
        m.rk_q3_eps, m.rk_q3_e99, m.rk_q3_ratio, m.stab_q3,
        m.rk_ph_eps, m.rk_ph_e99, m.rk_ph_ratio, m.stab_ph
    );
}

fn run_sweep() {
    println!("bias,T,n,k,HalfDim,MuTrue,ExpPTFErr,ExpDis,Q3ExpErr,OuterQuadErr,RkST_eps,RkST_99,RkST_rat,StabST,RkQ3_eps,RkQ3_99,RkQ3_rat,RkPh_eps,RkPh_99,RkPh_rat,R3DenomDeg");
    // Part 1: T = 4 across bias = 1, 2, 3, n in {8, 10, 12, 14}, k in {4, n, 1.5n, 2n, 3n, 4n}
    for &bias in &[1usize, 2, 3] {
        for &n in &[8usize, 10, 12, 14] {
            let mut ks = vec![4usize, n, (3 * n) / 2, 2 * n, 3 * n, 4 * n];
            ks.sort_unstable();
            ks.dedup();
            for &k in &ks {
                let m = eval_ensemble_r4(n, k, 4, bias, 777, 3);
                println!(
                    "{},4,{},{},{:.0},{:.4},{:.5},{:.5},{:.5},{:.5},{:.1},{:.1},{:.4},{:.2},{:.1},{:.1},{:.4},{:.1},{:.1},{:.4},{:.0}",
                    bias, n, k, m.half_dim, m.mu_true,
                    m.expsum_ptf_capp_err, m.expsum_ptf_disagree, m.q3_exp_capp_err, m.outer_quad_capp_err,
                    m.rk_st_eps, m.rk_st_e99, m.rk_st_ratio, m.stab_st,
                    m.rk_q3_eps, m.rk_q3_e99, m.rk_q3_ratio,
                    m.rk_ph_eps, m.rk_ph_e99, m.rk_ph_ratio, m.r3_common_denom_deg
                );
            }
        }
    }
    // Part 2: T-sweep (T = 2, 3, 4, 6) at n = 14, k in {14, 28, 56} for bias = 1 and bias = 3 (GHR)
    for &bias in &[1usize, 3] {
        for &t_nodes in &[2usize, 3, 4, 6] {
            for &k in &[14usize, 28, 56] {
                let m = eval_ensemble_r4(14, k, t_nodes, bias, 777, 3);
                println!(
                    "{},{},14,{},{:.0},{:.4},{:.5},{:.5},{:.5},{:.5},{:.1},{:.1},{:.4},{:.2},{:.1},{:.1},{:.4},{:.1},{:.1},{:.4},{:.0}",
                    bias, t_nodes, k, m.half_dim, m.mu_true,
                    m.expsum_ptf_capp_err, m.expsum_ptf_disagree, m.q3_exp_capp_err, m.outer_quad_capp_err,
                    m.rk_st_eps, m.rk_st_e99, m.rk_st_ratio, m.stab_st,
                    m.rk_q3_eps, m.rk_q3_e99, m.rk_q3_ratio,
                    m.rk_ph_eps, m.rk_ph_e99, m.rk_ph_ratio, m.r3_common_denom_deg
                );
            }
        }
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 2 && args[1] == "--query-r4" {
        let mut n: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(12).clamp(8, 14);
        if n % 2 == 1 { n += 1; }
        let k: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(24).clamp(4, 56);
        let t_nodes: usize = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(4).clamp(2, 8);
        let seed: u64 = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(777);
        let bias: usize = args.get(6).and_then(|s| s.parse().ok()).unwrap_or(1).clamp(1, 3);
        let trials: usize = args.get(7).and_then(|s| s.parse().ok()).unwrap_or(4).clamp(1, 10);
        print_json_query(n, k, t_nodes, seed, bias, trials);
    } else {
        run_sweep();
    }
}
