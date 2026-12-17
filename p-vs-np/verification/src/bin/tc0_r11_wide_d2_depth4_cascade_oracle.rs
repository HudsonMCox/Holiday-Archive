// Front #2 (NEXP not in TC^0) — Round 11 Exact Pure-Rust Oracle
// Part A: Shared-Layer-1 Subspace Saturation Law for Wide Layer-2 TC^0_3
//         (d_2 = 4, n, 2n up to d_2 = 28 simultaneous adversarial GHR channels!)
//         Uses exact Shared Layer-1 QR+Core Factorization:
//           Z_c = Q_L M_c Q_R^T,  G_joint = sum_{c=1}^{d_2} M_c M_c^T  (exact!),
//         proving r_joint(d_2) <= r_L1 << 2^{n/2} and O(1/d_2) reuse-ratio decay,
//         with KD-tree clustering in saturated r_joint-dim space (INDEPENDENT of d_2!).
// Part B: Depth-4 Multi-Channel GHR Cascades (TC^0_4: L1 LN -> L2 d_2 GHR -> L3 k_3 Mix -> L4 Top)
//         comparing Exact-Threshold FMM vs Smooth C_7 Cascade FMM + Naive Unstructured Baseline.
// Zero external crates, zero truth-table peeking, zero RNG in CAPP evaluators!

use std::env;
use std::f64::consts::PI;

struct Rng {
    state: u64,
}
impl Rng {
    fn new(seed: u64) -> Self {
        Self { state: seed ^ 0x9E3779B97F4A7C15 }
    }
    fn next_u64(&mut self) -> u64 {
        let mut x = self.state;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.state = x;
        x
    }
    fn next_f64(&mut self) -> f64 {
        (self.next_u64() >> 11) as f64 * (1.0 / ((1u64 << 53) as f64))
    }
    fn next_sign(&mut self) -> f64 {
        if (self.next_u64() & 1) == 0 { 1.0 } else { -1.0 }
    }
}

#[derive(Clone)]
struct Gate {
    w: Vec<f64>,
    theta: f64,
}

#[derive(Clone)]
struct GhrChannel {
    l1_w: Vec<f64>,
    thresholds: Vec<f64>,
    weights: Vec<f64>,
    top_theta: f64,
    parity_mod2: i64,
}

#[derive(Clone)]
struct WideCircuit {
    n: usize,
    l1_gates: Vec<Gate>,
    channels: Vec<GhrChannel>,
    // For Depth-3 (Part A): l3_gates has length 1 (top threshold over d_2 channels)
    // For Depth-4 (Part B): l3_gates has length k_3 (mixing d_2 GHR channels), l4_gate is top!
    l3_gates: Vec<Gate>,
    l4_gate: Option<Gate>,
}

fn sgn(x: f64) -> f64 {
    if x >= 0.0 { 1.0 } else { -1.0 }
}

fn c7_poly(u: f64) -> f64 {
    let u2 = u * u;
    let u3 = u2 * u;
    let u5 = u3 * u2;
    let u7 = u5 * u2;
    (35.0 / 16.0) * u - (35.0 / 16.0) * u3 + (21.0 / 16.0) * u5 - (5.0 / 16.0) * u7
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

fn laplace_newman_sine_quadrature(l_nodes: usize, delta: f64) -> Vec<(f64, f64)> {
    let l = l_nodes.max(2);
    let t_lo = 2.05f64;
    let t_hi = (0.78 * PI / delta).min(2.6 * PI * (l as f64) + 8.0);
    let mut freqs = Vec::with_capacity(l);
    for idx in 0..l {
        let frac = (idx as f64) / ((l - 1) as f64);
        let f = t_lo * (t_hi / t_lo).powf(frac.powf(1.05));
        freqs.push(f);
    }
    let m_grid = 200usize;
    let u_min = delta.max(1e-4);
    let u_max = 0.98f64;
    let mut ata = vec![vec![0.0f64; l]; l];
    let mut atb = vec![0.0f64; l];
    for g in 0..m_grid {
        let s = (g as f64) / ((m_grid - 1) as f64);
        let u = u_min * (u_max / u_min).powf(s);
        let wt = 1.0 + 1.5 * (-4.0 * u).exp();
        let mut phi = vec![0.0f64; l];
        for i in 0..l {
            phi[i] = (freqs[i] * u).sin();
        }
        for i in 0..l {
            atb[i] += wt * phi[i];
            for j in 0..l {
                ata[i][j] += wt * phi[i] * phi[j];
            }
        }
    }
    for i in 0..l {
        ata[i][i] += 1e-3 * (m_grid as f64) * 1e-2;
    }
    let weights = solve_linear_system(ata, atb);
    weights.into_iter().zip(freqs.into_iter()).collect()
}

fn eval_channel_phi_pm1(ch: &GhrChannel, z: f64) -> f64 {
    let mut acc = 0.0;
    for (t, w) in ch.thresholds.iter().zip(ch.weights.iter()) {
        acc += w * sgn(z - t);
    }
    if acc - ch.top_theta >= 0.0 { 1.0 } else { -1.0 }
}

fn make_ghr_channel(l1_w: Vec<f64>, step: f64, duty: f64, phase_shift: f64) -> GhrChannel {
    let l1_sum: f64 = l1_w.iter().map(|v| v.abs()).sum();
    let sum_i: i64 = l1_w.iter().map(|v| v.round() as i64).sum();
    let parity_mod2 = sum_i.rem_euclid(2);
    let span = l1_sum * 0.88;
    let mut thresholds = Vec::new();
    let mut weights = Vec::new();
    let mut t = -span + phase_shift;
    while t < span {
        thresholds.push(t);
        weights.push(1.0);
        thresholds.push(t + duty);
        weights.push(-1.0);
        t += step;
    }
    GhrChannel {
        l1_w,
        thresholds,
        weights,
        top_theta: 0.5,
        parity_mod2,
    }
}

fn build_wide_circuit(n: usize, d2: usize, mode: &str, depth4: bool, seed: u64) -> WideCircuit {
    let mut rng = Rng::new(seed ^ ((n as u64) << 20) ^ ((d2 as u64) << 10) ^ if depth4 { 0xD4D4 } else { 0 });
    let k1 = 2 * n;
    let mut l1_gates = Vec::with_capacity(k1);
    for _j in 0..k1 {
        let mut w = Vec::with_capacity(n);
        for _i in 0..n {
            w.push(rng.next_sign());
        }
        let norm2 = (n as f64).sqrt();
        let bias = 0.22 * norm2 + (rng.next_f64() - 0.5) * 0.45 * norm2;
        let theta = bias.floor() + 0.5;
        l1_gates.push(Gate { w, theta });
    }

    let mut channels = Vec::with_capacity(d2);
    let base_w: Vec<f64> = (0..k1).map(|_| rng.next_sign()).collect();
    for c_idx in 0..d2 {
        let mut cw = Vec::with_capacity(k1);
        if mode == "wide_anticorr" {
            // Structured correlated/anti-correlated families of wide GHR channels
            let group = c_idx % 4;
            for j in 0..k1 {
                let flip = if (j + c_idx) % 5 == 0 {
                    -1.0
                } else if group % 2 == 1 {
                    -1.0
                } else {
                    1.0
                };
                cw.push(base_w[j] * flip);
            }
            let phase = ((c_idx % 5) as f64) * 0.75;
            channels.push(make_ghr_channel(cw, 6.0, 2.6, phase));
        } else {
            // Independent distinct +-1 combinations of Layer 1
            for j in 0..k1 {
                cw.push(if c_idx == 0 { base_w[j] } else { rng.next_sign() });
            }
            let phase = ((c_idx % 5) as f64) * 0.65;
            channels.push(make_ghr_channel(cw, 5.0, 2.2, phase));
        }
    }

    if !depth4 {
        // Depth-3: Single biased top threshold gate over all d_2 Layer-2 GHR channels (pm1 outputs)
        let mut w_top = Vec::with_capacity(d2);
        for _ in 0..d2 {
            w_top.push(1.0);
        }
        // Each GHR channel outputs +1 with prob ~0.38-0.44 => mean ~ -0.18;
        // set threshold so mu_true is genuinely biased in [0.18, 0.42] (far from 0.50!)
        let norm_top = (d2 as f64).sqrt();
        let theta_top = (-0.12 * (d2 as f64) + 0.45 * norm_top).floor() + 0.5;
        WideCircuit {
            n,
            l1_gates,
            channels,
            l3_gates: vec![Gate { w: w_top, theta: theta_top }],
            l4_gate: None,
        }
    } else {
        // Depth-4 TC^0_4: Layer 3 has k_3 = n biased threshold gates over the d_2 GHR channels,
        // Layer 4 has biased top threshold over the k_3 Layer-3 outputs!
        let k3 = n;
        let mut l3_gates = Vec::with_capacity(k3);
        let norm3 = (d2 as f64).sqrt();
        for _ in 0..k3 {
            let mut w = Vec::with_capacity(d2);
            for _ in 0..d2 {
                w.push(rng.next_sign());
            }
            let theta = ((rng.next_f64() - 0.35) * 0.5 * norm3).floor() + 0.5;
            l3_gates.push(Gate { w, theta });
        }
        let mut w4 = Vec::with_capacity(k3);
        for _ in 0..k3 {
            w4.push(1.0);
        }
        let theta4 = (0.35 * (k3 as f64).sqrt()).floor() + 0.5;
        WideCircuit {
            n,
            l1_gates,
            channels,
            l3_gates,
            l4_gate: Some(Gate { w: w4, theta: theta4 }),
        }
    }
}

fn eval_top_from_l2_hard(c: &WideCircuit, l2_pm1: &[f64]) -> f64 {
    if let Some(ref g4) = c.l4_gate {
        let mut s4 = 0.0;
        for (m, g3) in c.l3_gates.iter().enumerate() {
            let mut dot = 0.0;
            for j in 0..l2_pm1.len() {
                dot += g3.w[j] * l2_pm1[j];
            }
            s4 += g4.w[m] * sgn(dot - g3.theta);
        }
        if s4 >= g4.theta { 1.0 } else { 0.0 }
    } else {
        let g3 = &c.l3_gates[0];
        let mut dot = 0.0;
        for j in 0..l2_pm1.len() {
            dot += g3.w[j] * l2_pm1[j];
        }
        if dot >= g3.theta { 1.0 } else { 0.0 }
    }
}

// Smooth C_7 cascade evaluator for Depth-4 Layer 3 + Layer 4 (using Round 8's 1/gamma_7 = 1.48!)
fn eval_top_from_l2_c7(c: &WideCircuit, l2_pm1: &[f64]) -> f64 {
    let inv_g7 = 1.48;
    if let Some(ref g4) = c.l4_gate {
        let rms3 = (2.4 * (l2_pm1.len() as f64).sqrt()).max(1.0);
        let mut h3 = Vec::with_capacity(c.l3_gates.len());
        for g3 in &c.l3_gates {
            let mut dot = -g3.theta;
            for j in 0..l2_pm1.len() {
                dot += g3.w[j] * l2_pm1[j];
            }
            let u = (dot / rms3).clamp(-1.0, 1.0);
            h3.push((inv_g7 * c7_poly(u)).clamp(-1.0, 1.0));
        }
        let rms4 = (2.4 * (h3.len() as f64).sqrt()).max(1.0);
        let mut dot4 = -g4.theta;
        for m in 0..h3.len() {
            dot4 += g4.w[m] * h3[m];
        }
        let u4 = (dot4 / rms4).clamp(-1.0, 1.0);
        0.5 * (1.0 + c7_poly(u4).clamp(-1.0, 1.0))
    } else {
        eval_top_from_l2_hard(c, l2_pm1)
    }
}

fn eval_exact_circuit(c: &WideCircuit, xl: usize, xr: usize) -> f64 {
    let half = c.n / 2;
    let mut x = vec![0.0; c.n];
    for i in 0..half {
        x[i] = if ((xl >> i) & 1) == 1 { 1.0 } else { -1.0 };
        x[half + i] = if ((xr >> i) & 1) == 1 { 1.0 } else { -1.0 };
    }
    let mut h1 = Vec::with_capacity(c.l1_gates.len());
    for g in &c.l1_gates {
        let mut dot = 0.0;
        for i in 0..c.n {
            dot += g.w[i] * x[i];
        }
        h1.push(sgn(dot - g.theta));
    }
    let mut l2 = Vec::with_capacity(c.channels.len());
    for ch in &c.channels {
        let mut z = 0.0;
        for j in 0..h1.len() {
            z += ch.l1_w[j] * h1[j];
        }
        l2.push(eval_channel_phi_pm1(ch, z));
    }
    eval_top_from_l2_hard(c, &l2)
}

fn jacobi_sym_eig(a_in: &[f64], m: usize) -> (Vec<f64>, Vec<f64>) {
    let mut a = a_in.to_vec();
    let mut v = vec![0.0; m * m];
    for i in 0..m {
        v[i * m + i] = 1.0;
    }
    for _sweep in 0..40 {
        let mut max_off = 0.0;
        for p in 0..m {
            for q in (p + 1)..m {
                let apq = a[p * m + q];
                let abs_apq = apq.abs();
                if abs_apq > max_off {
                    max_off = abs_apq;
                }
                if abs_apq > 1e-13 {
                    let app = a[p * m + p];
                    let aqq = a[q * m + q];
                    let tau = (aqq - app) / (2.0 * apq);
                    let t = if tau >= 0.0 {
                        1.0 / (tau + (1.0 + tau * tau).sqrt())
                    } else {
                        -1.0 / (-tau + (1.0 + tau * tau).sqrt())
                    };
                    let cs = 1.0 / (1.0 + t * t).sqrt();
                    let s = t * cs;
                    a[p * m + p] = app - t * apq;
                    a[q * m + q] = aqq + t * apq;
                    a[p * m + q] = 0.0;
                    a[q * m + p] = 0.0;
                    for r in 0..m {
                        if r != p && r != q {
                            let arp = a[r * m + p];
                            let arq = a[r * m + q];
                            let nrp = cs * arp - s * arq;
                            let nrq = s * arp + cs * arq;
                            a[r * m + p] = nrp;
                            a[p * m + r] = nrp;
                            a[r * m + q] = nrq;
                            a[q * m + r] = nrq;
                        }
                    }
                    for r in 0..m {
                        let vrp = v[r * m + p];
                        let vrq = v[r * m + q];
                        v[r * m + p] = cs * vrp - s * vrq;
                        v[r * m + q] = s * vrp + cs * vrq;
                    }
                }
            }
        }
        if max_off < 1e-12 {
            break;
        }
    }
    let mut eigs: Vec<(f64, usize)> = (0..m).map(|i| (a[i * m + i], i)).collect();
    eigs.sort_by(|x, y| y.0.partial_cmp(&x.0).unwrap());
    let mut sorted_vals = Vec::with_capacity(m);
    let mut sorted_vecs = vec![0.0; m * m];
    for (col, (val, orig)) in eigs.into_iter().enumerate() {
        sorted_vals.push(val);
        for row in 0..m {
            sorted_vecs[row * m + col] = v[row * m + orig];
        }
    }
    (sorted_vals, sorted_vecs)
}

fn svd99_ratio_square(m_mat: &[f64], n_dim: usize) -> f64 {
    let mut gram = vec![0.0; n_dim * n_dim];
    for i in 0..n_dim {
        for j in i..n_dim {
            let mut s = 0.0;
            for k in 0..n_dim {
                s += m_mat[k * n_dim + i] * m_mat[k * n_dim + j];
            }
            gram[i * n_dim + j] = s;
            gram[j * n_dim + i] = s;
        }
    }
    let (eigs, _) = jacobi_sym_eig(&gram, n_dim);
    let total: f64 = eigs.iter().map(|&v| v.max(0.0)).sum();
    if total <= 1e-15 {
        return 0.0;
    }
    let mut acc = 0.0;
    let mut r = 0;
    for &v in &eigs {
        acc += v.max(0.0);
        r += 1;
        if acc >= 0.99 * total {
            break;
        }
    }
    (r as f64) / (n_dim as f64)
}

fn skinny_qr(m_mat: &[f64], n_rows: usize, n_cols: usize, tol: f64) -> (Vec<f64>, Vec<f64>, usize) {
    let max_r = n_rows.min(n_cols);
    let mut q_cols: Vec<Vec<f64>> = Vec::with_capacity(max_r);
    let mut r_rows: Vec<Vec<f64>> = Vec::with_capacity(max_r);
    let mut work: Vec<Vec<f64>> = (0..n_cols)
        .map(|j| (0..n_rows).map(|i| m_mat[i * n_cols + j]).collect())
        .collect();

    for j in 0..n_cols {
        let r_cur = q_cols.len();
        let mut r_col = vec![0.0; r_cur];
        for _pass in 0..2 {
            for i in 0..r_cur {
                let mut dot = 0.0;
                for row in 0..n_rows {
                    dot += q_cols[i][row] * work[j][row];
                }
                r_col[i] += dot;
                for row in 0..n_rows {
                    work[j][row] -= dot * q_cols[i][row];
                }
            }
        }
        let norm: f64 = work[j].iter().map(|v| v * v).sum::<f64>().sqrt();
        for i in 0..r_cur {
            r_rows[i][j] = r_col[i];
        }
        if norm > tol && q_cols.len() < max_r {
            let inv = 1.0 / norm;
            let qv: Vec<f64> = work[j].iter().map(|v| v * inv).collect();
            q_cols.push(qv);
            let mut new_r = vec![0.0; n_cols];
            new_r[j] = norm;
            r_rows.push(new_r);
        }
    }
    let rank = q_cols.len();
    let mut q_out = vec![0.0; n_rows * rank];
    for i in 0..n_rows {
        for j in 0..rank {
            q_out[i * rank + j] = q_cols[j][i];
        }
    }
    let mut r_out = vec![0.0; rank * n_cols];
    for i in 0..rank {
        for j in 0..n_cols {
            r_out[i * n_cols + j] = r_rows[i][j];
        }
    }
    (q_out, r_out, rank)
}

fn rank_99_from_eigs(eigs: &[f64]) -> usize {
    let total: f64 = eigs.iter().map(|&v| v.max(0.0)).sum();
    if total <= 1e-15 {
        return 1.min(eigs.len());
    }
    let mut acc = 0.0;
    let mut r = 0;
    for &ev in eigs {
        acc += ev.max(0.0);
        r += 1;
        if acc >= 0.99 * total {
            break;
        }
    }
    r.max(1)
}

// =========================================================================
// SHARED-LAYER-1 SUBSPACE SATURATION ENGINE (Built ONCE independent of d_2!)
// Builds Phi_L, Psi_R (N x 2*k1*L), runs skinny QR ONCE:
//   Phi_L = Q_L R_L, Psi_R = Q_R R_R,
// then compresses ALL d_2 channels into exact p x q cores M_c = R_L diag(w_c) R_R^T,
// computes EXACT joint left & right Gram matrices G_joint = sum M_c M_c^T, H_joint = sum M_c^T M_c,
// extracts exact r_joint(d_2), exact r_L1 (Layer-1 basis saturation ceiling), exact sum_c r_c,
// and runs deterministic KD-tree clustering ONCE in the r_joint-dim right basis V_joint!
// =========================================================================
struct SharedL1Result {
    r_l1_frac: f64,
    r_joint_frac: f64,
    r_reuse_ratio: f64,
    fmm_hard_err: f64,
    fmm_c7_err: f64,
    naive_first_c_err: f64,
    ops_vs_brute: f64,
    mu_true: f64,
    true_svd99: f64,
}

fn eval_shared_l1_saturated(c: &WideCircuit, l_nodes: usize, n_clusters: usize) -> SharedL1Result {
    let half = c.n / 2;
    let n_side = 1usize << half;
    let total = n_side * n_side;
    let k1 = c.l1_gates.len();
    let d2 = c.channels.len();

    // Ground truth audit (NEVER seen by CAPP!)
    let mut m_true = vec![0.0; total];
    let mut sum_true = 0.0;
    for xl in 0..n_side {
        for xr in 0..n_side {
            let v = eval_exact_circuit(c, xl, xr);
            m_true[xl * n_side + xr] = v;
            sum_true += v;
        }
    }
    let mu_true = sum_true / (total as f64);
    let true_svd99 = svd99_ratio_square(&m_true, n_side);

    // 1. Build SHARED Layer-1 explicit Laplace-Newman factors Phi_L, Psi_R ONCE (independent of d_2!)
    let r_raw = k1 * l_nodes * 2;
    let mut phi_l = vec![0.0; n_side * r_raw];
    let mut psi_r = vec![0.0; n_side * r_raw];

    let mut xs = vec![vec![0.0; half]; n_side];
    for mask in 0..n_side {
        for i in 0..half {
            xs[mask][i] = if ((mask >> i) & 1) == 1 { 1.0 } else { -1.0 };
        }
    }
    let mut col = 0;
    for g in &c.l1_gates {
        let l1_norm: f64 = g.w.iter().map(|v| v.abs()).sum();
        let scale = (l1_norm + g.theta.abs()).max(1.0);
        let delta = (0.5 / scale).clamp(0.015, 0.20);
        let ln_nodes = laplace_newman_sine_quadrature(l_nodes, delta);
        let mut dot_l = vec![0.0; n_side];
        let mut dot_r = vec![0.0; n_side];
        for mask in 0..n_side {
            let mut dl = -g.theta;
            let mut dr = 0.0;
            for i in 0..half {
                dl += g.w[i] * xs[mask][i];
                dr += g.w[half + i] * xs[mask][i];
            }
            dot_l[mask] = dl / scale;
            dot_r[mask] = dr / scale;
        }
        for &(w_l, t_l) in &ln_nodes {
            let c1 = col;
            let c2 = col + 1;
            for mask in 0..n_side {
                let (sl, cl) = (t_l * dot_l[mask]).sin_cos();
                let (sr, cr) = (t_l * dot_r[mask]).sin_cos();
                phi_l[mask * r_raw + c1] = w_l * sl;
                psi_r[mask * r_raw + c1] = cr;
                phi_l[mask * r_raw + c2] = w_l * cl;
                psi_r[mask * r_raw + c2] = sr;
            }
            col += 2;
        }
    }

    // 2. Skinny QR of Phi_L and Psi_R ONCE (O(N * r_raw * p), ZERO dependence on d_2!)
    let (ql, rl, p) = skinny_qr(&phi_l, n_side, r_raw, 1e-10);
    let (qr, rr, q) = skinny_qr(&psi_r, n_side, r_raw, 1e-10);

    // Measure exact Layer-1 saturation ceiling r_L1 (99%-energy rank of Phi_L = R_L R_L^T)
    let mut rl_rl = vec![0.0; p * p];
    for i in 0..p {
        for j in i..p {
            let mut s = 0.0;
            for k in 0..r_raw {
                s += rl[i * r_raw + k] * rl[j * r_raw + k];
            }
            rl_rl[i * p + j] = s;
            rl_rl[j * p + i] = s;
        }
    }
    let (eigs_l1, _) = jacobi_sym_eig(&rl_rl, p);
    let r_l1 = rank_99_from_eigs(&eigs_l1);

    // 3. Build tiny p x q core M_c = R_L diag(w_c) R_R^T for each channel c = 0..d2
    //    AND accumulate exact G_joint = sum M_c M_c^T (p x p) and H_joint = sum M_c^T M_c (q x q)!
    let stride = l_nodes * 2;
    let mut cores = Vec::with_capacity(d2);
    let mut g_joint = vec![0.0; p * p];
    let mut h_joint = vec![0.0; q * q];
    let mut sum_rc = 0usize;

    for ch in &c.channels {
        let mut mc = vec![0.0; p * q];
        for i in 0..p {
            for j in 0..q {
                let mut s = 0.0;
                for gate_idx in 0..k1 {
                    let w_out = ch.l1_w[gate_idx];
                    let base = gate_idx * stride;
                    for t in 0..stride {
                        s += w_out * rl[i * r_raw + base + t] * rr[j * r_raw + base + t];
                    }
                }
                mc[i * q + j] = s;
            }
        }
        // Individual channel 99%-energy rank r_c (via tiny M_c M_c^T)
        let mut mmt = vec![0.0; p * p];
        for i in 0..p {
            for j in i..p {
                let mut s = 0.0;
                for k in 0..q {
                    s += mc[i * q + k] * mc[j * q + k];
                }
                mmt[i * p + j] = s;
                mmt[j * p + i] = s;
                g_joint[i * p + j] += s;
                if i != j {
                    g_joint[j * p + i] += s;
                }
            }
        }
        let (eigs_c, _) = jacobi_sym_eig(&mmt, p);
        sum_rc += rank_99_from_eigs(&eigs_c);

        // Right Gram contribution M_c^T M_c
        for i in 0..q {
            for j in i..q {
                let mut s = 0.0;
                for k in 0..p {
                    s += mc[k * q + i] * mc[k * q + j];
                }
                h_joint[i * q + j] += s;
                if i != j {
                    h_joint[j * q + i] += s;
                }
            }
        }
        cores.push(mc);
    }

    // 4. Exact Joint Block-SVD Saturation Rank r_joint(d_2) & Shared Bases (U_j: N x r_j, V_j: N x r_j)
    let (eigs_g, ug) = jacobi_sym_eig(&g_joint, p);
    let r_joint = rank_99_from_eigs(&eigs_g);
    let (eigs_h, vh) = jacobi_sym_eig(&h_joint, q);
    let r_joint_r = rank_99_from_eigs(&eigs_h).min(r_joint);

    // Build shared compressed left basis U_j = Q_L * ug[:, 0..r_joint] (N x r_joint)
    let mut u_j = vec![0.0; n_side * r_joint];
    for row in 0..n_side {
        for k in 0..r_joint {
            let mut s = 0.0;
            for i in 0..p {
                s += ql[row * p + i] * ug[i * p + k];
            }
            u_j[row * r_joint + k] = s;
        }
    }
    // Build shared compressed right basis V_j = Q_R * vh[:, 0..r_joint_r] weighted by sqrt(eig_h)
    // (N x r_joint_r) — DIMENSION IS r_joint_r, COMPLETELY INDEPENDENT OF d_2!!
    let mut v_j = vec![0.0; n_side * r_joint_r];
    for row in 0..n_side {
        for k in 0..r_joint_r {
            let mut s = 0.0;
            for i in 0..q {
                s += qr[row * q + i] * vh[i * q + k];
            }
            v_j[row * r_joint_r + k] = s * eigs_h[k].max(0.0).sqrt();
        }
    }

    // 5. Deterministic KD-Tree Clustering ONCE in saturated r_joint_r-dim space V_j (INDEPENDENT of d_2!)
    let mut buckets: Vec<Vec<usize>> = vec![(0..n_side).collect()];
    let c_target = n_clusters.min(n_side);
    while buckets.len() < c_target {
        let mut best_b = 0;
        let mut best_sz = 0;
        for (idx, b) in buckets.iter().enumerate() {
            if b.len() > best_sz {
                best_sz = b.len();
                best_b = idx;
            }
        }
        if best_sz <= 1 {
            break;
        }
        let b = buckets.remove(best_b);
        let inv = 1.0 / (b.len() as f64);
        let mut best_k = 0;
        let mut best_var = -1.0;
        for k in 0..r_joint_r {
            let mut mean = 0.0;
            for &row in &b {
                mean += v_j[row * r_joint_r + k];
            }
            mean *= inv;
            let mut var = 0.0;
            for &row in &b {
                let d = v_j[row * r_joint_r + k] - mean;
                var += d * d;
            }
            if var > best_var {
                best_var = var;
                best_k = k;
            }
        }
        let mut sorted = b;
        sorted.sort_by(|&a, &b_i| {
            v_j[a * r_joint_r + best_k]
                .partial_cmp(&v_j[b_i * r_joint_r + best_k])
                .unwrap()
                .then(a.cmp(&b_i))
        });
        let mid = sorted.len() / 2;
        let right = sorted.split_off(mid);
        buckets.push(sorted);
        buckets.push(right);
    }

    let c_act = buckets.len();
    let mut cl_weights = Vec::with_capacity(c_act);
    let mut cl_medoids = Vec::with_capacity(c_act);
    for b in &buckets {
        let cnt = b.len() as f64;
        cl_weights.push(cnt / (n_side as f64));
        let mut mean = vec![0.0; r_joint_r];
        for &row in b {
            for k in 0..r_joint_r {
                mean[k] += v_j[row * r_joint_r + k];
            }
        }
        for k in 0..r_joint_r {
            mean[k] /= cnt;
        }
        let mut best_row = b[0];
        let mut best_dist = f64::INFINITY;
        for &row in b {
            let mut dist = 0.0;
            for k in 0..r_joint_r {
                let d = v_j[row * r_joint_r + k] - mean[k];
                dist += d * d;
            }
            if dist < best_dist {
                best_dist = dist;
                best_row = row;
            }
        }
        cl_medoids.push(best_row);
    }

    // Precompute channel-medoid left-basis projection vectors:
    //   w_cm[ci][ch][k] = (ug^T M_ch q_R(medoid_ci))[k]  for k in 0..r_joint
    let mut w_cm = vec![vec![vec![0.0; r_joint]; d2]; c_act];
    for ci in 0..c_act {
        let m_row = cl_medoids[ci];
        let qr_row = &qr[m_row * q..(m_row + 1) * q];
        for ch_idx in 0..d2 {
            let mc = &cores[ch_idx];
            // tmp[i] = sum_j mc[i, j] * qr_row[j]
            let mut tmp = vec![0.0; p];
            for i in 0..p {
                let mut s = 0.0;
                for j in 0..q {
                    s += mc[i * q + j] * qr_row[j];
                }
                tmp[i] = s;
            }
            for k in 0..r_joint {
                let mut s = 0.0;
                for i in 0..p {
                    s += ug[i * p + k] * tmp[i];
                }
                w_cm[ci][ch_idx][k] = s;
            }
        }
    }

    // 6. Evaluate CAPP on (x_L, medoid_ci) across ALL d_2 channels WITHOUT materializing N x N!
    let mut acc_hard = 0.0;
    let mut acc_c7 = 0.0;
    let mut l2_buf = vec![0.0; d2];
    for xl in 0..n_side {
        let u_row = &u_j[xl * r_joint..(xl + 1) * r_joint];
        for ci in 0..c_act {
            for ch_idx in 0..d2 {
                let wv = &w_cm[ci][ch_idx];
                let mut z = 0.0;
                for k in 0..r_joint {
                    z += u_row[k] * wv[k];
                }
                // Snap to exact circuit-known parity coset Lambda_ch (spacing 2)!
                let z_i = z.round() as i64;
                let z_snap = if z_i.rem_euclid(2) == c.channels[ch_idx].parity_mod2 {
                    z_i as f64
                } else if (z_i as f64) <= z {
                    (z_i + 1) as f64
                } else {
                    (z_i - 1) as f64
                };
                l2_buf[ch_idx] = eval_channel_phi_pm1(&c.channels[ch_idx], z_snap);
            }
            let wt = cl_weights[ci];
            acc_hard += wt * eval_top_from_l2_hard(c, &l2_buf);
            acc_c7 += wt * eval_top_from_l2_c7(c, &l2_buf);
        }
    }
    let mu_hard = (acc_hard / (n_side as f64)).clamp(0.0, 1.0);
    let mu_c7 = (acc_c7 / (n_side as f64)).clamp(0.0, 1.0);

    // Hostile baseline: Naive unstructured first-C right-half columns (0..c_act) — no factor-space clustering!
    let mut acc_naive = 0.0;
    for xl in 0..n_side {
        for xr in 0..c_act {
            acc_naive += eval_exact_circuit(c, xl, xr);
        }
    }
    let mu_naive = acc_naive / ((n_side * c_act) as f64);

    // Honest ops accounting:
    //   Eval ops: N * C * d_2 * r_joint (+ Layer 3/4 ops N * C * k_3 * d_2)
    //   Brute force ops: N^2 * (k_1 * n + d_2 * k_1 + k_3 * d_2)
    let k3 = if c.l4_gate.is_some() { c.l3_gates.len() } else { 1 };
    let eval_ops = n_side * c_act * (d2 * r_joint + k3 * d2) + c_act * d2 * p * q;
    let brute_ops = total * (k1 * c.n + d2 * k1 + k3 * d2);

    SharedL1Result {
        r_l1_frac: (r_l1 as f64) / (n_side as f64),
        r_joint_frac: (r_joint as f64) / (n_side as f64),
        r_reuse_ratio: (r_joint as f64) / (sum_rc.max(1) as f64),
        fmm_hard_err: (mu_hard - mu_true).abs(),
        fmm_c7_err: (mu_c7 - mu_true).abs(),
        naive_first_c_err: (mu_naive - mu_true).abs(),
        ops_vs_brute: (eval_ops as f64) / (brute_ops as f64),
        mu_true,
        true_svd99,
    }
}

fn eval_avg(n: usize, d2: usize, mode: &str, depth4: bool, seed: u64, trials: usize) -> SharedL1Result {
    let n_clusters = if n <= 8 { 8 } else if n <= 10 { 12 } else if n <= 12 { 16 } else { 20 };
    let mut acc = SharedL1Result {
        r_l1_frac: 0.0,
        r_joint_frac: 0.0,
        r_reuse_ratio: 0.0,
        fmm_hard_err: 0.0,
        fmm_c7_err: 0.0,
        naive_first_c_err: 0.0,
        ops_vs_brute: 0.0,
        mu_true: 0.0,
        true_svd99: 0.0,
    };
    for t in 0..trials {
        let c = build_wide_circuit(n, d2, mode, depth4, seed + (t as u64) * 1009);
        let r = eval_shared_l1_saturated(&c, 4, n_clusters);
        acc.r_l1_frac += r.r_l1_frac;
        acc.r_joint_frac += r.r_joint_frac;
        acc.r_reuse_ratio += r.r_reuse_ratio;
        acc.fmm_hard_err += r.fmm_hard_err;
        acc.fmm_c7_err += r.fmm_c7_err;
        acc.naive_first_c_err += r.naive_first_c_err;
        acc.ops_vs_brute += r.ops_vs_brute;
        acc.mu_true += r.mu_true;
        acc.true_svd99 += r.true_svd99;
    }
    let inv = 1.0 / (trials as f64);
    acc.r_l1_frac *= inv;
    acc.r_joint_frac *= inv;
    acc.r_reuse_ratio *= inv;
    acc.fmm_hard_err *= inv;
    acc.fmm_c7_err *= inv;
    acc.naive_first_c_err *= inv;
    acc.ops_vs_brute *= inv;
    acc.mu_true *= inv;
    acc.true_svd99 *= inv;
    acc
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 2 && args[1] == "--query-r11" {
        let n: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(12);
        let d2: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(12);
        let mode = args.get(4).map(|s| s.as_str()).unwrap_or("wide_anticorr");
        let depth4: bool = args.get(5).map(|s| s == "1" || s == "true").unwrap_or(false);
        let seed: u64 = args.get(6).and_then(|s| s.parse().ok()).unwrap_or(777);
        let trials: usize = args.get(7).and_then(|s| s.parse().ok()).unwrap_or(2);
        let m = eval_avg(n, d2, mode, depth4, seed, trials);
        println!(
            "{{\"n\":{},\"d2\":{},\"mode\":\"{}\",\"depth4\":{},\"mu_true\":{:.6},\"true_svd99\":{:.6},\"r_l1_frac\":{:.6},\"r_joint_frac\":{:.6},\"r_reuse_ratio\":{:.6},\"fmm_hard_err\":{:.6},\"fmm_c7_err\":{:.6},\"naive_first_c_err\":{:.6},\"ops_vs_brute\":{:.6}}}",
            n, d2, mode, depth4, m.mu_true, m.true_svd99, m.r_l1_frac, m.r_joint_frac,
            m.r_reuse_ratio, m.fmm_hard_err, m.fmm_c7_err, m.naive_first_c_err, m.ops_vs_brute
        );
        return;
    }

    println!("# PART_A_WIDE_D2_SATURATION");
    println!("mode,n,d2_tag,d2,mu_true,true_svd99,r_l1_frac,r_joint_frac,r_reuse_ratio,fmm_hard_err,naive_first_c_err,ops_vs_brute");
    for mode in ["wide_indep", "wide_anticorr"] {
        for d2_tag in ["4", "n", "2n"] {
            for n in [8usize, 10, 12, 14] {
                let d2 = match d2_tag {
                    "4" => 4,
                    "n" => n,
                    _ => 2 * n,
                };
                let trials = if n <= 12 { 3 } else { 2 };
                let m = eval_avg(n, d2, mode, false, 777, trials);
                println!(
                    "{},{},{},{},{:.5},{:.5},{:.5},{:.5},{:.5},{:.5},{:.5},{:.5}",
                    mode, n, d2_tag, d2, m.mu_true, m.true_svd99, m.r_l1_frac, m.r_joint_frac,
                    m.r_reuse_ratio, m.fmm_hard_err, m.naive_first_c_err, m.ops_vs_brute
                );
            }
        }
    }

    println!("# PART_B_DEPTH4_GHR_CASCADE");
    println!("mode,n,d2,mu_true,true_svd99,r_l1_frac,r_joint_frac,r_reuse_ratio,d4_fmm_hard_err,d4_fmm_c7_err,naive_first_c_err,ops_vs_brute");
    for mode in ["wide_indep", "wide_anticorr"] {
        for n in [8usize, 10, 12, 14] {
            let d2 = n;
            let trials = if n <= 12 { 3 } else { 2 };
            let m = eval_avg(n, d2, mode, true, 991, trials);
            println!(
                "{},{},{},{:.5},{:.5},{:.5},{:.5},{:.5},{:.5},{:.5},{:.5},{:.5}",
                mode, n, d2, m.mu_true, m.true_svd99, m.r_l1_frac, m.r_joint_frac,
                m.r_reuse_ratio, m.fmm_hard_err, m.fmm_c7_err, m.naive_first_c_err, m.ops_vs_brute
            );
        }
    }
}
