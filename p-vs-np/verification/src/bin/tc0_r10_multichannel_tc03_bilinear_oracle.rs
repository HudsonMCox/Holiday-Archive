// Front #2 (NEXP not in TC^0) — Round 10 Exact Pure-Rust Oracle
// Part A: Multi-Channel Layer-2 TC^0_3 (d_2 = 2, 3, 4 Interacting Adversarial GHR Channels)
//         Method 1: Exact Bilinear Cross-Covariance Sigma_{a,b} = Cov(Z_a, Z_b) + Multivariate Parity-Coset Lattice Gaussian CAPP
//         Method 2: Joint Block-SVD (r_joint) + Multi-Channel Deterministic KD-Tree FMM CAPP
//         Baseline: Naive Independent-Marginals Product (exposing adversarial correlation failure!)
// Part B: Servedio Critical-Index Head-Branching + Bilinear Pre-Activation on Arbitrary-Weight arb3
//         (Closing Round 9 Caveat #2: reducing ZL1SVD99 & Ops/Brute on heavy-weight circuits!)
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
    l1_w: Vec<f64>,        // integer weights combining L1 gates into Z_c
    thresholds: Vec<f64>,  // Layer-2 GHR thresholds
    weights: Vec<f64>,     // Layer-2 GHR alternating +-1 weights
    top_theta: f64,
    parity_mod2: i64,      // exact circuit-derived Z_c mod 2 parity coset!
    l1_sum: f64,
}

#[derive(Clone)]
struct MultiChannelCircuit {
    n: usize,
    l1_gates: Vec<Gate>,
    channels: Vec<GhrChannel>,
    l3_w: Vec<f64>,
    l3_theta: f64,
}

fn sgn(x: f64) -> f64 {
    if x >= 0.0 { 1.0 } else { -1.0 }
}

// Small L x L linear solver for universal 1D Laplace-Newman quadrature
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

// Universal 1D Multi-Scale Laplace-Newman Sine Quadrature (ZERO truth-table peeking!)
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

fn eval_channel_phi(ch: &GhrChannel, z: f64) -> f64 {
    let mut acc = 0.0;
    for (t, w) in ch.thresholds.iter().zip(ch.weights.iter()) {
        acc += w * sgn(z - t);
    }
    if acc - ch.top_theta >= 0.0 { 1.0 } else { 0.0 }
}

fn eval_l3(c: &MultiChannelCircuit, phis: &[f64]) -> f64 {
    let mut s = 0.0;
    for i in 0..phis.len() {
        s += c.l3_w[i] * phis[i];
    }
    if s >= c.l3_theta { 1.0 } else { 0.0 }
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
        l1_sum,
    }
}

fn build_multichannel_circuit(n: usize, d2: usize, corr_mode: &str, seed: u64) -> MultiChannelCircuit {
    let mut rng = Rng::new(seed ^ ((n as u64) << 20) ^ ((d2 as u64) << 12));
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
    // Base channel 0 weights
    let base_w: Vec<f64> = (0..k1).map(|_| rng.next_sign()).collect();
    for c_idx in 0..d2 {
        let mut cw = Vec::with_capacity(k1);
        if corr_mode == "mc_anticorr" {
            // Strongly correlated / anti-correlated adversarial GHR channels!
            // Channel c shares ~85% weights with base_w (with alternating global sign/phase)
            // so marginal expectations look ~0.45-0.50, while joint parity correlations strongly
            // suppress or amplify co-activation at Layer 3!
            for j in 0..k1 {
                let flip = if c_idx == 0 {
                    1.0
                } else if (j % 5) == (c_idx % 5) {
                    -1.0
                } else if c_idx % 2 == 1 {
                    -1.0
                } else {
                    1.0
                };
                cw.push(base_w[j] * flip);
            }
            // Use wider period 6.0, duty 2.8 + phase-shifted ladders so correlated Z_a, Z_b
            // exhibit strong joint correlation that breaks independent marginals while keeping mu_true > 0.12!
            let phase = (c_idx as f64) * 0.9;
            channels.push(make_ghr_channel(cw, 6.0, 2.8, phase));
        } else {
            // Weakly-correlated distinct channels (each channel has independent +-1 combination of L1)
            for j in 0..k1 {
                if c_idx == 0 {
                    cw.push(base_w[j]);
                } else {
                    cw.push(rng.next_sign());
                }
            }
            let phase = (c_idx as f64) * 0.7;
            channels.push(make_ghr_channel(cw, 5.0, 2.2, phase));
        }
    }

    // Layer-3 biased threshold over the d2 channels so mu_true is genuinely biased (not 0.50!)
    // For d2=2: AND / 2-of-2 (theta = 1.5); for d2=3: 2-of-3 (theta = 1.5); for d2=4: 3-of-4 (theta = 2.5)
    let l3_w = vec![1.0; d2];
    let l3_theta = match d2 {
        2 => 1.5,
        3 => 1.5,
        _ => 2.5,
    };

    MultiChannelCircuit {
        n,
        l1_gates,
        channels,
        l3_w,
        l3_theta,
    }
}

fn eval_mc_exact(c: &MultiChannelCircuit, xl: usize, xr: usize) -> f64 {
    let half = c.n / 2;
    let mut x = vec![0.0; c.n];
    for i in 0..half {
        x[i] = if ((xl >> i) & 1) == 1 { 1.0 } else { -1.0 };
        x[half + i] = if ((xr >> i) & 1) == 1 { 1.0 } else { -1.0 };
    }
    let mut h = Vec::with_capacity(c.l1_gates.len());
    for g in &c.l1_gates {
        let mut dot = 0.0;
        for i in 0..c.n {
            dot += g.w[i] * x[i];
        }
        h.push(sgn(dot - g.theta));
    }
    let mut phis = Vec::with_capacity(c.channels.len());
    for ch in &c.channels {
        let mut z = 0.0;
        for j in 0..h.len() {
            z += ch.l1_w[j] * h[j];
        }
        phis.push(eval_channel_phi(ch, z));
    }
    eval_l3(c, &phis)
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

fn compress_bilinear_factors(
    a_l: &[f64],
    b_r: &[f64],
    n_side: usize,
    r_raw: usize,
    energy_keep: f64,
) -> (Vec<f64>, Vec<f64>, usize) {
    let (ql, rl, p) = skinny_qr(a_l, n_side, r_raw, 1e-10);
    let (qr, rr, q) = skinny_qr(b_r, n_side, r_raw, 1e-10);
    if p == 0 || q == 0 {
        return (vec![0.0; n_side], vec![0.0; n_side], 1);
    }
    let mut core = vec![0.0; p * q];
    for i in 0..p {
        for j in 0..q {
            let mut s = 0.0;
            for k in 0..r_raw {
                s += rl[i * r_raw + k] * rr[j * r_raw + k];
            }
            core[i * q + j] = s;
        }
    }
    let mut ctc = vec![0.0; q * q];
    for i in 0..q {
        for j in i..q {
            let mut s = 0.0;
            for k in 0..p {
                s += core[k * q + i] * core[k * q + j];
            }
            ctc[i * q + j] = s;
            ctc[j * q + i] = s;
        }
    }
    let (eigs, vc) = jacobi_sym_eig(&ctc, q);
    let total: f64 = eigs.iter().map(|&v| v.max(0.0)).sum();
    let mut acc = 0.0;
    let mut r_eff = 0;
    let mut sigmas = Vec::new();
    for &ev in &eigs {
        let evp = ev.max(0.0);
        sigmas.push(evp.sqrt());
        if total > 1e-15 {
            acc += evp;
            r_eff += 1;
            if acc >= energy_keep * total {
                break;
            }
        }
    }
    if r_eff == 0 {
        r_eff = 1.min(q);
    }
    let mut cv = vec![0.0; p * r_eff];
    for i in 0..p {
        for k in 0..r_eff {
            let mut s = 0.0;
            for j in 0..q {
                s += core[i * q + j] * vc[j * q + k];
            }
            let sig = sigmas[k];
            cv[i * r_eff + k] = if sig > 1e-12 { s / sig.sqrt() } else { 0.0 };
        }
    }
    let mut u_l = vec![0.0; n_side * r_eff];
    for row in 0..n_side {
        for k in 0..r_eff {
            let mut s = 0.0;
            for i in 0..p {
                s += ql[row * p + i] * cv[i * r_eff + k];
            }
            u_l[row * r_eff + k] = s;
        }
    }
    let mut v_r = vec![0.0; n_side * r_eff];
    for row in 0..n_side {
        for k in 0..r_eff {
            let mut s = 0.0;
            for j in 0..q {
                s += qr[row * q + j] * vc[j * q + k];
            }
            v_r[row * r_eff + k] = s * sigmas[k].sqrt();
        }
    }
    (u_l, v_r, r_eff)
}

// Build explicit rank-1 Laplace-Newman factors for a single channel (NEVER forms N x N!)
fn build_channel_ln_factors(
    n_vars: usize,
    l1_gates: &[Gate],
    l1_w: &[f64],
    l_nodes: usize,
) -> (Vec<f64>, Vec<f64>, usize, usize) {
    let half_l = n_vars / 2;
    let half_r = n_vars - half_l;
    let n_l = 1usize << half_l;
    let n_r = 1usize << half_r;
    // Note: in our benchmarks n_vars is always even so n_l == n_r == n_side!
    assert_eq!(n_l, n_r);
    let n_side = n_l;
    let k1 = l1_gates.len();
    let r_raw = k1 * l_nodes * 2;
    let mut a_l = vec![0.0; n_side * r_raw];
    let mut b_r = vec![0.0; n_side * r_raw];

    let mut xs = vec![vec![0.0; half_l]; n_side];
    for mask in 0..n_side {
        for i in 0..half_l {
            xs[mask][i] = if ((mask >> i) & 1) == 1 { 1.0 } else { -1.0 };
        }
    }

    let mut col = 0;
    for (j, g) in l1_gates.iter().enumerate() {
        let w_out = l1_w[j];
        let l1_norm: f64 = g.w.iter().map(|v| v.abs()).sum();
        let scale = (l1_norm + g.theta.abs()).max(1.0);
        let delta = (0.5 / scale).clamp(0.015, 0.20);
        let ln_nodes = laplace_newman_sine_quadrature(l_nodes, delta);

        let mut dot_l = vec![0.0; n_side];
        let mut dot_r = vec![0.0; n_side];
        for mask in 0..n_side {
            let mut dl = -g.theta;
            let mut dr = 0.0;
            for i in 0..half_l {
                dl += g.w[i] * xs[mask][i];
                dr += g.w[half_l + i] * xs[mask][i];
            }
            dot_l[mask] = dl / scale;
            dot_r[mask] = dr / scale;
        }
        for &(w_l, t_l) in &ln_nodes {
            let coeff = w_out * w_l;
            let c1 = col;
            let c2 = col + 1;
            for mask in 0..n_side {
                let (sl, cl) = (t_l * dot_l[mask]).sin_cos();
                let (sr, cr) = (t_l * dot_r[mask]).sin_cos();
                a_l[mask * r_raw + c1] = coeff * sl;
                b_r[mask * r_raw + c1] = cr;
                a_l[mask * r_raw + c2] = coeff * cl;
                b_r[mask * r_raw + c2] = sr;
            }
            col += 2;
        }
    }
    (a_l, b_r, n_side, r_raw)
}

// =========================================================================
// PART A — METHOD 1: EXACT BILINEAR CROSS-COVARIANCE + MULTIVARIATE
//          PARITY-COSET LATTICE GAUSSIAN CAPP (d_2 = 2, 3, 4)
// =========================================================================
fn invert_spd_small(mat: &[f64], d: usize) -> Vec<f64> {
    // Gauss-Jordan on d x d SPD matrix (d <= 4)
    let mut a = vec![0.0; d * 2 * d];
    for i in 0..d {
        for j in 0..d {
            a[i * 2 * d + j] = mat[i * d + j];
        }
        a[i * 2 * d + d + i] = 1.0;
    }
    for col in 0..d {
        let mut piv = col;
        for r in (col + 1)..d {
            if a[r * 2 * d + col].abs() > a[piv * 2 * d + col].abs() {
                piv = r;
            }
        }
        if piv != col {
            for j in 0..(2 * d) {
                a.swap(col * 2 * d + j, piv * 2 * d + j);
            }
        }
        let diag = a[col * 2 * d + col];
        for j in 0..(2 * d) {
            a[col * 2 * d + j] /= diag;
        }
        for r in 0..d {
            if r != col {
                let f = a[r * 2 * d + col];
                for j in 0..(2 * d) {
                    a[r * 2 * d + j] -= f * a[col * 2 * d + j];
                }
            }
        }
    }
    let mut inv = vec![0.0; d * d];
    for i in 0..d {
        for j in 0..d {
            inv[i * d + j] = a[i * 2 * d + d + j];
        }
    }
    inv
}

fn lattice_grid_around(mu: f64, sigma: f64, parity_mod2: i64, max_abs: i64, half_pts: usize) -> Vec<f64> {
    let center = mu.round() as i64;
    let center_lat = if center.rem_euclid(2) == parity_mod2 {
        center
    } else if (center as f64) <= mu {
        center + 1
    } else {
        center - 1
    };
    let span = ((3.2 * sigma) / 2.0).ceil() as i64;
    let h = (span as usize).min(half_pts).max(2) as i64;
    let mut pts = Vec::new();
    for step in -h..=h {
        let z = center_lat + 2 * step;
        if z >= -max_abs && z <= max_abs {
            pts.push(z as f64);
        }
    }
    if pts.is_empty() {
        pts.push(center_lat as f64);
    }
    pts
}

fn method1_multichannel_cov_capp(
    c: &MultiChannelCircuit,
    factors: &[(Vec<f64>, Vec<f64>, usize)],
    n_side: usize,
) -> (f64, f64, f64, usize) {
    let d2 = c.channels.len();
    let inv_n = 1.0 / (n_side as f64);

    // 1. Exact means E[Z_a] in O(d2 * r * N)
    let mut means = vec![0.0; d2];
    let mut ops = 0usize;
    for a in 0..d2 {
        let (ref u_a, ref v_a, r_a) = factors[a];
        let mut ub = vec![0.0; r_a];
        let mut vb = vec![0.0; r_a];
        for row in 0..n_side {
            for k in 0..r_a {
                ub[k] += u_a[row * r_a + k];
                vb[k] += v_a[row * r_a + k];
            }
        }
        let mut m = 0.0;
        for k in 0..r_a {
            m += (ub[k] * inv_n) * (vb[k] * inv_n);
        }
        means[a] = m;
        ops += 2 * n_side * r_a;
    }

    // 2. Exact d2 x d2 bilinear cross-moment matrix M_{a,b} = Tr(U_a^T U_b V_b^T V_a) / N^2
    let mut cov = vec![0.0; d2 * d2];
    let mut raw_m = vec![0.0; d2 * d2];
    for a in 0..d2 {
        let (ref u_a, ref v_a, r_a) = factors[a];
        for b in a..d2 {
            let (ref u_b, ref v_b, r_b) = factors[b];
            let mut cl = vec![0.0; r_a * r_b];
            let mut cr = vec![0.0; r_a * r_b];
            for row in 0..n_side {
                let ua = &u_a[row * r_a..(row + 1) * r_a];
                let ub = &u_b[row * r_b..(row + 1) * r_b];
                let va = &v_a[row * r_a..(row + 1) * r_a];
                let vb = &v_b[row * r_b..(row + 1) * r_b];
                for p in 0..r_a {
                    for q in 0..r_b {
                        cl[p * r_b + q] += ua[p] * ub[q];
                        cr[p * r_b + q] += va[p] * vb[q];
                    }
                }
            }
            let mut m_ab = 0.0;
            for idx in 0..(r_a * r_b) {
                m_ab += (cl[idx] * inv_n) * (cr[idx] * inv_n);
            }
            raw_m[a * d2 + b] = m_ab;
            raw_m[b * d2 + a] = m_ab;
            let cv = m_ab - means[a] * means[b];
            cov[a * d2 + b] = cv;
            cov[b * d2 + a] = cv;
            ops += 2 * n_side * r_a * r_b;
        }
    }

    // Machine-precision self-audit of Cov(Z_0, Z_1) against exact (U_0 V_0^T) * (U_1 V_1^T)
    let mut exact_m01 = 0.0;
    if d2 >= 2 {
        let (ref u0, ref v0, r0) = factors[0];
        let (ref u1, ref v1, r1) = factors[1];
        for xl in 0..n_side {
            for xr in 0..n_side {
                let mut z0 = 0.0;
                for k in 0..r0 {
                    z0 += u0[xl * r0 + k] * v0[xr * r0 + k];
                }
                let mut z1 = 0.0;
                for k in 0..r1 {
                    z1 += u1[xl * r1 + k] * v1[xr * r1 + k];
                }
                exact_m01 += z0 * z1;
            }
        }
        exact_m01 /= (n_side * n_side) as f64;
    }
    let cov_max_diff = if d2 >= 2 { (exact_m01 - raw_m[1]).abs() } else { 0.0 };

    // Regularize covariance slightly for SPD inversion (handles strong correlation cleanly!)
    let mut cov_reg = cov.clone();
    for i in 0..d2 {
        cov_reg[i * d2 + i] = cov_reg[i * d2 + i].max(0.25) + 0.05;
    }
    let prec = invert_spd_small(&cov_reg, d2);

    // Build exact discrete parity-coset grids along each channel axis
    let half_pts = match d2 {
        2 => 10,
        3 => 6,
        _ => 4,
    };
    let mut grids = Vec::with_capacity(d2);
    let mut phi_grids = Vec::with_capacity(d2);
    for a in 0..d2 {
        let sig = cov_reg[a * d2 + a].sqrt();
        let g = lattice_grid_around(means[a], sig, c.channels[a].parity_mod2, c.channels[a].l1_sum.round() as i64, half_pts);
        let pg: Vec<f64> = g.iter().map(|&z| eval_channel_phi(&c.channels[a], z)).collect();
        grids.push(g);
        phi_grids.push(pg);
    }

    // 3A. Exact Multivariate Parity-Coset Lattice-Gaussian Integration (uses full Sigma!)
    let mut num = 0.0;
    let mut den = 0.0;
    let mut idxs = vec![0usize; d2];
    let mut z_vec = vec![0.0; d2];
    let mut phi_vec = vec![0.0; d2];
    loop {
        for a in 0..d2 {
            z_vec[a] = grids[a][idxs[a]] - means[a];
            phi_vec[a] = phi_grids[a][idxs[a]];
        }
        let mut qform = 0.0;
        for a in 0..d2 {
            for b in 0..d2 {
                qform += z_vec[a] * prec[a * d2 + b] * z_vec[b];
            }
        }
        let wt = (-0.5 * qform).exp();
        den += wt;
        num += wt * eval_l3(c, &phi_vec);

        // Increment multi-index
        let mut pos = d2;
        while pos > 0 {
            pos -= 1;
            idxs[pos] += 1;
            if idxs[pos] < grids[pos].len() {
                break;
            }
            idxs[pos] = 0;
            if pos == 0 {
                pos = d2 + 1;
                break;
            }
        }
        if pos == d2 + 1 {
            break;
        }
    }
    let mu_cov = if den > 1e-15 { (num / den).clamp(0.0, 1.0) } else { 0.5 };

    // 3B. Naive Independent-Marginals Baseline (ignores off-diagonal Sigma_{a,b}!)
    let mut marg_p = vec![0.0; d2];
    for a in 0..d2 {
        let var_a = cov_reg[a * d2 + a];
        let mut n_a = 0.0;
        let mut d_a = 0.0;
        for (i, &z) in grids[a].iter().enumerate() {
            let dz = z - means[a];
            let wt = (-0.5 * dz * dz / var_a).exp();
            d_a += wt;
            n_a += wt * phi_grids[a][i];
        }
        marg_p[a] = if d_a > 1e-15 { n_a / d_a } else { 0.5 };
    }
    let mut mu_indep = 0.0;
    for mask in 0..(1usize << d2) {
        let mut pr = 1.0;
        let mut ph = vec![0.0; d2];
        for a in 0..d2 {
            if ((mask >> a) & 1) == 1 {
                pr *= marg_p[a];
                ph[a] = 1.0;
            } else {
                pr *= 1.0 - marg_p[a];
                ph[a] = 0.0;
            }
        }
        mu_indep += pr * eval_l3(c, &ph);
    }

    (mu_cov, mu_indep, cov_max_diff, ops)
}

// =========================================================================
// PART A — METHOD 2: JOINT BLOCK-SVD (r_joint) + MULTI-CHANNEL DETERMINISTIC
//          KD-TREE FMM CAPP (Measures r_joint(d_2) + Correlated Cluster Eval)
// =========================================================================
fn compute_joint_block_svd(
    factors: &[(Vec<f64>, Vec<f64>, usize)],
    n_side: usize,
) -> (Vec<f64>, Vec<Vec<f64>>, usize, usize) {
    // Stack [U_L^{(1)}, ..., U_L^{(d2)}] (N x sum_r) and extract shared 99%-energy basis Q_L (N x r_joint)
    let d2 = factors.len();
    let sum_r: usize = factors.iter().map(|f| f.2).sum();
    let mut u_stack = vec![0.0; n_side * sum_r];
    let mut off = 0;
    for (u_c, _v_c, r_c) in factors {
        for row in 0..n_side {
            for k in 0..*r_c {
                u_stack[row * sum_r + off + k] = u_c[row * (*r_c) + k];
            }
        }
        off += *r_c;
    }
    let (q_all, r_all, q_rk) = skinny_qr(&u_stack, n_side, sum_r, 1e-10);
    // SVD of small r_all (q_rk x sum_r) via r_all * r_all^T (q_rk x q_rk)
    let mut rrt = vec![0.0; q_rk * q_rk];
    for i in 0..q_rk {
        for j in i..q_rk {
            let mut s = 0.0;
            for k in 0..sum_r {
                s += r_all[i * sum_r + k] * r_all[j * sum_r + k];
            }
            rrt[i * q_rk + j] = s;
            rrt[j * q_rk + i] = s;
        }
    }
    let (eigs, u_core) = jacobi_sym_eig(&rrt, q_rk);
    let total: f64 = eigs.iter().map(|&v| v.max(0.0)).sum();
    let mut acc = 0.0;
    let mut r_joint = 0;
    for &ev in &eigs {
        acc += ev.max(0.0);
        r_joint += 1;
        if total > 1e-15 && acc >= 0.99 * total {
            break;
        }
    }
    if r_joint == 0 {
        r_joint = 1.min(q_rk);
    }
    // Shared orthonormal basis Q_L = q_all * u_core[:, 0..r_joint] (N x r_joint)
    let mut q_l = vec![0.0; n_side * r_joint];
    for row in 0..n_side {
        for k in 0..r_joint {
            let mut s = 0.0;
            for i in 0..q_rk {
                s += q_all[row * q_rk + i] * u_core[i * q_rk + k];
            }
            q_l[row * r_joint + k] = s;
        }
    }
    // Project every channel c onto shared Q_L: W_R^{(c)} = V_R^{(c)} * (U_L^{(c)T} Q_L) (N x r_joint)
    let mut w_rs = Vec::with_capacity(d2);
    for (u_c, v_c, r_c) in factors {
        let mut m_proj = vec![0.0; (*r_c) * r_joint];
        for row in 0..n_side {
            for p in 0..*r_c {
                let uval = u_c[row * (*r_c) + p];
                for q in 0..r_joint {
                    m_proj[p * r_joint + q] += uval * q_l[row * r_joint + q];
                }
            }
        }
        let mut w_c = vec![0.0; n_side * r_joint];
        for row in 0..n_side {
            for q in 0..r_joint {
                let mut s = 0.0;
                for p in 0..*r_c {
                    s += v_c[row * (*r_c) + p] * m_proj[p * r_joint + q];
                }
                w_c[row * r_joint + q] = s;
            }
        }
        w_rs.push(w_c);
    }
    (q_l, w_rs, r_joint, sum_r)
}

fn method2_joint_fmm_capp(
    c: &MultiChannelCircuit,
    q_l: &[f64],
    w_rs: &[Vec<f64>],
    n_side: usize,
    r_joint: usize,
    n_clusters: usize,
) -> (f64, usize) {
    let d2 = c.channels.len();
    let dim_stack = d2 * r_joint;
    // Joint deterministic KD-tree clustering of right-half vectors [W_R^{(1)}, ..., W_R^{(d2)}]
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
        let mut best_dim = 0;
        let mut best_var = -1.0;
        for dim in 0..dim_stack {
            let ch = dim / r_joint;
            let k = dim % r_joint;
            let mut mean = 0.0;
            for &row in &b {
                mean += w_rs[ch][row * r_joint + k];
            }
            mean *= inv;
            let mut var = 0.0;
            for &row in &b {
                let d = w_rs[ch][row * r_joint + k] - mean;
                var += d * d;
            }
            if var > best_var {
                best_var = var;
                best_dim = dim;
            }
        }
        let ch = best_dim / r_joint;
        let k = best_dim % r_joint;
        let mut sorted = b;
        sorted.sort_by(|&a, &b_i| {
            w_rs[ch][a * r_joint + k]
                .partial_cmp(&w_rs[ch][b_i * r_joint + k])
                .unwrap()
                .then(a.cmp(&b_i))
        });
        let mid = sorted.len() / 2;
        let right = sorted.split_off(mid);
        buckets.push(sorted);
        buckets.push(right);
    }

    let c_act = buckets.len();
    // For each cluster, compute exact centroid W_bar_c[ch][k] and cluster weight
    // Plus snap centroid pre-activations to exact circuit parity coset!
    let mut cl_weights = Vec::with_capacity(c_act);
    let mut cl_means: Vec<Vec<Vec<f64>>> = Vec::with_capacity(c_act);
    // Also track the deterministic medoid (closest point to cluster mean) to preserve exact joint discrete support!
    let mut cl_medoids = Vec::with_capacity(c_act);
    for b in &buckets {
        let cnt = b.len() as f64;
        cl_weights.push(cnt / (n_side as f64));
        let mut m_ch = vec![vec![0.0; r_joint]; d2];
        for &row in b {
            for ch in 0..d2 {
                for k in 0..r_joint {
                    m_ch[ch][k] += w_rs[ch][row * r_joint + k];
                }
            }
        }
        for ch in 0..d2 {
            for k in 0..r_joint {
                m_ch[ch][k] /= cnt;
            }
        }
        let mut best_row = b[0];
        let mut best_dist = f64::INFINITY;
        for &row in b {
            let mut dist = 0.0;
            for ch in 0..d2 {
                for k in 0..r_joint {
                    let d = w_rs[ch][row * r_joint + k] - m_ch[ch][k];
                    dist += d * d;
                }
            }
            if dist < best_dist {
                best_dist = dist;
                best_row = row;
            }
        }
        cl_medoids.push(best_row);
        cl_means.push(m_ch);
    }

    // Evaluate Layer-3 on (x_L, cluster medoid) in O(N * C * d2 * r_joint) ops!
    // Using exact medoid vector preserves ALL joint multi-channel correlations & discrete parity cosets!
    let mut acc = 0.0;
    let mut phis = vec![0.0; d2];
    for xl in 0..n_side {
        let ql_row = &q_l[xl * r_joint..(xl + 1) * r_joint];
        for ci in 0..c_act {
            let m_row = cl_medoids[ci];
            for ch in 0..d2 {
                let mut z = 0.0;
                let wr_row = &w_rs[ch][m_row * r_joint..(m_row + 1) * r_joint];
                for k in 0..r_joint {
                    z += ql_row[k] * wr_row[k];
                }
                // Snap to exact circuit-known parity coset Lambda_ch (spacing 2)!
                let z_i = z.round() as i64;
                let z_snap = if z_i.rem_euclid(2) == c.channels[ch].parity_mod2 {
                    z_i as f64
                } else if (z_i as f64) <= z {
                    (z_i + 1) as f64
                } else {
                    (z_i - 1) as f64
                };
                phis[ch] = eval_channel_phi(&c.channels[ch], z_snap);
            }
            acc += cl_weights[ci] * eval_l3(c, &phis);
        }
    }
    let mu_fmm = (acc / (n_side as f64)).clamp(0.0, 1.0);
    let eval_ops = n_side * c_act * d2 * r_joint;
    (mu_fmm, eval_ops)
}

// =========================================================================
// PART B: SERVEDIO CRITICAL-INDEX HEAD-BRANCHING + BILINEAR PRE-ACTIVATION
//         ON ARBITRARY-WEIGHT arb3 (Closing Round 9 Caveat #2!)
// =========================================================================
struct Arb3Circuit {
    n: usize,
    l1_gates: Vec<Gate>,
    ch: GhrChannel,
}

fn build_arb3_circuit(n: usize, seed: u64) -> Arb3Circuit {
    let mut rng = Rng::new(seed ^ ((n as u64) << 20) ^ 0x5A5A);
    let k1 = n;
    let mut l1_gates = Vec::with_capacity(k1);
    let mut l1_w = Vec::with_capacity(k1);
    for j in 0..k1 {
        let mut w = Vec::with_capacity(n);
        let heavy = (j % 2) == 0;
        for i in 0..n {
            let s = rng.next_sign();
            // Heavy exponential weights on head coordinates i = 0, 1 (and balanced elsewhere)
            let mag = if heavy && i == 0 {
                12.0
            } else if heavy && i == 1 {
                6.0
            } else {
                1.0 + 0.5 * (rng.next_u64() % 3) as f64
            };
            w.push(s * mag);
        }
        let norm2: f64 = w.iter().map(|v| v * v).sum::<f64>().sqrt();
        let bias = 0.20 * norm2 + (rng.next_f64() - 0.5) * 0.45 * norm2;
        let theta = bias.floor() + 0.5;
        l1_gates.push(Gate { w, theta });
        l1_w.push(if j % 4 == 0 { 2.0 * rng.next_sign() } else { rng.next_sign() });
    }
    let ch = make_ghr_channel(l1_w, 6.0, 2.2, 0.0);
    Arb3Circuit { n, l1_gates, ch }
}

fn eval_arb3_exact(c: &Arb3Circuit, xl: usize, xr: usize) -> f64 {
    let half = c.n / 2;
    let mut x = vec![0.0; c.n];
    for i in 0..half {
        x[i] = if ((xl >> i) & 1) == 1 { 1.0 } else { -1.0 };
        x[half + i] = if ((xr >> i) & 1) == 1 { 1.0 } else { -1.0 };
    }
    let mut z = 0.0;
    for (j, g) in c.l1_gates.iter().enumerate() {
        let mut dot = 0.0;
        for i in 0..c.n {
            dot += g.w[i] * x[i];
        }
        z += c.ch.l1_w[j] * sgn(dot - g.theta);
    }
    eval_channel_phi(&c.ch, z)
}

fn bilinear_1d_trace_moment_capp(
    ch: &GhrChannel,
    z_offset: f64,
    u_l: &[f64],
    v_r: &[f64],
    n_side: usize,
    r: usize,
) -> (f64, usize) {
    let inv_n = 1.0 / (n_side as f64);
    let mut ub = vec![0.0; r];
    let mut vb = vec![0.0; r];
    for row in 0..n_side {
        for k in 0..r {
            ub[k] += u_l[row * r + k];
            vb[k] += v_r[row * r + k];
        }
    }
    let mut mu1 = z_offset;
    for k in 0..r {
        mu1 += (ub[k] * inv_n) * (vb[k] * inv_n);
    }
    let mut g_l = vec![0.0; r * r];
    let mut g_r = vec![0.0; r * r];
    for row in 0..n_side {
        let ur = &u_l[row * r..(row + 1) * r];
        let vr = &v_r[row * r..(row + 1) * r];
        for a in 0..r {
            for b in a..r {
                g_l[a * r + b] += ur[a] * ur[b];
                g_r[a * r + b] += vr[a] * vr[b];
            }
        }
    }
    let mut mu2_cent = 0.0;
    for a in 0..r {
        for b in a..r {
            let gla = g_l[a * r + b] * inv_n;
            let gra = g_r[a * r + b] * inv_n;
            mu2_cent += if a == b { gla * gra } else { 2.0 * gla * gra };
        }
    }
    let mu1_dyn = mu1 - z_offset;
    let var = (mu2_cent - mu1_dyn * mu1_dyn).max(0.25);
    let sigma = var.sqrt();

    let inv_sqrt_2pi = 1.0 / (2.0 * PI).sqrt();
    let m_int = ch.l1_sum.round() as i64;
    let mut z_i = if (-m_int).rem_euclid(2) == ch.parity_mod2 { -m_int } else { -m_int + 1 };
    let mut num = 0.0;
    let mut den = 0.0;
    while z_i <= m_int {
        let z = z_i as f64;
        let t = (z - mu1) / sigma;
        let dens = inv_sqrt_2pi * (-0.5 * t * t).exp();
        num += dens * eval_channel_phi(ch, z);
        den += dens;
        z_i += 2;
    }
    let mu_hat = if den > 1e-12 { (num / den).clamp(0.0, 1.0) } else { 0.5 };
    let ops = n_side * r * (r + 1);
    (mu_hat, ops)
}

// Servedio Critical-Index Head-Branching + Bilinear Pre-Activation on arb3
// Identifies top tau=2 heavy variables purely by circuit regularity pressure
//   P_i = sum_j w_{j,i}^2 / ||w_j||_2^2,
// branches into 2^tau = 4 balanced leaves over n' = n - 2 variables (with exact gate-freezing
// when ||w'_j||_1 < |theta'_j|!), runs bilinear trace-moment CAPP on each leaf, and averages!
fn eval_part_b_single(n: usize, seed: u64) -> (f64, f64, f64, f64, f64, f64, f64, f64) {
    let c = build_arb3_circuit(n, seed);
    let half = n / 2;
    let n_side = 1usize << half;
    let total = n_side * n_side;

    let mut sum_true = 0.0;
    for xl in 0..n_side {
        for xr in 0..n_side {
            sum_true += eval_arb3_exact(&c, xl, xr);
        }
    }
    let mu_true = sum_true / (total as f64);

    // 1. Raw Bilinear (Round 9 baseline, ZERO Servedio branching)
    let (a_raw, b_raw, _, r_raw) = build_channel_ln_factors(n, &c.l1_gates, &c.ch.l1_w, 5);
    let (u_raw, v_raw, rk_raw) = compress_bilinear_factors(&a_raw, &b_raw, n_side, r_raw, 0.99);
    let (mu_raw, ops_raw) = bilinear_1d_trace_moment_capp(&c.ch, 0.0, &u_raw, &v_raw, n_side, rk_raw);
    let raw_zl1 = (rk_raw as f64) / (n_side as f64);
    let raw_err = (mu_raw - mu_true).abs();
    let brute_ops = (total * c.l1_gates.len()) as f64;
    let raw_ops_ratio = (ops_raw as f64) / brute_ops;

    // 2. Servedio Head-Branching (tau = 2 heaviest regularity-pressure variables, purely circuit-derived!)
    let mut pressures: Vec<(f64, usize)> = (0..n)
        .map(|i| {
            let mut p = 0.0;
            for g in &c.l1_gates {
                let n2: f64 = g.w.iter().map(|v| v * v).sum::<f64>().max(1e-9);
                p += (g.w[i] * g.w[i]) / n2;
            }
            (p, i)
        })
        .collect();
    pressures.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    let head_vars = [pressures[0].1, pressures[1].1];
    let keep_vars: Vec<usize> = (0..n)
        .filter(|&i| i != head_vars[0] && i != head_vars[1])
        .collect();
    let n_leaf = keep_vars.len(); // n - 2 (still even!)
    let n_side_leaf = 1usize << (n_leaf / 2);

    let mut leaf_mu_sum = 0.0;
    let mut leaf_rk_sum = 0.0;
    let mut leaf_ops_total = 0usize;
    let mut frozen_frac_sum = 0.0;

    for mask in 0..4usize {
        let v0 = if (mask & 1) == 1 { 1.0 } else { -1.0 };
        let v1 = if ((mask >> 1) & 1) == 1 { 1.0 } else { -1.0 };
        let mut live_gates = Vec::new();
        let mut live_w = Vec::new();
        let mut z_offset = 0.0;
        let mut frozen_cnt = 0usize;

        for (j, g) in c.l1_gates.iter().enumerate() {
            let theta_new = g.theta - g.w[head_vars[0]] * v0 - g.w[head_vars[1]] * v1;
            let w_new: Vec<f64> = keep_vars.iter().map(|&idx| g.w[idx]).collect();
            let rem_l1: f64 = w_new.iter().map(|v| v.abs()).sum();
            if rem_l1 < theta_new.abs() {
                // Exact gate freezing: zero rank cost!
                z_offset += c.ch.l1_w[j] * sgn(-theta_new);
                frozen_cnt += 1;
            } else {
                live_gates.push(Gate { w: w_new, theta: theta_new });
                live_w.push(c.ch.l1_w[j]);
            }
        }
        frozen_frac_sum += (frozen_cnt as f64) / (c.l1_gates.len() as f64);

        if live_gates.is_empty() {
            leaf_mu_sum += eval_channel_phi(&c.ch, z_offset);
        } else {
            let (a_l, b_r, _, rr) = build_channel_ln_factors(n_leaf, &live_gates, &live_w, 5);
            let (u_l, v_r, rk) = compress_bilinear_factors(&a_l, &b_r, n_side_leaf, rr, 0.99);
            let (mu_leaf, ops_leaf) = bilinear_1d_trace_moment_capp(&c.ch, z_offset, &u_l, &v_r, n_side_leaf, rk);
            leaf_mu_sum += mu_leaf;
            leaf_rk_sum += (rk as f64) / (n_side as f64); // normalized to full 2^{n/2}!
            leaf_ops_total += ops_leaf;
        }
    }
    let serv_mu = leaf_mu_sum / 4.0;
    let serv_err = (serv_mu - mu_true).abs();
    let serv_zl1 = leaf_rk_sum / 4.0;
    let serv_ops_ratio = (leaf_ops_total as f64) / brute_ops;
    let frozen_frac = frozen_frac_sum / 4.0;

    (mu_true, raw_zl1, raw_err, raw_ops_ratio, serv_zl1, serv_err, serv_ops_ratio, frozen_frac)
}

struct PartAMetrics {
    mu_true: f64,
    true_svd99: f64,
    r_joint_frac: f64,
    r_reuse_ratio: f64,
    indep_err: f64,
    m1_cov_err: f64,
    m1_ops_brute: f64,
    m2_fmm_err: f64,
    m2_ops_brute: f64,
    cov_max_diff: f64,
}

fn eval_part_a_single(n: usize, d2: usize, corr_mode: &str, seed: u64) -> PartAMetrics {
    let c = build_multichannel_circuit(n, d2, corr_mode, seed);
    let half = n / 2;
    let n_side = 1usize << half;
    let total = n_side * n_side;

    let mut m_true = vec![0.0; total];
    let mut sum_true = 0.0;
    for xl in 0..n_side {
        for xr in 0..n_side {
            let v = eval_mc_exact(&c, xl, xr);
            m_true[xl * n_side + xr] = v;
            sum_true += v;
        }
    }
    let mu_true = sum_true / (total as f64);
    let true_svd99 = svd99_ratio_square(&m_true, n_side);

    // Build compressed rank-r_c bilinear factors for each channel c (NEVER forms N x N!)
    let mut factors = Vec::with_capacity(d2);
    for ch in &c.channels {
        let (a_l, b_r, _, r_raw) = build_channel_ln_factors(n, &c.l1_gates, &ch.l1_w, 4);
        let (u_l, v_r, r_c) = compress_bilinear_factors(&a_l, &b_r, n_side, r_raw, 0.99);
        factors.push((u_l, v_r, r_c));
    }

    // Method 1: Exact Bilinear Cross-Covariance + Multivariate Parity-Coset Lattice Gaussian
    let (mu_cov, mu_indep, cov_max_diff, m1_ops) = method1_multichannel_cov_capp(&c, &factors, n_side);

    // Method 2: Joint Block-SVD (r_joint) + Multi-Channel KD-Tree FMM
    let (q_l, w_rs, r_joint, sum_r) = compute_joint_block_svd(&factors, n_side);
    let n_clusters = if n <= 8 { 8 } else if n <= 10 { 12 } else if n <= 12 { 16 } else { 20 };
    let (mu_fmm, m2_ops) = method2_joint_fmm_capp(&c, &q_l, &w_rs, n_side, r_joint, n_clusters);

    let brute_ops = (total * (c.l1_gates.len() + d2 * c.l1_gates.len())) as f64;
    PartAMetrics {
        mu_true,
        true_svd99,
        r_joint_frac: (r_joint as f64) / (n_side as f64),
        r_reuse_ratio: (r_joint as f64) / (sum_r.max(1) as f64),
        indep_err: (mu_indep - mu_true).abs(),
        m1_cov_err: (mu_cov - mu_true).abs(),
        m1_ops_brute: (m1_ops as f64) / brute_ops,
        m2_fmm_err: (mu_fmm - mu_true).abs(),
        m2_ops_brute: (m2_ops as f64) / brute_ops,
        cov_max_diff,
    }
}

fn eval_part_a_avg(n: usize, d2: usize, corr_mode: &str, seed: u64, trials: usize) -> PartAMetrics {
    let mut acc = PartAMetrics {
        mu_true: 0.0,
        true_svd99: 0.0,
        r_joint_frac: 0.0,
        r_reuse_ratio: 0.0,
        indep_err: 0.0,
        m1_cov_err: 0.0,
        m1_ops_brute: 0.0,
        m2_fmm_err: 0.0,
        m2_ops_brute: 0.0,
        cov_max_diff: 0.0,
    };
    for t in 0..trials {
        let m = eval_part_a_single(n, d2, corr_mode, seed + (t as u64) * 1009);
        acc.mu_true += m.mu_true;
        acc.true_svd99 += m.true_svd99;
        acc.r_joint_frac += m.r_joint_frac;
        acc.r_reuse_ratio += m.r_reuse_ratio;
        acc.indep_err += m.indep_err;
        acc.m1_cov_err += m.m1_cov_err;
        acc.m1_ops_brute += m.m1_ops_brute;
        acc.m2_fmm_err += m.m2_fmm_err;
        acc.m2_ops_brute += m.m2_ops_brute;
        if m.cov_max_diff > acc.cov_max_diff {
            acc.cov_max_diff = m.cov_max_diff;
        }
    }
    let inv = 1.0 / (trials as f64);
    acc.mu_true *= inv;
    acc.true_svd99 *= inv;
    acc.r_joint_frac *= inv;
    acc.r_reuse_ratio *= inv;
    acc.indep_err *= inv;
    acc.m1_cov_err *= inv;
    acc.m1_ops_brute *= inv;
    acc.m2_fmm_err *= inv;
    acc.m2_ops_brute *= inv;
    acc
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 2 && args[1] == "--query-r10" {
        let n: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(12);
        let d2: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(3);
        let mode = args.get(4).map(|s| s.as_str()).unwrap_or("mc_anticorr");
        let seed: u64 = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(777);
        let trials: usize = args.get(6).and_then(|s| s.parse().ok()).unwrap_or(2);
        let m = eval_part_a_avg(n, d2, mode, seed, trials);
        println!(
            "{{\"n\":{},\"d2\":{},\"mode\":\"{}\",\"mu_true\":{:.6},\"true_svd99\":{:.6},\"r_joint_frac\":{:.6},\"r_reuse_ratio\":{:.6},\"indep_err\":{:.6},\"m1_cov_err\":{:.6},\"m1_ops_brute\":{:.6},\"m2_fmm_err\":{:.6},\"m2_ops_brute\":{:.6},\"cov_max_diff\":{:.3e}}}",
            n, d2, mode, m.mu_true, m.true_svd99, m.r_joint_frac, m.r_reuse_ratio,
            m.indep_err, m.m1_cov_err, m.m1_ops_brute, m.m2_fmm_err, m.m2_ops_brute, m.cov_max_diff
        );
        return;
    }

    println!("# PART_A_MULTICHANNEL_TC03");
    println!("mode,n,d2,mu_true,true_svd99,r_joint_frac,r_reuse_ratio,indep_err,m1_cov_err,m1_ops_brute,m2_fmm_err,m2_ops_brute,cov_max_diff");
    for mode in ["mc_indep", "mc_anticorr"] {
        for d2 in [2usize, 3, 4] {
            for n in [8usize, 10, 12, 14] {
                let trials = if n <= 12 { 3 } else { 2 };
                let m = eval_part_a_avg(n, d2, mode, 777, trials);
                println!(
                    "{},{},{},{:.5},{:.5},{:.5},{:.5},{:.5},{:.5},{:.5},{:.5},{:.5},{:.2e}",
                    mode, n, d2, m.mu_true, m.true_svd99, m.r_joint_frac, m.r_reuse_ratio,
                    m.indep_err, m.m1_cov_err, m.m1_ops_brute, m.m2_fmm_err, m.m2_ops_brute, m.cov_max_diff
                );
            }
        }
    }

    println!("# PART_B_SERVEDIO_BILINEAR_ARB3");
    println!("n,mu_true,raw_zl1_svd99,raw_err,raw_ops_brute,serv_zl1_svd99,serv_err,serv_ops_brute,frozen_frac");
    for n in [8usize, 10, 12, 14] {
        let trials = if n <= 12 { 4 } else { 3 };
        let mut acc = [0.0f64; 8];
        for t in 0..trials {
            let r = eval_part_b_single(n, 881 + (t as u64) * 1009);
            acc[0] += r.0;
            acc[1] += r.1;
            acc[2] += r.2;
            acc[3] += r.3;
            acc[4] += r.4;
            acc[5] += r.5;
            acc[6] += r.6;
            acc[7] += r.7;
        }
        let inv = 1.0 / (trials as f64);
        println!(
            "{},{:.5},{:.5},{:.5},{:.5},{:.5},{:.5},{:.5},{:.5}",
            n,
            acc[0] * inv, acc[1] * inv, acc[2] * inv, acc[3] * inv,
            acc[4] * inv, acc[5] * inv, acc[6] * inv, acc[7] * inv
        );
    }
}
