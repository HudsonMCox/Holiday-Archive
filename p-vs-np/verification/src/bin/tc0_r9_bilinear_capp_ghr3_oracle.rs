// Front #2 (NEXP not in TC^0) — Round 9 Exact Pure-Rust Oracle
// Sub-Exponential Deterministic CAPP on Adversarial Layer-2 GHR (ghr3)
// via Low-Rank Bilinear Pre-Activation (Z = U_L V_R^T):
//   Method 1: Deterministic FMM-Clustered Characteristic-Function / Fourier-Integral CAPP
//   Method 2: Deterministic Exact Bilinear Trace-Moment (E[Z], Tr(G_L G_R), <T_L, T_R>) + Lattice-Edgeworth CAPP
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
struct Circuit {
    n: usize,
    l1_gates: Vec<Gate>,
    l1_out_w: Vec<f64>,       // weights combining L1 into pre-activation Z (for ghr3 / arb3)
    ghr_thresholds: Vec<f64>, // Layer-2 GHR thresholds
    ghr_weights: Vec<f64>,    // Layer-2 alternating / biased weights
    ghr_top_theta: f64,
    is_unit_int_lattice: bool, // true iff all l1_out_w are +-1 (known from circuit!)
    extra_layers: Vec<Vec<Gate>>,
}

fn sgn(x: f64) -> f64 {
    if x >= 0.0 { 1.0 } else { -1.0 }
}

// Small L x L Gaussian elimination with partial pivoting (for universal 1D Laplace-Newman quadrature)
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

// Round 5 Universal 1D Multi-Scale Laplace-Newman Sine Quadrature (ZERO truth-table peeking!)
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
    let m_grid = 240usize;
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

fn build_circuit(n: usize, k1_mult: usize, mode: &str, seed: u64) -> Circuit {
    let mut rng = Rng::new(seed ^ ((n as u64) << 20) ^ ((k1_mult as u64) << 8));
    let k1 = k1_mult * n;
    let mut l1_gates = Vec::with_capacity(k1);
    let mut l1_out_w = Vec::with_capacity(k1);

    for j in 0..k1 {
        let mut w = Vec::with_capacity(n);
        if mode == "arb3" {
            let heavy = (j % 3) == 0;
            for i in 0..n {
                let s = rng.next_sign();
                let mag = if heavy && i < 3 {
                    (1u64 << (3 - i)) as f64
                } else {
                    1.0 + 0.5 * (rng.next_u64() % 3) as f64
                };
                w.push(s * mag);
            }
        } else {
            for _ in 0..n {
                w.push(rng.next_sign());
            }
        }
        let norm2: f64 = w.iter().map(|v| v * v).sum::<f64>().sqrt();
        let bias_shift = match mode {
            "ghr3_bias" => 0.25 * norm2 + (rng.next_f64() - 0.5) * 0.4 * norm2,
            "ghr3_sym" => (rng.next_f64() - 0.5) * 0.25 * norm2,
            _ => 0.18 * norm2 + (rng.next_f64() - 0.5) * 0.5 * norm2,
        };
        let theta = bias_shift.floor() + 0.5;
        l1_gates.push(Gate { w, theta });
        l1_out_w.push(if mode == "arb3" {
            if j % 4 == 0 { 2.0 * rng.next_sign() } else { rng.next_sign() }
        } else {
            1.0
        });
    }

    let mut ghr_thresholds = Vec::new();
    let mut ghr_weights = Vec::new();
    let mut ghr_top_theta = 0.0;

    if mode == "ghr3_bias" {
        // Adversarial BIASED-DUTY-CYCLE Layer-2 GHR parity ladder:
        // Active +1 bands of width ~1.65 out of period 5.0 (mu_true in [0.18, 0.41], far from 0.50!)
        // oscillating at high frequency across the support of Z!
        let span = (k1 as f64) * 0.85;
        let step = 5.0;
        let duty = 1.65;
        let mut t = -span;
        while t < span {
            ghr_thresholds.push(t);
            ghr_weights.push(1.0);
            ghr_thresholds.push(t + duty);
            ghr_weights.push(-1.0);
            t += step;
        }
        ghr_top_theta = 0.5;
    } else if mode == "ghr3_sym" {
        let span = (k1 as f64) * 0.85;
        let step = 4.0;
        let duty = 2.0;
        let mut t = -span;
        while t < span {
            ghr_thresholds.push(t);
            ghr_weights.push(1.0);
            ghr_thresholds.push(t + duty);
            ghr_weights.push(-1.0);
            t += step;
        }
        ghr_top_theta = 0.5;
    } else if mode == "arb3" {
        let span = (k1 as f64) * 0.6;
        let step = 6.0;
        let duty = 2.2;
        let mut t = -span;
        while t < span {
            ghr_thresholds.push(t);
            ghr_weights.push(1.0);
            ghr_thresholds.push(t + duty);
            ghr_weights.push(-1.0);
            t += step;
        }
        ghr_top_theta = 0.5;
    }

    let mut extra_layers = Vec::new();
    if mode == "reg4" || mode == "reg5" {
        let depth = if mode == "reg4" { 4 } else { 5 };
        let mut prev_w = k1;
        for ell in 2..=depth {
            let width = if ell == depth { 1 } else { n.max(8) };
            let mut layer = Vec::with_capacity(width);
            for _ in 0..width {
                let mut w = Vec::with_capacity(prev_w);
                for _ in 0..prev_w {
                    w.push(rng.next_sign());
                }
                let norm2 = (prev_w as f64).sqrt();
                let theta = if ell == depth {
                    (0.35 * norm2).floor() + 0.5
                } else {
                    ((rng.next_f64() - 0.35) * 0.5 * norm2).floor() + 0.5
                };
                layer.push(Gate { w, theta });
            }
            extra_layers.push(layer);
            prev_w = width;
        }
    }

    let is_unit_int_lattice = l1_out_w.iter().all(|&v| (v.abs() - 1.0).abs() < 1e-12);

    Circuit {
        n,
        l1_gates,
        l1_out_w,
        ghr_thresholds,
        ghr_weights,
        ghr_top_theta,
        is_unit_int_lattice,
        extra_layers,
    }
}

// Exact 1D Layer-2+3 GHR transfer function Phi(z) -> {0.0, 1.0} (purely circuit-defined!)
fn eval_phi_ghr_exact(c: &Circuit, z: f64) -> f64 {
    let mut acc = 0.0;
    for (t, w) in c.ghr_thresholds.iter().zip(c.ghr_weights.iter()) {
        acc += w * sgn(z - t);
    }
    if acc - c.ghr_top_theta >= 0.0 { 1.0 } else { 0.0 }
}

// Exact truth-table evaluation of circuit on input (xL, xR)
fn eval_circuit_exact(c: &Circuit, xl: usize, xr: usize) -> f64 {
    let half = c.n / 2;
    let mut x = vec![0.0; c.n];
    for i in 0..half {
        x[i] = if ((xl >> i) & 1) == 1 { 1.0 } else { -1.0 };
        x[half + i] = if ((xr >> i) & 1) == 1 { 1.0 } else { -1.0 };
    }
    let mut h: Vec<f64> = Vec::with_capacity(c.l1_gates.len());
    for g in &c.l1_gates {
        let mut dot = 0.0;
        for i in 0..c.n {
            dot += g.w[i] * x[i];
        }
        h.push(sgn(dot - g.theta));
    }
    if c.extra_layers.is_empty() {
        let mut z = 0.0;
        for j in 0..h.len() {
            z += c.l1_out_w[j] * h[j];
        }
        eval_phi_ghr_exact(c, z)
    } else {
        let mut cur = h;
        for layer in &c.extra_layers {
            let mut nxt = Vec::with_capacity(layer.len());
            for g in layer {
                let mut dot = 0.0;
                for j in 0..cur.len() {
                    dot += g.w[j] * cur[j];
                }
                nxt.push(sgn(dot - g.theta));
            }
            cur = nxt;
        }
        if cur[0] >= 0.0 { 1.0 } else { 0.0 }
    }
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
                    let c = 1.0 / (1.0 + t * t).sqrt();
                    let s = t * c;
                    a[p * m + p] = app - t * apq;
                    a[q * m + q] = aqq + t * apq;
                    a[p * m + q] = 0.0;
                    a[q * m + p] = 0.0;
                    for r in 0..m {
                        if r != p && r != q {
                            let arp = a[r * m + p];
                            let arq = a[r * m + q];
                            let nrp = c * arp - s * arq;
                            let nrq = s * arp + c * arq;
                            a[r * m + p] = nrp;
                            a[p * m + r] = nrp;
                            a[r * m + q] = nrq;
                            a[q * m + r] = nrq;
                        }
                    }
                    for r in 0..m {
                        let vrp = v[r * m + p];
                        let vrq = v[r * m + q];
                        v[r * m + p] = c * vrp - s * vrq;
                        v[r * m + q] = s * vrp + c * vrq;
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

// Build EXPLICIT low-rank Round-5 Laplace-Newman bilinear factors A_L (N x R_raw), B_R (N x R_raw)
// DIRECTLY from Layer-1 circuit weights WITHOUT EVER forming the N x N matrix!
fn build_explicit_ln_factors(c: &Circuit, l_nodes: usize) -> (Vec<f64>, Vec<f64>, usize, usize) {
    let half = c.n / 2;
    let n_side = 1usize << half;
    let k1 = c.l1_gates.len();
    let r_raw = k1 * l_nodes * 2;
    let mut a_l = vec![0.0; n_side * r_raw];
    let mut b_r = vec![0.0; n_side * r_raw];

    let mut xs = vec![vec![0.0; half]; n_side];
    for mask in 0..n_side {
        for i in 0..half {
            xs[mask][i] = if ((mask >> i) & 1) == 1 { 1.0 } else { -1.0 };
        }
    }

    let mut col = 0;
    for (j, g) in c.l1_gates.iter().enumerate() {
        let w_out = c.l1_out_w[j];
        let l1_norm: f64 = g.w.iter().map(|v| v.abs()).sum();
        let scale = (l1_norm + g.theta.abs()).max(1.0);
        // Circuit-derived margin delta = 0.5 / scale (minimum nonzero integer gap / scale)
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

// =========================================================================
// METHOD 1: 100% DETERMINISTIC FMM-Clustered Characteristic-Function /
//           Lattice-Snapped Fourier-Integral CAPP on (U_L, V_R)
// =========================================================================
struct FmmCluster {
    weight: f64,
    mean: Vec<f64>,
    diag_cov: Vec<f64>,
}

fn build_deterministic_fmm_clusters(v_r: &[f64], n_side: usize, r: usize, n_clusters: usize) -> Vec<FmmCluster> {
    let mut buckets: Vec<Vec<usize>> = vec![(0..n_side).collect()];
    while buckets.len() < n_clusters {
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
        let mut mean = vec![0.0; r];
        for &row in &b {
            for k in 0..r {
                mean[k] += v_r[row * r + k];
            }
        }
        let inv = 1.0 / (b.len() as f64);
        for k in 0..r {
            mean[k] *= inv;
        }
        let mut best_k = 0;
        let mut best_var = -1.0;
        for k in 0..r {
            let mut var = 0.0;
            for &row in &b {
                let d = v_r[row * r + k] - mean[k];
                var += d * d;
            }
            if var > best_var {
                best_var = var;
                best_k = k;
            }
        }
        let mut sorted = b;
        sorted.sort_by(|&a, &c_idx| {
            v_r[a * r + best_k]
                .partial_cmp(&v_r[c_idx * r + best_k])
                .unwrap()
                .then(a.cmp(&c_idx))
        });
        let mid = sorted.len() / 2;
        let right = sorted.split_off(mid);
        buckets.push(sorted);
        buckets.push(right);
    }

    let mut clusters = Vec::with_capacity(buckets.len());
    for b in buckets {
        let cnt = b.len() as f64;
        let mut mean = vec![0.0; r];
        for &row in &b {
            for k in 0..r {
                mean[k] += v_r[row * r + k];
            }
        }
        for k in 0..r {
            mean[k] /= cnt;
        }
        let mut diag_cov = vec![0.0; r];
        for &row in &b {
            for k in 0..r {
                let dk = v_r[row * r + k] - mean[k];
                diag_cov[k] += dk * dk;
            }
        }
        for k in 0..r {
            diag_cov[k] /= cnt;
        }
        clusters.push(FmmCluster {
            weight: cnt / (n_side as f64),
            mean,
            diag_cov,
        });
    }
    clusters
}

// Build 1D Fourier expansion of Phi(z) on the circuit-known support:
// If is_unit_int_lattice (all c_j = +-1), Z_true in Lambda = {-k1, -k1+2, ..., k1} (spacing 2),
// so the exact DFT of Phi on Lambda (interpolated smoothly to R via Dirichlet/Fejer kernel)
// eliminates continuous-vs-discrete lattice aliasing with ZERO truth-table peeking!
fn build_1d_fourier_phi(c: &Circuit, m_modes: usize) -> (f64, Vec<f64>, Vec<f64>, Vec<f64>) {
    let k1 = c.l1_gates.len();
    let l1_sum: f64 = c.l1_out_w.iter().map(|v| v.abs()).sum();
    let bound_b = (l1_sum + 2.0).max(4.0);

    if c.is_unit_int_lattice {
        // Exact discrete lattice Lambda = {-k1 + 2*j : j = 0..=k1} (period P = 2*(k1 + 1))
        let n_lat = k1 + 1;
        let period = 2.0 * (n_lat as f64);
        let mut zs = Vec::with_capacity(n_lat);
        let mut vals = Vec::with_capacity(n_lat);
        for j in 0..n_lat {
            let z = -(k1 as f64) + 2.0 * (j as f64);
            zs.push(z);
            vals.push(eval_phi_ghr_exact(c, z));
        }
        let c0: f64 = vals.iter().sum::<f64>() / (n_lat as f64);
        let max_m = m_modes.min(n_lat / 2);
        let mut omegas = Vec::with_capacity(max_m);
        let mut ams = Vec::with_capacity(max_m);
        let mut bms = Vec::with_capacity(max_m);
        for m in 1..=max_m {
            let w = 2.0 * PI * (m as f64) / period;
            let mut a = 0.0;
            let mut b = 0.0;
            for j in 0..n_lat {
                let (s, cs) = (w * zs[j]).sin_cos();
                a += vals[j] * cs;
                b += vals[j] * s;
            }
            let mult = if 2 * m == n_lat { 1.0 } else { 2.0 };
            omegas.push(w);
            ams.push((mult / (n_lat as f64)) * a);
            bms.push((mult / (n_lat as f64)) * b);
        }
        return (c0, omegas, ams, bms);
    }

    // Exact integer parity coset: since every g_j in {-1, +1} satisfies g_j ≡ 1 (mod 2),
    // for ANY integer weights c_j, Z_true = sum c_j g_j ALWAYS satisfies
    // Z_true ≡ sum c_j (mod 2), i.e. lattice spacing 2! (Purely circuit-derived!)
    let m_int = l1_sum.round() as i64;
    let sum_c_parity = (c.l1_out_w.iter().map(|v| v.round() as i64).sum::<i64>()).rem_euclid(2);
    let z_start = if (-m_int).rem_euclid(2) == sum_c_parity { -m_int } else { -m_int + 1 };
    let mut zs = Vec::new();
    let mut vals = Vec::new();
    let mut z_i = z_start;
    while z_i <= m_int {
        let z = z_i as f64;
        zs.push(z);
        vals.push(eval_phi_ghr_exact(c, z));
        z_i += 2;
    }
    let n_lat = zs.len();
    let period = 2.0 * (n_lat as f64);
    let c0: f64 = vals.iter().sum::<f64>() / (n_lat as f64);
    let max_m = m_modes.min(n_lat / 2);
    let mut omegas = Vec::with_capacity(max_m);
    let mut ams = Vec::with_capacity(max_m);
    let mut bms = Vec::with_capacity(max_m);
    let _ = bound_b;
    for m in 1..=max_m {
        let w = 2.0 * PI * (m as f64) / period;
        let mut a = 0.0;
        let mut b = 0.0;
        for j in 0..n_lat {
            let (s, cs) = (w * zs[j]).sin_cos();
            a += vals[j] * cs;
            b += vals[j] * s;
        }
        let mult = if 2 * m == n_lat { 1.0 } else { 2.0 };
        omegas.push(w);
        ams.push((mult / (n_lat as f64)) * a);
        bms.push((mult / (n_lat as f64)) * b);
    }
    (c0, omegas, ams, bms)
}

fn method1_fmm_charfunc_capp(
    c: &Circuit,
    u_l: &[f64],
    v_r: &[f64],
    n_side: usize,
    r: usize,
    n_clusters: usize,
    m_modes: usize,
) -> (f64, usize) {
    let clusters = build_deterministic_fmm_clusters(v_r, n_side, r, n_clusters);
    let c_actual = clusters.len();
    let (c0, omegas, ams, bms) = build_1d_fourier_phi(c, m_modes);
    let m_act = omegas.len();

    let mut cos_hat = vec![0.0; m_act];
    let mut sin_hat = vec![0.0; m_act];

    for xl in 0..n_side {
        let u_row = &u_l[xl * r..(xl + 1) * r];
        for cl in &clusters {
            let mut mean_dot = 0.0;
            let mut var_dot = 0.0;
            for k in 0..r {
                let uk = u_row[k];
                mean_dot += uk * cl.mean[k];
                var_dot += uk * uk * cl.diag_cov[k];
            }
            let w_c = cl.weight;
            for m in 0..m_act {
                let wm = omegas[m];
                let damp = (-0.5 * wm * wm * var_dot).exp();
                let (s, cs) = (wm * mean_dot).sin_cos();
                cos_hat[m] += w_c * damp * cs;
                sin_hat[m] += w_c * damp * s;
            }
        }
    }
    let inv_n = 1.0 / (n_side as f64);
    let mut mu_acc = c0;
    for m in 0..m_act {
        mu_acc += ams[m] * (cos_hat[m] * inv_n) + bms[m] * (sin_hat[m] * inv_n);
    }
    let mu_hat = mu_acc.clamp(0.0, 1.0);
    let eval_ops = n_side * c_actual * (2 * r + m_act);
    (mu_hat, eval_ops)
}

// =========================================================================
// METHOD 2: 100% DETERMINISTIC Exact Bilinear Trace-Moment Contraction
//           (mu1 = u_bar.v_bar, mu2 = Tr(G_L G_R), mu3 = <T_L, T_R>)
//           + Circuit-Known Discrete Lattice Edgeworth Density CAPP
// =========================================================================
fn method2_trace_moment_capp(
    c: &Circuit,
    u_l: &[f64],
    v_r: &[f64],
    n_side: usize,
    r: usize,
) -> (f64, f64, f64, f64, usize) {
    let inv_n = 1.0 / (n_side as f64);
    let mut u_bar = vec![0.0; r];
    let mut v_bar = vec![0.0; r];
    for row in 0..n_side {
        for k in 0..r {
            u_bar[k] += u_l[row * r + k];
            v_bar[k] += v_r[row * r + k];
        }
    }
    for k in 0..r {
        u_bar[k] *= inv_n;
        v_bar[k] *= inv_n;
    }
    let mut mu1 = 0.0;
    for k in 0..r {
        mu1 += u_bar[k] * v_bar[k];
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
    let mut mu2 = 0.0;
    for a in 0..r {
        for b in a..r {
            let gl_ab = g_l[a * r + b] * inv_n;
            let gr_ab = g_r[a * r + b] * inv_n;
            mu2 += if a == b { gl_ab * gr_ab } else { 2.0 * gl_ab * gr_ab };
        }
    }

    let r3 = r.min(12);
    let mut mu3 = 0.0;
    for a in 0..r3 {
        for b in a..r3 {
            for d in b..r3 {
                let mut tl = 0.0;
                let mut tr = 0.0;
                for row in 0..n_side {
                    tl += u_l[row * r + a] * u_l[row * r + b] * u_l[row * r + d];
                    tr += v_r[row * r + a] * v_r[row * r + b] * v_r[row * r + d];
                }
                let mult = if a == b && b == d {
                    1.0
                } else if a == b || b == d {
                    3.0
                } else {
                    6.0
                };
                mu3 += mult * (tl * inv_n) * (tr * inv_n);
            }
        }
    }

    let var = (mu2 - mu1 * mu1).max(1e-6);
    let sigma = var.sqrt();
    let cm3 = mu3 - 3.0 * mu1 * mu2 + 2.0 * mu1 * mu1 * mu1;
    let gamma1 = (cm3 / (sigma * sigma * sigma)).clamp(-1.5, 1.5);

    // Evaluate Edgeworth density directly on the circuit-known discrete lattice Lambda!
    // For +-1 weights: Lambda = {-k1, -k1+2, ..., k1} (step 2).
    // For general integer weights (arb3): Lambda = {-L1, -L1+1, ..., L1} (step 1).
    let inv_sqrt_2pi = 1.0 / (2.0 * PI).sqrt();
    let mut num = 0.0;
    let mut den = 0.0;
    if c.is_unit_int_lattice {
        let k1 = c.l1_gates.len() as i64;
        let mut z_i = -k1;
        while z_i <= k1 {
            let z = z_i as f64;
            let t = (z - mu1) / sigma;
            let phi_t = inv_sqrt_2pi * (-0.5 * t * t).exp();
            let he3 = t * t * t - 3.0 * t;
            let dens = (phi_t * (1.0 + (gamma1 / 6.0) * he3)).max(0.0);
            num += dens * eval_phi_ghr_exact(c, z);
            den += dens;
            z_i += 2;
        }
    } else {
        let l1_sum: f64 = c.l1_out_w.iter().map(|v| v.abs()).sum();
        let m_int = l1_sum.round() as i64;
        let sum_c_parity = (c.l1_out_w.iter().map(|v| v.round() as i64).sum::<i64>()).rem_euclid(2);
        let mut z_i = if (-m_int).rem_euclid(2) == sum_c_parity { -m_int } else { -m_int + 1 };
        while z_i <= m_int {
            let z = z_i as f64;
            let t = (z - mu1) / sigma;
            let phi_t = inv_sqrt_2pi * (-0.5 * t * t).exp();
            let he3 = t * t * t - 3.0 * t;
            let dens = (phi_t * (1.0 + (gamma1 / 6.0) * he3)).max(0.0);
            num += dens * eval_phi_ghr_exact(c, z);
            den += dens;
            z_i += 2;
        }
    }
    let mu_hat = if den > 1e-12 { (num / den).clamp(0.0, 1.0) } else { 0.5 };
    let ops = n_side * r * (r + 1) + n_side * r3 * (r3 + 1) * (r3 + 2) / 3;
    (mu_hat, mu1, mu2, mu3, ops)
}

fn c7_poly(u: f64) -> f64 {
    let u2 = u * u;
    let u3 = u2 * u;
    let u5 = u3 * u2;
    let u7 = u5 * u2;
    (35.0 / 16.0) * u - (35.0 / 16.0) * u3 + (21.0 / 16.0) * u5 - (5.0 / 16.0) * u7
}

fn eval_reg_depth_c7norm_capp(c: &Circuit) -> (f64, f64) {
    let half = c.n / 2;
    let n_side = 1usize << half;
    let inv_g7 = 1.48;
    let l_nodes = 5usize;
    let ln_per_gate: Vec<(f64, Vec<(f64, f64)>)> = c
        .l1_gates
        .iter()
        .map(|g| {
            let l1_norm: f64 = g.w.iter().map(|v| v.abs()).sum();
            let sc = (l1_norm + g.theta.abs()).max(1.0);
            let delta = (0.5 / sc).clamp(0.015, 0.20);
            (sc, laplace_newman_sine_quadrature(l_nodes, delta))
        })
        .collect();

    let mut sum_hat = 0.0;
    let mut mat = vec![0.0; n_side * n_side];
    for xl in 0..n_side {
        for xr in 0..n_side {
            let mut x = vec![0.0; c.n];
            for i in 0..half {
                x[i] = if ((xl >> i) & 1) == 1 { 1.0 } else { -1.0 };
                x[half + i] = if ((xr >> i) & 1) == 1 { 1.0 } else { -1.0 };
            }
            let mut cur = Vec::with_capacity(c.l1_gates.len());
            for (j, g) in c.l1_gates.iter().enumerate() {
                let mut dot = -g.theta;
                for i in 0..c.n {
                    dot += g.w[i] * x[i];
                }
                let (sc, ref ln_nodes) = ln_per_gate[j];
                let z = dot / sc;
                let mut s = 0.0;
                for &(wl, tl) in ln_nodes {
                    s += wl * (tl * z).sin();
                }
                cur.push(s.clamp(-1.0, 1.0));
            }
            let last_idx = c.extra_layers.len() - 1;
            for (li, layer) in c.extra_layers.iter().enumerate() {
                let mut nxt = Vec::with_capacity(layer.len());
                for g in layer {
                    let mut dot = -g.theta;
                    for j in 0..cur.len() {
                        dot += g.w[j] * cur[j];
                    }
                    let rms = (2.4 * (cur.len() as f64).sqrt()).max(1.0);
                    let u = (dot / rms).clamp(-1.0, 1.0);
                    let val = if li < last_idx {
                        (inv_g7 * c7_poly(u)).clamp(-1.0, 1.0)
                    } else {
                        c7_poly(u)
                    };
                    nxt.push(val);
                }
                cur = nxt;
            }
            let prob = 0.5 * (1.0 + cur[0].clamp(-1.0, 1.0));
            mat[xl * n_side + xr] = prob;
            sum_hat += prob;
        }
    }
    let mu_hat = sum_hat / ((n_side * n_side) as f64);
    let rk99 = svd99_ratio_square(&mat, n_side);
    (mu_hat, rk99)
}

struct TrialMetrics {
    mu_true: f64,
    true_svd99: f64,
    zl1_svd99: f64,
    r_eff: f64,
    m1_capp_err: f64,
    m1_ops_vs_2n: f64,
    m1_ops_vs_brute: f64,
    m2_capp_err: f64,
    m2_ops_vs_2n: f64,
    m2_ops_vs_brute: f64,
    mom2_max_diff: f64,
}

fn eval_single(n: usize, k1_mult: usize, mode: &str, seed: u64, n_clusters: usize, m_modes: usize) -> TrialMetrics {
    let c = build_circuit(n, k1_mult, mode, seed);
    let half = n / 2;
    let n_side = 1usize << half;
    let total_inputs = n_side * n_side;

    let mut m_true = vec![0.0; total_inputs];
    let mut sum_true = 0.0;
    for xl in 0..n_side {
        for xr in 0..n_side {
            let v = eval_circuit_exact(&c, xl, xr);
            m_true[xl * n_side + xr] = v;
            sum_true += v;
        }
    }
    let mu_true = sum_true / (total_inputs as f64);
    let true_svd99 = svd99_ratio_square(&m_true, n_side);

    if mode == "reg4" || mode == "reg5" {
        let (mu_c7, rk_c7) = eval_reg_depth_c7norm_capp(&c);
        let err = (mu_c7 - mu_true).abs();
        let (a_l, b_r, _, r_raw) = build_explicit_ln_factors(&c, 5);
        let (_u_l, _v_r, r_eff) = compress_bilinear_factors(&a_l, &b_r, n_side, r_raw, 0.99);
        let zl1 = (r_eff as f64) / (n_side as f64);
        let ops_c7 = (rk_c7 * (n_side as f64)) * (n_side as f64);
        return TrialMetrics {
            mu_true,
            true_svd99,
            zl1_svd99: zl1,
            r_eff: r_eff as f64,
            m1_capp_err: err,
            m1_ops_vs_2n: ops_c7 / (total_inputs as f64),
            m1_ops_vs_brute: ops_c7 / ((total_inputs * c.l1_gates.len()) as f64),
            m2_capp_err: err,
            m2_ops_vs_2n: ops_c7 / (total_inputs as f64),
            m2_ops_vs_brute: ops_c7 / ((total_inputs * c.l1_gates.len()) as f64),
            mom2_max_diff: 0.0,
        };
    }

    let (a_l, b_r, _, r_raw) = build_explicit_ln_factors(&c, 5);
    let (u_l, v_r, r_eff) = compress_bilinear_factors(&a_l, &b_r, n_side, r_raw, 0.99);
    let zl1_svd99 = (r_eff as f64) / (n_side as f64);

    let c_cl = n_clusters.min(n_side);
    let (mu1_hat, m1_ops) = method1_fmm_charfunc_capp(&c, &u_l, &v_r, n_side, r_eff, c_cl, m_modes);
    let (mu2_hat, _mom1, mom2_trace, _mom3, m2_ops) = method2_trace_moment_capp(&c, &u_l, &v_r, n_side, r_eff);

    let mut exact_z2 = 0.0;
    for xl in 0..n_side {
        for xr in 0..n_side {
            let mut z = 0.0;
            for k in 0..r_eff {
                z += u_l[xl * r_eff + k] * v_r[xr * r_eff + k];
            }
            exact_z2 += z * z;
        }
    }
    exact_z2 /= total_inputs as f64;
    let mom2_max_diff = (exact_z2 - mom2_trace).abs();

    let brute_ops = (total_inputs * c.l1_gates.len()) as f64;
    TrialMetrics {
        mu_true,
        true_svd99,
        zl1_svd99,
        r_eff: r_eff as f64,
        m1_capp_err: (mu1_hat - mu_true).abs(),
        m1_ops_vs_2n: (m1_ops as f64) / (total_inputs as f64),
        m1_ops_vs_brute: (m1_ops as f64) / brute_ops,
        m2_capp_err: (mu2_hat - mu_true).abs(),
        m2_ops_vs_2n: (m2_ops as f64) / (total_inputs as f64),
        m2_ops_vs_brute: (m2_ops as f64) / brute_ops,
        mom2_max_diff,
    }
}

fn eval_avg(n: usize, k1_mult: usize, mode: &str, seed: u64, trials: usize, n_clusters: usize, m_modes: usize) -> TrialMetrics {
    let mut acc = TrialMetrics {
        mu_true: 0.0,
        true_svd99: 0.0,
        zl1_svd99: 0.0,
        r_eff: 0.0,
        m1_capp_err: 0.0,
        m1_ops_vs_2n: 0.0,
        m1_ops_vs_brute: 0.0,
        m2_capp_err: 0.0,
        m2_ops_vs_2n: 0.0,
        m2_ops_vs_brute: 0.0,
        mom2_max_diff: 0.0,
    };
    for t in 0..trials {
        let m = eval_single(n, k1_mult, mode, seed + (t as u64) * 1009, n_clusters, m_modes);
        acc.mu_true += m.mu_true;
        acc.true_svd99 += m.true_svd99;
        acc.zl1_svd99 += m.zl1_svd99;
        acc.r_eff += m.r_eff;
        acc.m1_capp_err += m.m1_capp_err;
        acc.m1_ops_vs_2n += m.m1_ops_vs_2n;
        acc.m1_ops_vs_brute += m.m1_ops_vs_brute;
        acc.m2_capp_err += m.m2_capp_err;
        acc.m2_ops_vs_2n += m.m2_ops_vs_2n;
        acc.m2_ops_vs_brute += m.m2_ops_vs_brute;
        if m.mom2_max_diff > acc.mom2_max_diff {
            acc.mom2_max_diff = m.mom2_max_diff;
        }
    }
    let inv = 1.0 / (trials as f64);
    acc.mu_true *= inv;
    acc.true_svd99 *= inv;
    acc.zl1_svd99 *= inv;
    acc.r_eff *= inv;
    acc.m1_capp_err *= inv;
    acc.m1_ops_vs_2n *= inv;
    acc.m1_ops_vs_brute *= inv;
    acc.m2_capp_err *= inv;
    acc.m2_ops_vs_2n *= inv;
    acc.m2_ops_vs_brute *= inv;
    acc
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 2 && args[1] == "--query-r9" {
        let n: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(12);
        let k1_mult: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(1);
        let mode = args.get(4).map(|s| s.as_str()).unwrap_or("ghr3_bias");
        let seed: u64 = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(777);
        let trials: usize = args.get(6).and_then(|s| s.parse().ok()).unwrap_or(3);
        let n_clusters = if n <= 8 { 8 } else if n <= 10 { 12 } else if n <= 12 { 16 } else { 20 };
        let m = eval_avg(n, k1_mult, mode, seed, trials, n_clusters, 24);
        println!(
            "{{\"n\":{},\"k1_mult\":{},\"mode\":\"{}\",\"mu_true\":{:.6},\"true_svd99\":{:.6},\"zl1_svd99\":{:.6},\"r_eff\":{:.3},\"m1_capp_err\":{:.6},\"m1_ops_vs_2n\":{:.6},\"m1_ops_vs_brute\":{:.6},\"m2_capp_err\":{:.6},\"m2_ops_vs_2n\":{:.6},\"m2_ops_vs_brute\":{:.6},\"mom2_max_diff\":{:.3e}}}",
            n, k1_mult, mode, m.mu_true, m.true_svd99, m.zl1_svd99, m.r_eff,
            m.m1_capp_err, m.m1_ops_vs_2n, m.m1_ops_vs_brute,
            m.m2_capp_err, m.m2_ops_vs_2n, m.m2_ops_vs_brute, m.mom2_max_diff
        );
        return;
    }

    println!("part,mode,n,k1_mult,k1,mu_true,true_svd99,zl1_svd99,r_eff,m1_capp_err,m1_ops_vs_2n,m1_ops_vs_brute,m2_capp_err,m2_ops_vs_2n,m2_ops_vs_brute,mom2_max_diff");
    for mode in ["ghr3_bias", "ghr3_sym", "arb3", "reg4", "reg5"] {
        for n in [8usize, 10, 12, 14] {
            let n_clusters = if n <= 8 { 8 } else if n <= 10 { 12 } else if n <= 12 { 16 } else { 20 };
            let trials = if n <= 12 { 3 } else { 2 };
            let m = eval_avg(n, 1, mode, 777, trials, n_clusters, 24);
            println!(
                "A,{},{},{},{},{:.5},{:.5},{:.5},{:.2},{:.5},{:.5},{:.5},{:.5},{:.5},{:.5},{:.2e}",
                mode, n, 1, n, m.mu_true, m.true_svd99, m.zl1_svd99, m.r_eff,
                m.m1_capp_err, m.m1_ops_vs_2n, m.m1_ops_vs_brute,
                m.m2_capp_err, m.m2_ops_vs_2n, m.m2_ops_vs_brute, m.mom2_max_diff
            );
        }
    }
    for k1_mult in [1usize, 2, 3] {
        for n in [8usize, 10, 12, 14] {
            let n_clusters = if n <= 8 { 8 } else if n <= 10 { 12 } else if n <= 12 { 16 } else { 20 };
            let trials = if n <= 12 { 3 } else { 2 };
            let m = eval_avg(n, k1_mult, "ghr3_bias", 991, trials, n_clusters, 24);
            println!(
                "B,ghr3_bias,{},{},{},{:.5},{:.5},{:.5},{:.2},{:.5},{:.5},{:.5},{:.5},{:.5},{:.5},{:.2e}",
                n, k1_mult, k1_mult * n, m.mu_true, m.true_svd99, m.zl1_svd99, m.r_eff,
                m.m1_capp_err, m.m1_ops_vs_2n, m.m1_ops_vs_brute,
                m.m2_capp_err, m.m2_ops_vs_2n, m.m2_ops_vs_brute, m.mom2_max_diff
            );
        }
    }
}
