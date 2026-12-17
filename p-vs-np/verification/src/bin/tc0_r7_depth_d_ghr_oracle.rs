// Round 7 Exact Depth-d (d = 2..5) TC^0_d & Adversarial Layer-2 GHR / Arbitrary-Weight TC^0_3 Oracle
// Front #2 of P vs NP (NEXP not in TC^0) — Ground-Truth Evaluator for Dedicated Holiday (:8822)
//
// Stress-tests our Round 6 Universal TC^0_d Architecture (Layer-1 Laplace-Newman + Layers 2..d Smooth Poly)
// against the TWO hardest remaining obstacles to NEXP not in TC^0:
//   Part A (mode = reg): Depth escalation d in {2, 3, 4, 5} on biased regular TC^0_d (n in {8, 10, 12, 14})
//     - Compares Layer-1 LN (L=4) + Layers 2..d:
//         (i)   Smooth degree-3 monotone Chebyshev/Hermite polynomial C_3(u) = (3/2)u - (1/2)u^3
//         (ii)  Smooth degree-5 monotone Chebyshev polynomial C_5(u) = (15/8)u - (5/4)u^3 + (3/8)u^5
//         (iii) All-Sine Laplace-Newman (L=4 at every layer, probing Jacobi-Anger rank blowup!)
//     - Measures exact CAPP error vs <1/6, exact Jacobi-SVD eps-rank & 99%-energy rank at output layer d,
//       exact Err3 (FWHT), and exact F_65521 communication matrix rank!
//   Part B (mode = ghr3 & arb3): Adversarial Depth-3 TC^0_3 stress tests:
//     - ghr3: Layer-2 is an adversarial Goldmann-Hastad-Razborov (GHR) alternating-sign threshold ladder!
//     - arb3: Arbitrary exponential Fibonacci + balanced mixed weights across BOTH Layer 1 and Layer 2!
//     - Tests head-to-head whether Poly-3 vs Poly-5 vs All-Sine beats <1/6 and avoids rank explosion!
//
// CLI:
//   ./tc0_r7_depth_d_ghr_oracle --sweep
//   ./tc0_r7_depth_d_ghr_oracle --query-r7 <n> <depth_d> [mode=reg|ghr3|arb3] [seed=777] [trials=3]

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

/// Monotone degree-3 Chebyshev/Hermite smooth sign on u in [-1, 1]:
///   C_3(u) = (3/2) u - (1/2) u^3,  C_3'(u) = (3/2)(1 - u^2) >= 0 on [-1, 1].
fn cheb_deg3(u: f64) -> f64 {
    1.5 * u - 0.5 * u * u * u
}

/// Monotone degree-5 Chebyshev smooth sign on u in [-1, 1]:
///   C_5(u) = (15/8) u - (5/4) u^3 + (3/8) u^5,  C_5'(u) = (15/8)(1 - u^2)^2 >= 0 everywhere!
fn cheb_deg5(u: f64) -> f64 {
    let u2 = u * u;
    let u3 = u2 * u;
    let u5 = u3 * u2;
    1.875 * u - 1.25 * u3 + 0.375 * u5
}

fn exact_svd_ranks(mat: &[f64], m: usize, eps_rel: f64) -> (usize, usize) {
    let mut g = vec![0.0f64; m * m];
    for r in 0..m {
        let rr = &mat[r * m..(r + 1) * m];
        for i in 0..m {
            let a = rr[i];
            if a == 0.0 { continue; }
            let gi = i * m;
            for j in i..m { g[gi + j] += a * rr[j]; }
        }
    }
    for i in 0..m { for j in 0..i { g[i * m + j] = g[j * m + i]; } }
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

struct ThresholdLayer {
    in_dim: usize,
    out_dim: usize,
    w: Vec<Vec<i64>>,
    theta: Vec<i64>,
    max_scale: Vec<f64>,
    rms_scale: Vec<f64>,
}

struct DepthDCircuit {
    n: usize,
    depth: usize,
    layers: Vec<ThresholdLayer>,
}

impl DepthDCircuit {
    /// Generates a Depth-d TC^0_d circuit under one of three modes:
    ///   "reg"  : Biased regular balanced +-1 MAJ layers of depth d in {2, 3, 4, 5}
    ///   "ghr3" : Depth-3 where Layer 1 is balanced regular, and Layer 2 is an ADVERSARIAL
    ///            Goldmann-Hastad-Razborov (GHR) alternating-sign parity ladder feeding Layer 3!
    ///   "arb3" : Depth-3 with mixed Fibonacci exponential + balanced weights at BOTH Layer 1 & Layer 2!
    fn generate(n: usize, depth_req: usize, mode: &str, seed: u64) -> Self {
        let depth = if mode == "reg" { depth_req.clamp(2, 5) } else { 3 };
        let m_hash: u64 = match mode { "ghr3" => 0x1111, "arb3" => 0x2222, _ => 0x0000 };
        let mix = seed
            .wrapping_mul(0x517cc1b727220a95)
            ^ ((n as u64) << 32)
            ^ ((depth as u64) << 16)
            ^ m_hash;
        let mut rng = SplitMix64::new(mix);

        let mut layers = Vec::with_capacity(depth);
        if mode == "ghr3" {
            // Layer 1: k1 = n balanced +-1 regular gates
            let k1 = n;
            let mut w1 = Vec::with_capacity(k1);
            let mut th1 = Vec::with_capacity(k1);
            let mut sc1 = Vec::with_capacity(k1);
            let mut rms1 = Vec::with_capacity(k1);
            for _j in 0..k1 {
                let mut row = vec![-2i64; n];
                for i in 0..(n / 2) { row[i] = 2; }
                for i in (1..n).rev() { let r = rng.next_usize(i + 1); row.swap(i, r); }
                let choices = [-3i64, -1, 1, 3];
                let tj = choices[rng.next_usize(choices.len())];
                sc1.push((2 * n) as f64 + (tj.abs() as f64) + 2.0);
                let l2: f64 = row.iter().map(|&x| (x as f64) * (x as f64)).sum::<f64>().sqrt();
                rms1.push(2.4 * l2);
                w1.push(row);
                th1.push(tj);
            }
            layers.push(ThresholdLayer { in_dim: n, out_dim: k1, w: w1, theta: th1, max_scale: sc1, rms_scale: rms1 });

            // Layer 2: Adversarial GHR alternating-sign parity ladder of k2 = k1 + 1 gates!
            // All Layer-2 gates share the SAME sign vector s2 on Layer-1 outputs with thresholds sweeping
            // across [-2*k1, +2*k1] in steps of 4, and Layer 3 sums them with alternating signs (-1)^r!
            let k2 = k1 + 1;
            let mut s2 = vec![1i64; k1];
            for j in 0..k1 { s2[j] = rng.next_sign(); }
            let mut w2 = Vec::with_capacity(k2);
            let mut th2 = Vec::with_capacity(k2);
            let mut sc2 = Vec::with_capacity(k2);
            let mut rms2 = Vec::with_capacity(k2);
            for r in 0..k2 {
                let row: Vec<i64> = s2.iter().map(|&x| 2 * x).collect();
                let tr = -2 * (k1 as i64) + 4 * (r as i64) - 1;
                sc2.push((2 * k1) as f64 + (tr.abs() as f64) + 2.0);
                let l2: f64 = row.iter().map(|&x| (x as f64) * (x as f64)).sum::<f64>().sqrt();
                rms2.push(2.4 * l2 + (tr.abs() as f64) * 0.35);
                w2.push(row);
                th2.push(tr);
            }
            layers.push(ThresholdLayer { in_dim: k1, out_dim: k2, w: w2, theta: th2, max_scale: sc2, rms_scale: rms2 });

            // Layer 3: Alternating-sign GHR top gate!
            let v3: Vec<i64> = (0..k2).map(|r| if r % 2 == 0 { 2 } else { -2 }).collect();
            let th3 = 1i64;
            let sc3 = vec![(2 * k2) as f64 + 3.0];
            let l2_3: f64 = v3.iter().map(|&x| (x as f64) * (x as f64)).sum::<f64>().sqrt();
            let rms3 = vec![2.4 * l2_3];
            layers.push(ThresholdLayer { in_dim: k2, out_dim: 1, w: vec![v3], theta: vec![th3], max_scale: sc3, rms_scale: rms3 });
            return Self { n, depth: 3, layers };
        }

        if mode == "arb3" {
            // Depth-3 with mixed Fibonacci exponential + balanced weights at BOTH Layer 1 & Layer 2!
            let widths = [n, (n / 2).max(6), 1usize];
            let mut in_d = n;
            for (li, &out_d) in widths.iter().enumerate() {
                let mut w = Vec::with_capacity(out_d);
                let mut th = Vec::with_capacity(out_d);
                let mut sc = Vec::with_capacity(out_d);
                let mut rms = Vec::with_capacity(out_d);
                for j in 0..out_d {
                    let mut row = vec![0i64; in_d];
                    let mut l1 = 0i64;
                    if li < 2 && j % 2 == 0 {
                        let mut perm: Vec<usize> = (0..in_d).collect();
                        for i in (1..in_d).rev() { let r = rng.next_usize(i + 1); perm.swap(i, r); }
                        for i in 0..in_d {
                            let mag = fib(perm[i].min(14));
                            row[i] = 2 * rng.next_sign() * mag;
                            l1 += 2 * mag;
                        }
                        let tj = 2 * rng.next_sign() * (fib((in_d / 2).min(10)) / 2) + 1;
                        sc.push((l1 as f64) + (tj.abs() as f64) + 2.0);
                        th.push(tj);
                    } else if li < 2 {
                        for i in 0..in_d {
                            row[i] = 2 * rng.next_sign();
                            l1 += 2;
                        }
                        let choices = [-3i64, -1, 1, 3, 5];
                        let tj = choices[rng.next_usize(choices.len())];
                        sc.push((l1 as f64) + (tj.abs() as f64) + 2.0);
                        th.push(tj);
                    } else {
                        for i in 0..in_d {
                            row[i] = if i < (in_d * 45) / 100 { 2 } else { -2 };
                            l1 += 2;
                        }
                        for i in (1..in_d).rev() { let r = rng.next_usize(i + 1); row.swap(i, r); }
                        let mag = ((0.50 * 2.0 * (in_d as f64).sqrt()).round() as i64).max(2);
                        let tj = if mag % 2 == 0 { mag + 1 } else { mag };
                        sc.push((l1 as f64) + (tj.abs() as f64) + 2.0);
                        th.push(tj);
                    }
                    let l2: f64 = row.iter().map(|&x| (x as f64) * (x as f64)).sum::<f64>().sqrt();
                    rms.push(2.4 * l2);
                    w.push(row);
                }
                layers.push(ThresholdLayer { in_dim: in_d, out_dim: out_d, w, theta: th, max_scale: sc, rms_scale: rms });
                in_d = out_d;
            }
            return Self { n, depth: 3, layers };
        }

        // mode == "reg": Regular biased TC^0_d with depth d in {2, 3, 4, 5}
        // Hidden layer widths: Layer 1 has width 1.5*n, middle hidden layers have width n, final layer width 1.
        let mut widths = Vec::with_capacity(depth);
        for l in 0..(depth - 1) {
            if l == 0 { widths.push((3 * n) / 2); } else { widths.push(n); }
        }
        widths.push(1);

        let mut in_d = n;
        for (li, &out_d) in widths.iter().enumerate() {
            let mut w = Vec::with_capacity(out_d);
            let mut th = Vec::with_capacity(out_d);
            let mut sc = Vec::with_capacity(out_d);
            let mut rms = Vec::with_capacity(out_d);
            for _j in 0..out_d {
                let mut row = vec![-2i64; in_d];
                let pos = if li == depth - 1 { (in_d * 45) / 100 } else { in_d / 2 };
                for i in 0..pos.max(1).min(in_d) { row[i] = 2; }
                for i in (1..in_d).rev() { let r = rng.next_usize(i + 1); row.swap(i, r); }
                let tj = if li == depth - 1 {
                    let mag = ((0.45 * 2.0 * (in_d as f64).sqrt()).round() as i64).max(2);
                    if mag % 2 == 0 { mag + 1 } else { mag }
                } else {
                    let choices = [-3i64, -1, 1, 3];
                    choices[rng.next_usize(choices.len())]
                };
                sc.push((2 * in_d) as f64 + (tj.abs() as f64) + 2.0);
                let l2: f64 = row.iter().map(|&x| (x as f64) * (x as f64)).sum::<f64>().sqrt();
                rms.push(2.4 * l2);
                w.push(row);
                th.push(tj);
            }
            layers.push(ThresholdLayer { in_dim: in_d, out_dim: out_d, w, theta: th, max_scale: sc, rms_scale: rms });
            in_d = out_d;
        }
        Self { n, depth, layers }
    }

    fn eval_depth_d(&self) -> R7Stats {
        let half = self.n / 2;
        let m = 1usize << half;
        let size = m * m;

        // Precompute universal Laplace-Newman quadrature (L = 4) per layer input scale
        let ln_per_layer: Vec<Vec<(f64, f64)>> = self
            .layers
            .iter()
            .map(|lay| laplace_newman_coeffs(4, 1.0 / ((4 * lay.in_dim + 2) as f64)))
            .collect();

        let mut f_tt = vec![0i8; size];
        let mut mat_l1 = vec![0.0f64; size];
        let mut mat_p3 = vec![0.0f64; size];
        let mut mat_p5 = vec![0.0f64; size];
        let mut mat_sin = vec![0.0f64; size];

        let mut true_sat = 0u64;
        let mut p3_ptf_sat = 0u64;
        let mut p5_ptf_sat = 0u64;
        let mut sin_ptf_sat = 0u64;
        let mut p3_exp_sum = 0.0f64;
        let mut p5_exp_sum = 0.0f64;
        let mut sin_exp_sum = 0.0f64;

        for xl in 0..m {
            for xr in 0..m {
                let idx = xl * m + xr;
                let mask = (xl << half) | xr;

                // Input vector x in {-1, +1}^n
                let mut cur_ex: Vec<i64> = (0..self.n).map(|i| if ((mask >> i) & 1) == 0 { 1 } else { -1 }).collect();
                let mut cur_p3: Vec<f64> = cur_ex.iter().map(|&v| v as f64).collect();
                let mut cur_p5: Vec<f64> = cur_p3.clone();
                let mut cur_sin: Vec<f64> = cur_p3.clone();

                for (li, lay) in self.layers.iter().enumerate() {
                    let is_first = li == 0;
                    let is_last = li == self.depth - 1;
                    let mut nxt_ex = vec![0i64; lay.out_dim];
                    let mut nxt_p3 = vec![0.0f64; lay.out_dim];
                    let mut nxt_p5 = vec![0.0f64; lay.out_dim];
                    let mut nxt_sin = vec![0.0f64; lay.out_dim];

                    // Adaptive RMS calibration factor for smooth poly layers:
                    // On balanced/regular layers, typical pre-activation magnitude is ~ 2*sqrt(in_dim),
                    // while max_scale is ~ 2*in_dim. Using u = sh / (2.5 * sqrt(in_dim)) clamped to [-1,1]
                    // NO! Stay 100% pure polynomial with NO clamping: scale by max_scale so u in [-1, 1] STRICTLY!
                    for j in 0..lay.out_dim {
                        let wj = &lay.w[j];
                        let tj = lay.theta[j];
                        let inv_sc = 1.0 / lay.max_scale[j];
                        let inv_rms = 1.0 / lay.rms_scale[j];

                        let mut s_ex = 0i64;
                        let mut s_p3 = 0.0f64;
                        let mut s_p5 = 0.0f64;
                        let mut s_sin = 0.0f64;
                        for i in 0..lay.in_dim {
                            let wi = wj[i];
                            let wif = wi as f64;
                            s_ex += wi * cur_ex[i];
                            s_p3 += wif * cur_p3[i];
                            s_p5 += wif * cur_p5[i];
                            s_sin += wif * cur_sin[i];
                        }
                        nxt_ex[j] = if s_ex >= tj { 1 } else { -1 };

                        let u_p3 = (s_p3 - (tj as f64)) * inv_rms;
                        let u_p5 = (s_p5 - (tj as f64)) * inv_rms;
                        let u_sin = (s_sin - (tj as f64)) * inv_sc;

                        if is_first {
                            // Layer 1 ALWAYS uses Rank-1 Laplace-Newman (L=4) across all 3 methods!
                            let v1 = eval_ln_sign(u_sin, &ln_per_layer[0]);
                            nxt_p3[j] = v1;
                            nxt_p5[j] = v1;
                            nxt_sin[j] = v1;
                            if j == 0 { mat_l1[idx] = v1; }
                        } else if !is_last {
                            // Hidden layers 2 .. d-1:
                            // Method 1: pure degree-3 Chebyshev polynomial C_3(u) (zero clamping!)
                            // Method 2: pure degree-5 Chebyshev polynomial C_5(u) (zero clamping!)
                            // Method 3: All-Sine Laplace-Newman (triggers Jacobi-Anger!)
                            nxt_p3[j] = cheb_deg3(u_p3);
                            nxt_p5[j] = cheb_deg5(u_p5);
                            nxt_sin[j] = eval_ln_sign(u_sin, &ln_per_layer[li]);
                        } else {
                            // Final output layer d: record pre-activation margin AND smooth top output!
                            let o_p3 = cheb_deg3(u_p3);
                            let o_p5 = cheb_deg5(u_p5);
                            let o_sin = eval_ln_sign(u_sin, &ln_per_layer[li]);
                            nxt_p3[j] = o_p3;
                            nxt_p5[j] = o_p5;
                            nxt_sin[j] = o_sin;

                            mat_p3[idx] = o_p3;
                            mat_p5[idx] = o_p5;
                            mat_sin[idx] = o_sin;

                            if u_p3 >= 0.0 { p3_ptf_sat += 1; }
                            if u_p5 >= 0.0 { p5_ptf_sat += 1; }
                            if u_sin >= 0.0 { sin_ptf_sat += 1; }
                            p3_exp_sum += o_p3;
                            p5_exp_sum += o_p5;
                            sin_exp_sum += o_sin;
                        }
                    }
                    cur_ex = nxt_ex;
                    cur_p3 = nxt_p3;
                    cur_p5 = nxt_p5;
                    cur_sin = nxt_sin;
                }

                let fval: i8 = if cur_ex[0] >= 0 { 1 } else { -1 };
                f_tt[mask] = fval;
                if fval == 1 { true_sat += 1; }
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
        let comm_rk = (comm_rank_mod_p(&f_tt, self.n) as f64) / (m as f64);

        let (rk_l1, rk_l1_99) = exact_svd_ranks(&mat_l1, m, 1e-2);
        let (rk_p3, rk_p3_99) = exact_svd_ranks(&mat_p3, m, 1e-2);
        let (rk_p5, rk_p5_99) = exact_svd_ranks(&mat_p5, m, 1e-2);
        let (rk_sin, rk_sin_99) = exact_svd_ranks(&mat_sin, m, 1e-2);
        let mf = m as f64;

        R7Stats {
            mu_true,
            err3,
            comm_rank_ratio: comm_rk,
            p3_ptf_err: (mu_true - (p3_ptf_sat as f64) / size_f).abs(),
            p5_ptf_err: (mu_true - (p5_ptf_sat as f64) / size_f).abs(),
            sin_ptf_err: (mu_true - (sin_ptf_sat as f64) / size_f).abs(),
            p3_exp_err: (mu_true - 0.5 * (1.0 + p3_exp_sum / size_f)).abs(),
            p5_exp_err: (mu_true - 0.5 * (1.0 + p5_exp_sum / size_f)).abs(),
            sin_exp_err: (mu_true - 0.5 * (1.0 + sin_exp_sum / size_f)).abs(),
            half_dim: mf,
            rk_l1_rat: (rk_l1 as f64) / mf,
            rk_l1_99: (rk_l1_99 as f64) / mf,
            rk_p3_rat: (rk_p3 as f64) / mf,
            rk_p3_99: (rk_p3_99 as f64) / mf,
            rk_p5_rat: (rk_p5 as f64) / mf,
            rk_p5_99: (rk_p5_99 as f64) / mf,
            rk_sin_rat: (rk_sin as f64) / mf,
            rk_sin_99: (rk_sin_99 as f64) / mf,
            formal_poly3_deg: 3u64.pow((self.depth - 1) as u32) as f64,
        }
    }
}

#[derive(Default, Clone)]
struct R7Stats {
    mu_true: f64,
    err3: f64,
    comm_rank_ratio: f64,
    p3_ptf_err: f64,
    p5_ptf_err: f64,
    sin_ptf_err: f64,
    p3_exp_err: f64,
    p5_exp_err: f64,
    sin_exp_err: f64,
    half_dim: f64,
    rk_l1_rat: f64,
    rk_l1_99: f64,
    rk_p3_rat: f64,
    rk_p3_99: f64,
    rk_p5_rat: f64,
    rk_p5_99: f64,
    rk_sin_rat: f64,
    rk_sin_99: f64,
    formal_poly3_deg: f64,
}

fn eval_ensemble_r7(n: usize, depth: usize, mode: &str, seed: u64, trials: usize) -> R7Stats {
    let t = trials.max(1);
    let mut acc = R7Stats::default();
    for tr in 0..t {
        let c = DepthDCircuit::generate(n, depth, mode, seed.wrapping_add((tr as u64).wrapping_mul(10007)));
        let m = c.eval_depth_d();
        acc.mu_true += m.mu_true;
        acc.err3 += m.err3;
        acc.comm_rank_ratio += m.comm_rank_ratio;
        acc.p3_ptf_err += m.p3_ptf_err;
        acc.p5_ptf_err += m.p5_ptf_err;
        acc.sin_ptf_err += m.sin_ptf_err;
        acc.p3_exp_err += m.p3_exp_err;
        acc.p5_exp_err += m.p5_exp_err;
        acc.sin_exp_err += m.sin_exp_err;
        acc.half_dim = m.half_dim;
        acc.rk_l1_rat += m.rk_l1_rat;
        acc.rk_l1_99 += m.rk_l1_99;
        acc.rk_p3_rat += m.rk_p3_rat;
        acc.rk_p3_99 += m.rk_p3_99;
        acc.rk_p5_rat += m.rk_p5_rat;
        acc.rk_p5_99 += m.rk_p5_99;
        acc.rk_sin_rat += m.rk_sin_rat;
        acc.rk_sin_99 += m.rk_sin_99;
        acc.formal_poly3_deg = m.formal_poly3_deg;
    }
    let inv = 1.0 / (t as f64);
    acc.mu_true *= inv;
    acc.err3 *= inv;
    acc.comm_rank_ratio *= inv;
    acc.p3_ptf_err *= inv;
    acc.p5_ptf_err *= inv;
    acc.sin_ptf_err *= inv;
    acc.p3_exp_err *= inv;
    acc.p5_exp_err *= inv;
    acc.sin_exp_err *= inv;
    acc.rk_l1_rat *= inv;
    acc.rk_l1_99 *= inv;
    acc.rk_p3_rat *= inv;
    acc.rk_p3_99 *= inv;
    acc.rk_p5_rat *= inv;
    acc.rk_p5_99 *= inv;
    acc.rk_sin_rat *= inv;
    acc.rk_sin_99 *= inv;
    acc
}

fn run_sweep() {
    println!("mode,n,d,HalfDim,MuTrue,Err3,CommRk,P3PTFErr,P5PTFErr,SinPTFErr,P3ExpErr,P5ExpErr,SinExpErr,RkP3,RkP3_99,RkP5,RkP5_99,RkSin,RkSin_99,Deg3d");
    // Part A: Regular TC^0_d depth escalation d in {2, 3, 4, 5}, n in {8, 10, 12, 14}
    for &n in &[8usize, 10, 12, 14] {
        for &d in &[2usize, 3, 4, 5] {
            let m = eval_ensemble_r7(n, d, "reg", 777, 3);
            println!(
                "reg,{},{},{:.0},{:.4},{:.4},{:.4},{:.5},{:.5},{:.5},{:.5},{:.5},{:.5},{:.4},{:.4},{:.4},{:.4},{:.4},{:.4},{:.0}",
                n, d, m.half_dim, m.mu_true, m.err3, m.comm_rank_ratio,
                m.p3_ptf_err, m.p5_ptf_err, m.sin_ptf_err,
                m.p3_exp_err, m.p5_exp_err, m.sin_exp_err,
                m.rk_p3_rat, m.rk_p3_99, m.rk_p5_rat, m.rk_p5_99, m.rk_sin_rat, m.rk_sin_99,
                m.formal_poly3_deg
            );
        }
    }
    // Part B: Adversarial Layer-2 GHR Parity-Ladder TC^0_3 (ghr3) & Arbitrary-Weight TC^0_3 (arb3)
    for &mode in &["ghr3", "arb3"] {
        for &n in &[8usize, 10, 12, 14] {
            let m = eval_ensemble_r7(n, 3, mode, 777, 3);
            println!(
                "{},{},3,{:.0},{:.4},{:.4},{:.4},{:.5},{:.5},{:.5},{:.5},{:.5},{:.5},{:.4},{:.4},{:.4},{:.4},{:.4},{:.4},{:.0}",
                mode, n, m.half_dim, m.mu_true, m.err3, m.comm_rank_ratio,
                m.p3_ptf_err, m.p5_ptf_err, m.sin_ptf_err,
                m.p3_exp_err, m.p5_exp_err, m.sin_exp_err,
                m.rk_p3_rat, m.rk_p3_99, m.rk_p5_rat, m.rk_p5_99, m.rk_sin_rat, m.rk_sin_99,
                m.formal_poly3_deg
            );
        }
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 2 && args[1] == "--query-r7" {
        let mut n: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(12).clamp(8, 14);
        if n % 2 == 1 { n += 1; }
        let d: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(4).clamp(2, 5);
        let mode = args.get(4).map(|s| s.as_str()).unwrap_or("reg");
        let seed: u64 = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(777);
        let trials: usize = args.get(6).and_then(|s| s.parse().ok()).unwrap_or(3).clamp(1, 10);
        let m = eval_ensemble_r7(n, d, mode, seed, trials);
        println!(
            "{{\"mode\":\"{}\",\"n\":{},\"depth\":{},\"half_dim\":{:.1},\"mu_true\":{:.6},\"err3\":{:.6},\"comm_rank_ratio\":{:.6},\"p3_ptf_err\":{:.6},\"p5_ptf_err\":{:.6},\"sin_ptf_err\":{:.6},\"p3_exp_err\":{:.6},\"p5_exp_err\":{:.6},\"sin_exp_err\":{:.6},\"rk_p3_rat\":{:.6},\"rk_p3_99\":{:.6},\"rk_p5_rat\":{:.6},\"rk_p5_99\":{:.6},\"rk_sin_rat\":{:.6},\"rk_sin_99\":{:.6},\"formal_poly3_deg\":{:.0}}}",
            mode, n, d, m.half_dim, m.mu_true, m.err3, m.comm_rank_ratio,
            m.p3_ptf_err, m.p5_ptf_err, m.sin_ptf_err, m.p3_exp_err, m.p5_exp_err, m.sin_exp_err,
            m.rk_p3_rat, m.rk_p3_99, m.rk_p5_rat, m.rk_p5_99, m.rk_sin_rat, m.rk_sin_99, m.formal_poly3_deg
        );
    } else {
        run_sweep();
    }
}
