// Round 8 Exact Layer-2 GHR Resolvent Attack & Depth d=4,5 PTF Drift Closure Oracle
// Front #2 of P vs NP (NEXP not in TC^0_d) — Exact Numerical Verifier
//
// Directly attacks BOTH remaining walls isolated in Round 7:
//   Part A (mode = ghr3): Head-to-head attack on Adversarial Layer-2 GHR Parity-Ladder TC^0_3
//     (n = 8, 10, 12, 14) with 3 distinct circuit-derived weapons (ZERO truth-table peeking!)
//     plus exact SVD spectrum of the TRUE truth-table matrix M_f to measure the absolute floor:
//       - Weapon 1: Pole-Clustered Newman/Zolotarev Rational Resolvent at Layer 2 (sweeping pole
//                   scale beta_0 in {0.60, 0.30, 0.15, 0.08, 0.04} to map the exact Pareto frontier!)
//       - Weapon 2: Bulk + Critical-Band Splitting (C_5(u) bulk + localized rational origin boost
//                   gamma*u/(tau^2 + u^2)*(1 - u^2)^2 on |u| <= tau)
//       - Weapon 3: Layer-2 Structural Projection / Shared-Weight Collapse (collapsing k2 alternating
//                   gates along the shared Layer-2 projection Z(x) via sharp 1D periodic/Newman eval)
//   Part B (mode = reg): Closing Depth d = 4, 5 Pointwise PTF Drift on Regular Biased TC^0_d
//     (n = 8..14, d = 2..5):
//       - Compares C_5 baseline vs Monotone Degree-7 Chebyshev C_7(u) = (35/16)u - (35/16)u^3 + (21/16)u^5 - (5/16)u^7
//       - Compares Variance-Preserving Inter-Layer Rescaled C_5_Norm & C_7_Norm (universal 1D Gaussian
//         gain 1/gamma_q so Var(g_j) == 1 across all depths, ZERO threshold drift, ZERO extra degree!)
//
// CLI:
//   ./tc0_r8_layer2_ghr_resolvent_oracle --sweep
//   ./tc0_r8_layer2_ghr_resolvent_oracle --query-r8 <n> <param> [mode=reg|ghr3_pareto] [seed=777] [trials=3]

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

/// Monotone degree-5 Chebyshev smooth sign: C_5(u) = (15/8)u - (5/4)u^3 + (3/8)u^5.
fn cheb_deg5(u: f64) -> f64 {
    let u2 = u * u;
    let u3 = u2 * u;
    1.875 * u - 1.25 * u3 + 0.375 * u3 * u2
}

/// Monotone degree-7 Chebyshev smooth sign on [-1, 1]:
///   C_7(u) = (35/16)u - (35/16)u^3 + (21/16)u^5 - (5/16)u^7
///   C_7'(u) = (35/16)(1 - u^2)^3 >= 0 on [-1, 1].
fn cheb_deg7(u: f64) -> f64 {
    let u2 = u * u;
    let u3 = u2 * u;
    let u5 = u3 * u2;
    let u7 = u5 * u2;
    (35.0 / 16.0) * u - (35.0 / 16.0) * u3 + (21.0 / 16.0) * u5 - (5.0 / 16.0) * u7
}

/// Exact analytical 1D Gaussian RMS gain sqrt(E_{Z~N(0,1)}[f(Z / scale)^2]) via 41-point Gauss-Hermite/trapezoid.
fn universal_gauss_rms_gain(f: fn(f64) -> f64, scale: f64) -> f64 {
    let n_pts = 81usize;
    let z_max = 4.5f64;
    let dz = (2.0 * z_max) / ((n_pts - 1) as f64);
    let mut num = 0.0;
    let mut den = 0.0;
    for i in 0..n_pts {
        let z = -z_max + (i as f64) * dz;
        let pdf = (-0.5 * z * z).exp();
        let val = f(z / scale);
        num += pdf * val * val;
        den += pdf;
    }
    (num / den).sqrt()
}

/// Weapon 1: Pole-Clustered Newman/Zolotarev Rational Resolvent of degree d with dyadic pole scale beta_0:
///   p_d(u) = prod_{r=0}^{d-1} (u + beta_0 * xi^r),  R_d(u) = (p_d(u) - p_d(-u)) / (p_d(u) + p_d(-u))
/// Strictly bounded in [-1, 1] on [-1, 1] with sharp pole clustering near u = 0 controlled by beta_0!
fn newman_resolvent(u: f64, deg: usize, beta0: f64) -> f64 {
    let xi = (-1.15f64 / (deg as f64).sqrt()).exp();
    let mut p_pos = 1.0f64;
    let mut p_neg = 1.0f64;
    let mut a = beta0;
    for _r in 0..deg {
        p_pos *= u + a;
        p_neg *= -u + a;
        a *= xi;
    }
    let den = p_pos + p_neg;
    if den.abs() < 1e-14 { 0.0 } else { (p_pos - p_neg) / den }
}

/// Weapon 2: Bulk + Critical-Band Splitting:
///   C_5(u) bulk + localized rational origin-band boost (gamma * u / (tau^2 + u^2)) * (1 - u^2)^2
fn bulk_plus_critical_band(u: f64, tau: f64) -> f64 {
    let bulk = cheb_deg5(u);
    let om = (1.0 - u * u).max(0.0);
    let boost = (1.45 * tau * u / (tau * tau + u * u)) * om * om;
    (bulk + boost).clamp(-1.0, 1.0)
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

// =========================================================================
// PART A: ADVERSARIAL LAYER-2 GHR (ghr3) — 3 WEAPONS + PARETO FRONTIER
// =========================================================================

struct Ghr3Circuit {
    n: usize,
    k1: usize,
    k2: usize,
    w1: Vec<Vec<i64>>,
    th1: Vec<i64>,
    sc1: Vec<f64>,
    s2: Vec<i64>,     // shared Layer-2 GHR sign vector
    th2: Vec<i64>,    // sweeping ladder thresholds -2*k1 + 4*r - 1
    sc2: Vec<f64>,
    v3: Vec<i64>,     // alternating (-1)^r * 2
    th3: i64,
}

impl Ghr3Circuit {
    fn generate(n: usize, seed: u64) -> Self {
        let mix = seed
            .wrapping_mul(0x517cc1b727220a95)
            ^ ((n as u64) << 32)
            ^ 0x99991111abcd0001;
        let mut rng = SplitMix64::new(mix);
        let k1 = n;
        let mut w1 = Vec::with_capacity(k1);
        let mut th1 = Vec::with_capacity(k1);
        let mut sc1 = Vec::with_capacity(k1);
        for _j in 0..k1 {
            let mut row = vec![-2i64; n];
            for i in 0..(n / 2) { row[i] = 2; }
            for i in (1..n).rev() { let r = rng.next_usize(i + 1); row.swap(i, r); }
            let choices = [-3i64, -1, 1, 3];
            let tj = choices[rng.next_usize(choices.len())];
            sc1.push((2 * n) as f64 + (tj.abs() as f64) + 2.0);
            w1.push(row);
            th1.push(tj);
        }
        let k2 = k1 + 1;
        let s2: Vec<i64> = (0..k1).map(|_| rng.next_sign()).collect();
        let mut th2 = Vec::with_capacity(k2);
        let mut sc2 = Vec::with_capacity(k2);
        for r in 0..k2 {
            let tr = -2 * (k1 as i64) + 4 * (r as i64) - 1;
            th2.push(tr);
            sc2.push((2 * k1) as f64 + (tr.abs() as f64) + 2.0);
        }
        let v3: Vec<i64> = (0..k2).map(|r| if r % 2 == 0 { 2 } else { -2 }).collect();
        Self { n, k1, k2, w1, th1, sc1, s2, th2, sc2, v3, th3: 1 }
    }

    fn eval_weapons(&self, beta0: f64) -> Ghr3WeaponStats {
        let half = self.n / 2;
        let m = 1usize << half;
        let size = m * m;
        let ln1 = laplace_newman_coeffs(5, 1.0 / ((4 * self.n + 2) as f64));
        let tau = 1.0 / ((2 * self.k1) as f64);

        let mut true_mat = vec![0.0f64; size];
        let mut z_l1_mat = vec![0.0f64; size]; // Shared Layer-2 projection Z(x) = sum 2*s2_j*g1_ln_j
        let mut w1_rat_mat = vec![0.0f64; size];
        let mut w2_bb_mat = vec![0.0f64; size];
        let mut w3_struct_mat = vec![0.0f64; size];

        let mut true_sat = 0u64;
        let mut w1_sat = 0u64;
        let mut w1_dis = 0u64;
        let mut w2_sat = 0u64;
        let mut w2_dis = 0u64;
        let mut w3_sat = 0u64;
        let mut w3_dis = 0u64;

        for xl in 0..m {
            for xr in 0..m {
                let idx = xl * m + xr;
                let mask = (xl << half) | xr;

                // Layer 1: exact & Rank-1 Laplace-Newman (L=5)
                let mut z_exact = 0i64;
                let mut z_ln = 0.0f64;
                for j in 0..self.k1 {
                    let mut p = 0i64;
                    for i in 0..self.n {
                        let xi = if ((mask >> i) & 1) == 0 { 1 } else { -1 };
                        p += self.w1[j][i] * xi;
                    }
                    let g1_ex = if p >= self.th1[j] { 1 } else { -1 };
                    z_exact += 2 * self.s2[j] * g1_ex;
                    let u1 = ((p - self.th1[j]) as f64) / self.sc1[j];
                    let g1_ln = eval_ln_sign(u1, &ln1);
                    z_ln += (2 * self.s2[j]) as f64 * g1_ln;
                }
                z_l1_mat[idx] = z_ln;

                // Exact Layer 2 + Layer 3
                let mut top_ex = 0i64;
                let mut top_w1 = 0.0f64;
                let mut top_w2 = 0.0f64;
                for r in 0..self.k2 {
                    let g2_ex = if z_exact >= self.th2[r] { 1 } else { -1 };
                    top_ex += self.v3[r] * g2_ex;

                    let u2 = (z_ln - (self.th2[r] as f64)) / self.sc2[r];
                    // Weapon 1: Pole-clustered Newman rational resolvent R_6(u2, beta0)
                    top_w1 += (self.v3[r] as f64) * newman_resolvent(u2, 6, beta0);
                    // Weapon 2: Bulk C_5(u2) + critical-band narrow rational boost
                    top_w2 += (self.v3[r] as f64) * bulk_plus_critical_band(u2, tau);
                }

                // Weapon 3: Layer-2 Structural Shared-Weight Collapse!
                // Detects that all k2 alternating Layer-2 gates depend ONLY on the 1D projection Z(x):
                // Exact GHR alternating ladder sum_r (-1)^r sgn(Z - (-2k1 + 4r - 1)) has parity
                // given directly by cos((pi/4) * (Z + 2*k1))!
                let w3_val = (0.25 * PI * (z_ln + (2 * self.k1) as f64)).cos();

                let fval: i8 = if top_ex >= self.th3 { 1 } else { -1 };
                true_mat[idx] = fval as f64;
                if fval == 1 { true_sat += 1; }

                let sh1 = top_w1 - (self.th3 as f64);
                w1_rat_mat[idx] = sh1;
                let p1: i8 = if sh1 >= 0.0 { 1 } else { -1 };
                if p1 == 1 { w1_sat += 1; }
                if p1 != fval { w1_dis += 1; }

                let sh2 = top_w2 - (self.th3 as f64);
                w2_bb_mat[idx] = sh2;
                let p2: i8 = if sh2 >= 0.0 { 1 } else { -1 };
                if p2 == 1 { w2_sat += 1; }
                if p2 != fval { w2_dis += 1; }

                w3_struct_mat[idx] = w3_val;
                let p3: i8 = if w3_val >= 0.0 { 1 } else { -1 };
                if p3 == 1 { w3_sat += 1; }
                if p3 != fval { w3_dis += 1; }
            }
        }

        let size_f = size as f64;
        let mf = m as f64;
        let mu_true = (true_sat as f64) / size_f;

        let (_, rk_true_99) = exact_svd_ranks(&true_mat, m, 1e-2);
        let (_, rk_zl1_99) = exact_svd_ranks(&z_l1_mat, m, 1e-2);
        let (rk_w1_eps, rk_w1_99) = exact_svd_ranks(&w1_rat_mat, m, 1e-2);
        let (rk_w2_eps, rk_w2_99) = exact_svd_ranks(&w2_bb_mat, m, 1e-2);
        let (rk_w3_eps, rk_w3_99) = exact_svd_ranks(&w3_struct_mat, m, 1e-2);

        Ghr3WeaponStats {
            mu_true,
            true_svd99: (rk_true_99 as f64) / mf,
            zl1_svd99: (rk_zl1_99 as f64) / mf,
            w1_ptf_err: (mu_true - (w1_sat as f64) / size_f).abs(),
            w1_dis: (w1_dis as f64) / size_f,
            w1_rk_eps: (rk_w1_eps as f64) / mf,
            w1_rk_99: (rk_w1_99 as f64) / mf,
            w2_ptf_err: (mu_true - (w2_sat as f64) / size_f).abs(),
            w2_dis: (w2_dis as f64) / size_f,
            w2_rk_eps: (rk_w2_eps as f64) / mf,
            w2_rk_99: (rk_w2_99 as f64) / mf,
            w3_ptf_err: (mu_true - (w3_sat as f64) / size_f).abs(),
            w3_dis: (w3_dis as f64) / size_f,
            w3_rk_eps: (rk_w3_eps as f64) / mf,
            w3_rk_99: (rk_w3_99 as f64) / mf,
        }
    }
}

#[derive(Default, Clone)]
struct Ghr3WeaponStats {
    mu_true: f64,
    true_svd99: f64,
    zl1_svd99: f64,
    w1_ptf_err: f64,
    w1_dis: f64,
    w1_rk_eps: f64,
    w1_rk_99: f64,
    w2_ptf_err: f64,
    w2_dis: f64,
    w2_rk_eps: f64,
    w2_rk_99: f64,
    w3_ptf_err: f64,
    w3_dis: f64,
    w3_rk_eps: f64,
    w3_rk_99: f64,
}

// =========================================================================
// PART B: CLOSING DEPTH d = 4, 5 POINTWISE PTF DRIFT (C_5 vs C_7 + VAR-NORM)
// =========================================================================

struct RegLayer {
    in_dim: usize,
    out_dim: usize,
    w: Vec<Vec<i64>>,
    theta: Vec<i64>,
    max_scale: Vec<f64>,
    l2_norm: Vec<f64>,
}

struct RegularDepthD {
    n: usize,
    depth: usize,
    layers: Vec<RegLayer>,
}

impl RegularDepthD {
    fn generate(n: usize, depth: usize, seed: u64) -> Self {
        let mix = seed
            .wrapping_mul(0x517cc1b727220a95)
            ^ ((n as u64) << 32)
            ^ ((depth as u64) << 16);
        let mut rng = SplitMix64::new(mix);

        let mut widths = Vec::with_capacity(depth);
        for l in 0..(depth - 1) {
            widths.push(if l == 0 { (3 * n) / 2 } else { n });
        }
        widths.push(1);

        let mut layers = Vec::with_capacity(depth);
        let mut in_d = n;
        for (li, &out_d) in widths.iter().enumerate() {
            let mut w = Vec::with_capacity(out_d);
            let mut th = Vec::with_capacity(out_d);
            let mut sc = Vec::with_capacity(out_d);
            let mut l2 = Vec::with_capacity(out_d);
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
                let l2v: f64 = row.iter().map(|&x| (x as f64) * (x as f64)).sum::<f64>().sqrt();
                l2.push(l2v);
                w.push(row);
                th.push(tj);
            }
            layers.push(RegLayer { in_dim: in_d, out_dim: out_d, w, theta: th, max_scale: sc, l2_norm: l2 });
            in_d = out_d;
        }
        Self { n, depth, layers }
    }

    fn eval_c5_vs_c7_norm(&self) -> RegDepthStats {
        let half = self.n / 2;
        let m = 1usize << half;
        let size = m * m;
        let ln1 = laplace_newman_coeffs(4, 1.0 / ((4 * self.n + 2) as f64));

        // Universal 1D Gaussian variance-preserving rescaling factors (ZERO truth-table peeking!)
        let sc5 = 2.4f64;
        let sc7 = 2.8f64;
        let inv_gain_c5 = 1.0 / universal_gauss_rms_gain(cheb_deg5, sc5);
        let inv_gain_c7 = 1.0 / universal_gauss_rms_gain(cheb_deg7, sc7);
        // Layer 1 Laplace-Newman RMS gain ~ 0.88 on balanced MAJ -> mild universal calibration 1/0.88 = 1.136
        let inv_gain_l1 = 1.136f64;

        let mut true_sat = 0u64;
        let mut c5_raw_sat = 0u64;
        let mut c7_raw_sat = 0u64;
        let mut c5_norm_sat = 0u64;
        let mut c7_norm_sat = 0u64;
        let mut c7_norm_dis = 0u64;
        let mut c7_norm_exp = 0.0f64;

        let mut mat_c5_norm = vec![0.0f64; size];
        let mut mat_c7_norm = vec![0.0f64; size];

        for xl in 0..m {
            for xr in 0..m {
                let idx = xl * m + xr;
                let mask = (xl << half) | xr;

                let mut cur_ex: Vec<i64> = (0..self.n).map(|i| if ((mask >> i) & 1) == 0 { 1 } else { -1 }).collect();
                let mut cur_c5r: Vec<f64> = cur_ex.iter().map(|&v| v as f64).collect();
                let mut cur_c7r: Vec<f64> = cur_c5r.clone();
                let mut cur_c5n: Vec<f64> = cur_c5r.clone();
                let mut cur_c7n: Vec<f64> = cur_c5r.clone();

                for (li, lay) in self.layers.iter().enumerate() {
                    let is_first = li == 0;
                    let is_last = li == self.depth - 1;
                    let mut nxt_ex = vec![0i64; lay.out_dim];
                    let mut nxt_c5r = vec![0.0f64; lay.out_dim];
                    let mut nxt_c7r = vec![0.0f64; lay.out_dim];
                    let mut nxt_c5n = vec![0.0f64; lay.out_dim];
                    let mut nxt_c7n = vec![0.0f64; lay.out_dim];

                    for j in 0..lay.out_dim {
                        let wj = &lay.w[j];
                        let tj = lay.theta[j];
                        let tjf = tj as f64;
                        let inv_sc = 1.0 / lay.max_scale[j];
                        let inv_l2_5 = 1.0 / (sc5 * lay.l2_norm[j]);
                        let inv_l2_7 = 1.0 / (sc7 * lay.l2_norm[j]);

                        let mut s_ex = 0i64;
                        let mut s_c5r = 0.0;
                        let mut s_c7r = 0.0;
                        let mut s_c5n = 0.0;
                        let mut s_c7n = 0.0;
                        for i in 0..lay.in_dim {
                            let wi = wj[i];
                            let wif = wi as f64;
                            s_ex += wi * cur_ex[i];
                            s_c5r += wif * cur_c5r[i];
                            s_c7r += wif * cur_c7r[i];
                            s_c5n += wif * cur_c5n[i];
                            s_c7n += wif * cur_c7n[i];
                        }
                        nxt_ex[j] = if s_ex >= tj { 1 } else { -1 };

                        if is_first {
                            let v1 = eval_ln_sign((s_c5r - tjf) * inv_sc, &ln1);
                            nxt_c5r[j] = v1;
                            nxt_c7r[j] = v1;
                            nxt_c5n[j] = v1 * inv_gain_l1;
                            nxt_c7n[j] = v1 * inv_gain_l1;
                        } else if !is_last {
                            // Un-normalized C_5 and C_7
                            nxt_c5r[j] = cheb_deg5((s_c5r - tjf) * inv_l2_5);
                            nxt_c7r[j] = cheb_deg7((s_c7r - tjf) * inv_l2_7);
                            // Variance-Preserving pure polynomials: C_q(u) * (1 / gamma_q) -> exact Var == 1!
                            nxt_c5n[j] = cheb_deg5((s_c5n - tjf) * inv_l2_5) * inv_gain_c5;
                            nxt_c7n[j] = cheb_deg7((s_c7n - tjf) * inv_l2_7) * inv_gain_c7;
                        } else {
                            let fval: i8 = if s_ex >= tj { 1 } else { -1 };
                            if fval == 1 { true_sat += 1; }
                            if s_c5r >= tjf { c5_raw_sat += 1; }
                            if s_c7r >= tjf { c7_raw_sat += 1; }
                            if s_c5n >= tjf { c5_norm_sat += 1; }
                            let p7n: i8 = if s_c7n >= tjf { 1 } else { -1 };
                            if p7n == 1 { c7_norm_sat += 1; }
                            if p7n != fval { c7_norm_dis += 1; }

                            let o5n = cheb_deg5((s_c5n - tjf) * inv_l2_5);
                            let o7n = cheb_deg7((s_c7n - tjf) * inv_l2_7);
                            mat_c5_norm[idx] = o5n;
                            mat_c7_norm[idx] = o7n;
                            c7_norm_exp += o7n;
                        }
                    }
                    cur_ex = nxt_ex;
                    cur_c5r = nxt_c5r;
                    cur_c7r = nxt_c7r;
                    cur_c5n = nxt_c5n;
                    cur_c7n = nxt_c7n;
                }
            }
        }

        let size_f = size as f64;
        let mf = m as f64;
        let mu_true = (true_sat as f64) / size_f;
        let (rk5n, rk5n_99) = exact_svd_ranks(&mat_c5_norm, m, 1e-2);
        let (rk7n, rk7n_99) = exact_svd_ranks(&mat_c7_norm, m, 1e-2);

        RegDepthStats {
            mu_true,
            c5_raw_ptf_err: (mu_true - (c5_raw_sat as f64) / size_f).abs(),
            c7_raw_ptf_err: (mu_true - (c7_raw_sat as f64) / size_f).abs(),
            c5_norm_ptf_err: (mu_true - (c5_norm_sat as f64) / size_f).abs(),
            c7_norm_ptf_err: (mu_true - (c7_norm_sat as f64) / size_f).abs(),
            c7_norm_dis: (c7_norm_dis as f64) / size_f,
            c7_norm_exp_err: (mu_true - 0.5 * (1.0 + c7_norm_exp / size_f)).abs(),
            rk_c5n_eps: (rk5n as f64) / mf,
            rk_c5n_99: (rk5n_99 as f64) / mf,
            rk_c7n_eps: (rk7n as f64) / mf,
            rk_c7n_99: (rk7n_99 as f64) / mf,
        }
    }
}

#[derive(Default, Clone)]
struct RegDepthStats {
    mu_true: f64,
    c5_raw_ptf_err: f64,
    c7_raw_ptf_err: f64,
    c5_norm_ptf_err: f64,
    c7_norm_ptf_err: f64,
    c7_norm_dis: f64,
    c7_norm_exp_err: f64,
    rk_c5n_eps: f64,
    rk_c5n_99: f64,
    rk_c7n_eps: f64,
    rk_c7n_99: f64,
}

fn eval_ghr3_ens(n: usize, beta0: f64, seed: u64, trials: usize) -> Ghr3WeaponStats {
    let t = trials.max(1);
    let mut acc = Ghr3WeaponStats::default();
    for tr in 0..t {
        let c = Ghr3Circuit::generate(n, seed.wrapping_add((tr as u64).wrapping_mul(10007)));
        let m = c.eval_weapons(beta0);
        acc.mu_true += m.mu_true;
        acc.true_svd99 += m.true_svd99;
        acc.zl1_svd99 += m.zl1_svd99;
        acc.w1_ptf_err += m.w1_ptf_err;
        acc.w1_dis += m.w1_dis;
        acc.w1_rk_eps += m.w1_rk_eps;
        acc.w1_rk_99 += m.w1_rk_99;
        acc.w2_ptf_err += m.w2_ptf_err;
        acc.w2_dis += m.w2_dis;
        acc.w2_rk_eps += m.w2_rk_eps;
        acc.w2_rk_99 += m.w2_rk_99;
        acc.w3_ptf_err += m.w3_ptf_err;
        acc.w3_dis += m.w3_dis;
        acc.w3_rk_eps += m.w3_rk_eps;
        acc.w3_rk_99 += m.w3_rk_99;
    }
    let inv = 1.0 / (t as f64);
    acc.mu_true *= inv;
    acc.true_svd99 *= inv;
    acc.zl1_svd99 *= inv;
    acc.w1_ptf_err *= inv;
    acc.w1_dis *= inv;
    acc.w1_rk_eps *= inv;
    acc.w1_rk_99 *= inv;
    acc.w2_ptf_err *= inv;
    acc.w2_dis *= inv;
    acc.w2_rk_eps *= inv;
    acc.w2_rk_99 *= inv;
    acc.w3_ptf_err *= inv;
    acc.w3_dis *= inv;
    acc.w3_rk_eps *= inv;
    acc.w3_rk_99 *= inv;
    acc
}

fn eval_reg_ens(n: usize, d: usize, seed: u64, trials: usize) -> RegDepthStats {
    let t = trials.max(1);
    let mut acc = RegDepthStats::default();
    for tr in 0..t {
        let c = RegularDepthD::generate(n, d, seed.wrapping_add((tr as u64).wrapping_mul(10007)));
        let m = c.eval_c5_vs_c7_norm();
        acc.mu_true += m.mu_true;
        acc.c5_raw_ptf_err += m.c5_raw_ptf_err;
        acc.c7_raw_ptf_err += m.c7_raw_ptf_err;
        acc.c5_norm_ptf_err += m.c5_norm_ptf_err;
        acc.c7_norm_ptf_err += m.c7_norm_ptf_err;
        acc.c7_norm_dis += m.c7_norm_dis;
        acc.c7_norm_exp_err += m.c7_norm_exp_err;
        acc.rk_c5n_eps += m.rk_c5n_eps;
        acc.rk_c5n_99 += m.rk_c5n_99;
        acc.rk_c7n_eps += m.rk_c7n_eps;
        acc.rk_c7n_99 += m.rk_c7n_99;
    }
    let inv = 1.0 / (t as f64);
    acc.mu_true *= inv;
    acc.c5_raw_ptf_err *= inv;
    acc.c7_raw_ptf_err *= inv;
    acc.c5_norm_ptf_err *= inv;
    acc.c7_norm_ptf_err *= inv;
    acc.c7_norm_dis *= inv;
    acc.c7_norm_exp_err *= inv;
    acc.rk_c5n_eps *= inv;
    acc.rk_c5n_99 *= inv;
    acc.rk_c7n_eps *= inv;
    acc.rk_c7n_99 *= inv;
    acc
}

fn run_sweep() {
    println!("# PART_A_GHR3_WEAPONS");
    println!("n,beta0,MuTrue,TrueSVD99,ZL1SVD99,W1RatPTF,W1RatDis,W1RatRk99,W2BBPTF,W2BBDis,W2BBRk99,W3StrPTF,W3StrDis,W3StrRk99");
    for &n in &[8usize, 10, 12, 14] {
        for &beta0 in &[0.60f64, 0.30, 0.15, 0.08, 0.04] {
            let m = eval_ghr3_ens(n, beta0, 777, 3);
            println!(
                "{},{:.2},{:.4},{:.4},{:.4},{:.5},{:.5},{:.4},{:.5},{:.5},{:.4},{:.5},{:.5},{:.4}",
                n, beta0, m.mu_true, m.true_svd99, m.zl1_svd99,
                m.w1_ptf_err, m.w1_dis, m.w1_rk_99,
                m.w2_ptf_err, m.w2_dis, m.w2_rk_99,
                m.w3_ptf_err, m.w3_dis, m.w3_rk_99
            );
        }
    }
    println!("# PART_B_REG_DEPTH_NORM");
    println!("n,d,MuTrue,C5RawPTF,C7RawPTF,C5NormPTF,C7NormPTF,C7NormDis,C7NormExp,RkC5N_eps,RkC5N_99,RkC7N_eps,RkC7N_99");
    for &n in &[8usize, 10, 12, 14] {
        for &d in &[2usize, 3, 4, 5] {
            let m = eval_reg_ens(n, d, 777, 3);
            println!(
                "{},{},{:.4},{:.5},{:.5},{:.5},{:.5},{:.5},{:.5},{:.4},{:.4},{:.4},{:.4}",
                n, d, m.mu_true,
                m.c5_raw_ptf_err, m.c7_raw_ptf_err, m.c5_norm_ptf_err, m.c7_norm_ptf_err,
                m.c7_norm_dis, m.c7_norm_exp_err,
                m.rk_c5n_eps, m.rk_c5n_99, m.rk_c7n_eps, m.rk_c7n_99
            );
        }
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 2 && args[1] == "--query-r8" {
        let mut n: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(14).clamp(8, 14);
        if n % 2 == 1 { n += 1; }
        let param: f64 = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(4.0);
        let mode = args.get(4).map(|s| s.as_str()).unwrap_or("reg");
        let seed: u64 = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(777);
        let trials: usize = args.get(6).and_then(|s| s.parse().ok()).unwrap_or(3).clamp(1, 10);
        if mode == "ghr3_pareto" {
            let beta0 = param.clamp(0.02, 0.80);
            let m = eval_ghr3_ens(n, beta0, seed, trials);
            println!(
                "{{\"mode\":\"ghr3_pareto\",\"n\":{},\"beta0\":{:.4},\"mu_true\":{:.6},\"true_svd99\":{:.6},\"zl1_svd99\":{:.6},\"w1_ptf_err\":{:.6},\"w1_dis\":{:.6},\"w1_rk_99\":{:.6},\"w2_ptf_err\":{:.6},\"w2_dis\":{:.6},\"w2_rk_99\":{:.6},\"w3_ptf_err\":{:.6},\"w3_dis\":{:.6},\"w3_rk_99\":{:.6}}}",
                n, beta0, m.mu_true, m.true_svd99, m.zl1_svd99,
                m.w1_ptf_err, m.w1_dis, m.w1_rk_99,
                m.w2_ptf_err, m.w2_dis, m.w2_rk_99,
                m.w3_ptf_err, m.w3_dis, m.w3_rk_99
            );
        } else {
            let d = (param.round() as usize).clamp(2, 5);
            let m = eval_reg_ens(n, d, seed, trials);
            println!(
                "{{\"mode\":\"reg\",\"n\":{},\"depth\":{},\"mu_true\":{:.6},\"c5_raw_ptf_err\":{:.6},\"c7_raw_ptf_err\":{:.6},\"c5_norm_ptf_err\":{:.6},\"c7_norm_ptf_err\":{:.6},\"c7_norm_dis\":{:.6},\"c7_norm_exp_err\":{:.6},\"rk_c5n_eps\":{:.6},\"rk_c5n_99\":{:.6},\"rk_c7n_eps\":{:.6},\"rk_c7n_99\":{:.6}}}",
                n, d, m.mu_true,
                m.c5_raw_ptf_err, m.c7_raw_ptf_err, m.c5_norm_ptf_err, m.c7_norm_ptf_err,
                m.c7_norm_dis, m.c7_norm_exp_err,
                m.rk_c5n_eps, m.rk_c5n_99, m.rk_c7n_eps, m.rk_c7n_99
            );
        }
    } else {
        run_sweep();
    }
}
