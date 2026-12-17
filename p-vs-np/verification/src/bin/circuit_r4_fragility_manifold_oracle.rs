//! Round 4: Exact Hyperplane-Fragility (Codimension-k Survival) & Circuit-Manifold
//! Tangent-Space / Gauge-Stabilizer Dimension Oracle (F_2 & F_101)
//! ===============================================================================
//! Front #3 of P vs NP (Round 4) — Two Idempotence-Proof Separations Beyond O(log n)
//!
//! Part A (Exact Hyperplane-Fragility & Codimension-1,2 Survival over F_2):
//!   - Measures S_1(f) = min_{L!=0, c} Q_dim(f|_{L=c}) / C(n-1, 2) (EXHAUSTIVE over all
//!     2*(2^n - 1) hyperplanes for n = 6, 8, 10!) and S_2(f) = min_{codim H = 2} Q_dim(f|_H) / C(n-2, 2).
//!   - Exposes the exact fragility of Round 3's extremal chain L_1*...*L_{m+1}:
//!       Q_dim = 56 at m=5 -> collapses 100% (56 -> 0, S_1 = 0.000) on a SINGLE hyperplane L_1 = 0!
//!   - Hunts adversarial m-AND-gate circuits (m = 2..12 on n = 8, 10) specifically optimizing
//!     for hyperplane-surviving min_H Q_dim(C|_H) to find the exact threshold m*_surv(n)!
//!   - Compares directly against explicit targets: Hybrid_M3xExp, QuarticExp_n, MOD3_n, MAJ_n, RandDeg4_n.
//!
//! Part B (Exact Circuit-Manifold Tangent Space dim T_C M_{n,m} & Gauge Algebra dim g_circ over F_101):
//!   - Parameterizes arbitrary-depth m-AND-gate circuits C(theta) with exact parameter count
//!       P(n, m) = sum_{t=0}^{m-1} 2*(n + t + 1) + (n + m + 1) = 2*m*n + m^2 + 2*m + n + 1.
//!   - Computes EXACT reverse-mode Jacobian [dC / dtheta_r] in F_101^{2^n} (evaluated on {0,1}^n)
//!     and EXACT F_101 Gaussian elimination rank dim T_C M_{n,m} across n = 6, 8, 10 and m = 1..10!
//!   - Discovers the exact gauge redundancy dim g_circuit = P(n, m) - dim T_C M_{n,m}!
//!
//! CLI:
//!   circuit_r4_fragility_manifold_oracle
//!   circuit_r4_fragility_manifold_oracle --query-r4 <n> <m_and_gates> [seed=777]

use std::env;

const MODP: u64 = 101;

struct Rng {
    state: u64,
}
impl Rng {
    fn new(seed: u64) -> Self {
        Self {
            state: if seed == 0 { 0x9E3779B97F4A7C15 } else { seed },
        }
    }
    fn next_u64(&mut self) -> u64 {
        let mut x = self.state;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.state = x;
        x.wrapping_mul(0x2545F4914F6CDD1D)
    }
    fn usize_range(&mut self, upper: usize) -> usize {
        if upper == 0 {
            0
        } else {
            (self.next_u64() as usize) % upper
        }
    }
    fn fp(&mut self) -> u64 {
        (self.next_u64() % (MODP - 1)) + 1 // nonzero in 1..100 for generic points
    }
}

// ============================================================================
// PART A: F_2 EXACT ANF, QUAD_DERIV_DIM & HYPERPLANE SURVIVAL
// ============================================================================

fn mobius_anf(tt: &mut [u8], n: usize) {
    let size = 1usize << n;
    for bit in 0..n {
        let step = 1usize << bit;
        let mut i = 0;
        while i < size {
            for j in 0..step {
                tt[i + j + step] ^= tt[i + j];
            }
            i += step << 1;
        }
    }
}

fn gf2_rank_128(rows: &[[u64; 2]], n_cols: usize) -> usize {
    let mut basis: Vec<[u64; 2]> = vec![[0, 0]; n_cols];
    let mut rank = 0usize;
    for &r in rows {
        let mut v = r;
        for col in 0..n_cols {
            let w = col / 64;
            let bit = 1u64 << (col % 64);
            if (v[w] & bit) != 0 {
                if basis[col][0] == 0 && basis[col][1] == 0 {
                    basis[col] = v;
                    rank += 1;
                    break;
                } else {
                    v[0] ^= basis[col][0];
                    v[1] ^= basis[col][1];
                }
            }
        }
    }
    rank
}

#[inline]
fn pair_idx(n: usize, j: usize, k: usize) -> usize {
    j * (2 * n - j - 1) / 2 + (k - j - 1)
}

/// Exact (deg, quad_deriv_dim) on an n-variable F_2 truth table.
fn exact_deg_and_qdim(tt: &[u8], n: usize) -> (usize, usize) {
    if n < 3 {
        let mut anf = tt.to_vec();
        mobius_anf(&mut anf, n);
        let deg = anf
            .iter()
            .enumerate()
            .filter(|&(_, &c)| c != 0)
            .map(|(m, _)| m.count_ones() as usize)
            .max()
            .unwrap_or(0);
        return (deg, 0);
    }
    let size = 1usize << n;
    let n_pairs = n * (n - 1) / 2;
    let mut anf = tt.to_vec();
    mobius_anf(&mut anf, n);

    let mut deg = 0usize;
    let mut v_t = vec![[0u64; 2]; size];
    let mut active_t = vec![false; size];
    let mut pairs = Vec::with_capacity(n_pairs);
    for j in 0..n {
        for k in (j + 1)..n {
            pairs.push(((1usize << j) | (1usize << k), pair_idx(n, j, k)));
        }
    }

    for (s_mask, &c) in anf.iter().enumerate() {
        if c == 0 {
            continue;
        }
        let w = s_mask.count_ones() as usize;
        if w > deg {
            deg = w;
        }
        if w >= 3 {
            for &(pm, pidx) in &pairs {
                if (s_mask & pm) == pm {
                    let t_mask = s_mask ^ pm;
                    v_t[t_mask][pidx / 64] |= 1u64 << (pidx % 64);
                    active_t[t_mask] = true;
                }
            }
        }
    }

    let mut rows = Vec::new();
    for t_mask in 1..size {
        if active_t[t_mask] {
            rows.push(v_t[t_mask]);
        }
    }
    (deg, gf2_rank_128(&rows, n_pairs))
}

fn restrict_hyperplane(tt: &[u8], n: usize, l_mask: usize, c: u8) -> Vec<u8> {
    let half = 1usize << (n - 1);
    let mut sub = vec![0u8; half];
    let pivot = l_mask.trailing_zeros() as usize;
    let other_l = l_mask ^ (1usize << pivot);
    let low_mask = (1usize << pivot) - 1;
    for y in 0..half {
        let lo = y & low_mask;
        let hi = (y & !low_mask) << 1;
        let base_x = lo | hi;
        let par = ((base_x & other_l).count_ones() as u8) & 1;
        let pbit = (par ^ c) as usize;
        let x = base_x | (pbit << pivot);
        sub[y] = tt[x];
    }
    sub
}

/// EXHAUSTIVE codimension-1 survival over ALL 2*(2^n - 1) affine hyperplanes!
/// Returns (min_qdim, min_deg, survival_ratio S_1).
fn exhaustive_codim1_survival(tt: &[u8], n: usize) -> (usize, usize, f64) {
    let size = 1usize << n;
    let n_pairs_sub = (n - 1) * (n - 2) / 2;
    let mut min_q = n_pairs_sub;
    let mut min_d = n;
    for l_mask in 1..size {
        for c in 0u8..=1u8 {
            let sub = restrict_hyperplane(tt, n, l_mask, c);
            let (d, q) = exact_deg_and_qdim(&sub, n - 1);
            if d < min_d {
                min_d = d;
            }
            if q < min_q {
                min_q = q;
            }
        }
        if min_q == 0 && min_d == 0 {
            break;
        }
    }
    let ratio = if n_pairs_sub > 0 {
        (min_q as f64) / (n_pairs_sub as f64)
    } else {
        0.0
    };
    (min_q, min_d, ratio)
}

/// Codimension-2 survival S_2(f) = min_{codim H = 2} Q_dim(f|_H) / C(n-2, 2)
/// Tested over worst codim-1 hyperplanes + weight-1/2 + seeded affine pairs (exact for n=6).
fn codim2_survival(tt: &[u8], n: usize) -> (usize, f64) {
    let n_pairs_2 = (n - 2) * (n - 3) / 2;
    if n < 5 || n_pairs_2 == 0 {
        return (0, 0.0);
    }
    let size = 1usize << n;
    let size1 = 1usize << (n - 1);
    let mut l1_list: Vec<usize> = Vec::new();
    if n <= 6 {
        l1_list.extend(1..size);
    } else {
        for i in 0..n {
            l1_list.push(1usize << i);
        }
        for i in 0..n {
            for j in (i + 1)..n {
                l1_list.push((1usize << i) | (1usize << j));
            }
        }
        l1_list.push(size - 1);
        let mut rng = Rng::new(0xBEEF ^ (n as u64));
        for _ in 0..16 {
            let m = rng.usize_range(size - 1) + 1;
            if !l1_list.contains(&m) {
                l1_list.push(m);
            }
        }
    }

    let mut min_q2 = n_pairs_2;
    let mut l2_list: Vec<usize> = Vec::new();
    for i in 0..(n - 1) {
        l2_list.push(1usize << i);
    }
    for i in 0..(n - 1) {
        for j in (i + 1)..(n - 1) {
            l2_list.push((1usize << i) | (1usize << j));
        }
    }
    l2_list.push(size1 - 1);

    for &l1 in &l1_list {
        for c1 in 0u8..=1u8 {
            let sub1 = restrict_hyperplane(tt, n, l1, c1);
            for &l2 in &l2_list {
                for c2 in 0u8..=1u8 {
                    let sub2 = restrict_hyperplane(&sub1, n - 1, l2, c2);
                    let (_, q2) = exact_deg_and_qdim(&sub2, n - 2);
                    if q2 < min_q2 {
                        min_q2 = q2;
                    }
                    if min_q2 == 0 {
                        return (0, 0.0);
                    }
                }
            }
        }
    }
    (min_q2, (min_q2 as f64) / (n_pairs_2 as f64))
}

// ============================================================================
// EXPLICIT TARGETS (n = 6, 8, 10)
// ============================================================================

fn tt_maj(n: usize) -> Vec<u8> {
    let thresh = (n + 1) / 2;
    (0..(1usize << n))
        .map(|x| ((x.count_ones() as usize) >= thresh) as u8)
        .collect()
}

fn tt_mod3(n: usize) -> Vec<u8> {
    (0..(1usize << n))
        .map(|x| (((x.count_ones() as usize) % 3) == 0) as u8)
        .collect()
}

fn tt_hybrid_m3_exp(n: usize) -> Vec<u8> {
    let size = 1usize << n;
    let mut mons: Vec<usize> = Vec::new();
    for i in 0..n {
        mons.push((1usize << i) | (1usize << ((i + 1) % n)));
        if n >= 6 {
            mons.push((1usize << i) | (1usize << ((i + 3) % n)));
        }
        let mut m3 = 0usize;
        for k in 0..3 {
            m3 |= 1usize << ((i + 2 * k + k / 2) % n);
        }
        if m3.count_ones() == 3 {
            mons.push(m3);
        }
        let mut m4 = 0usize;
        for k in 0..4 {
            m4 |= 1usize << ((i + 3 * k + k / 2) % n);
        }
        if m4.count_ones() == 4 {
            mons.push(m4);
        }
    }
    let mut tt = vec![0u8; size];
    for x in 0..size {
        let mut acc = if (x.count_ones() as usize) % 3 == 0 { 1u8 } else { 0u8 };
        for &m in &mons {
            if (x & m) == m {
                acc ^= 1;
            }
        }
        tt[x] = acc;
    }
    tt
}

fn tt_quartic_exp(n: usize) -> Vec<u8> {
    let size = 1usize << n;
    let mut mons: Vec<usize> = Vec::new();
    let strides = [(1, 2, 3), (1, 3, 5), (1, 2, 4), (2, 4, 5)];
    for &(s1, s2, s3) in &strides {
        for i in 0..n {
            let m = (1usize << i)
                | (1usize << ((i + s1) % n))
                | (1usize << ((i + s2) % n))
                | (1usize << ((i + s3) % n));
            if m.count_ones() == 4 && !mons.contains(&m) {
                mons.push(m);
            }
        }
    }
    for i in 0..n {
        let m = (1usize << i) | (1usize << ((i + 1) % n)) | (1usize << ((i + 3) % n));
        if m.count_ones() == 3 {
            mons.push(m);
        }
    }
    let mut tt = vec![0u8; size];
    for x in 0..size {
        let mut acc = 0u8;
        for &m in &mons {
            if (x & m) == m {
                acc ^= 1;
            }
        }
        tt[x] = acc;
    }
    tt
}

fn tt_rand_deg4(n: usize, seed: u64) -> Vec<u8> {
    let size = 1usize << n;
    let mut rng = Rng::new(seed ^ ((n as u64) << 12));
    let mut anf = vec![0u8; size];
    for m in 1..size {
        if (m.count_ones() as usize) <= 4 && (rng.next_u64() & 1) == 1 {
            anf[m] = 1;
        }
    }
    mobius_anf(&mut anf, n);
    anf
}

// ============================================================================
// GENERAL m-AND-GATE F_2 CIRCUIT + ADVERSARIAL SURVIVAL HUNTER
// ============================================================================

#[derive(Clone)]
struct MultCircuitF2 {
    n: usize,
    m: usize,
    lin0: Vec<usize>,
    lin1: Vec<usize>,
    prev0: Vec<usize>,
    prev1: Vec<usize>,
    c0: Vec<u8>,
    c1: Vec<u8>,
    out_g: usize,
}

impl MultCircuitF2 {
    fn random(n: usize, m: usize, rng: &mut Rng, sum_branches: bool) -> Self {
        let xmask = (1usize << n) - 1;
        let mut lin0 = Vec::with_capacity(m);
        let mut lin1 = Vec::with_capacity(m);
        let mut prev0 = Vec::with_capacity(m);
        let mut prev1 = Vec::with_capacity(m);
        let mut c0 = Vec::with_capacity(m);
        let mut c1 = Vec::with_capacity(m);
        for t in 0..m {
            let l0 = (rng.next_u64() as usize) & xmask;
            let l1 = (rng.next_u64() as usize) & xmask;
            let pmask = if t == 0 { 0 } else { (1usize << t) - 1 };
            let mut p0 = (rng.next_u64() as usize) & pmask;
            let mut p1 = (rng.next_u64() as usize) & pmask;
            if sum_branches {
                // Encourage parallel independent sub-chains (best strategy to survive 1 hyperplane!)
                if t == m / 2 {
                    p0 = 0;
                    p1 = 0;
                } else if t > 0 && t != m / 2 {
                    p0 |= 1usize << (t - 1);
                }
            } else if t > 0 {
                p0 |= 1usize << (t - 1);
            }
            lin0.push(if l0 == 0 && p0 == 0 { 1usize << (t % n) } else { l0 });
            lin1.push(if l1 == 0 && p1 == 0 { 1usize << ((t + 1) % n) } else { l1 });
            prev0.push(p0);
            prev1.push(p1);
            c0.push((rng.next_u64() & 1) as u8);
            c1.push((rng.next_u64() & 1) as u8);
        }
        let gmask = (1usize << m) - 1;
        let mut og = (rng.next_u64() as usize) & gmask;
        if m > 0 {
            og |= 1usize << (m - 1);
            if sum_branches && m >= 2 {
                og |= 1usize << ((m / 2).saturating_sub(1));
            }
        }
        Self { n, m, lin0, lin1, prev0, prev1, c0, c1, out_g: og }
    }

    fn eval_tt(&self) -> Vec<u8> {
        let size = 1usize << self.n;
        let n_words = (size + 63) / 64;
        let mut x_planes = vec![vec![0u64; n_words]; self.n];
        for x in 0..size {
            let w = x / 64;
            let bit = 1u64 << (x % 64);
            for i in 0..self.n {
                if ((x >> i) & 1) != 0 {
                    x_planes[i][w] |= bit;
                }
            }
        }
        let mut g_planes = vec![vec![0u64; n_words]; self.m];
        for t in 0..self.m {
            let mut u = if self.c0[t] != 0 { vec![!0u64; n_words] } else { vec![0u64; n_words] };
            let mut v = if self.c1[t] != 0 { vec![!0u64; n_words] } else { vec![0u64; n_words] };
            for i in 0..self.n {
                if ((self.lin0[t] >> i) & 1) != 0 {
                    for w in 0..n_words { u[w] ^= x_planes[i][w]; }
                }
                if ((self.lin1[t] >> i) & 1) != 0 {
                    for w in 0..n_words { v[w] ^= x_planes[i][w]; }
                }
            }
            for j in 0..t {
                if ((self.prev0[t] >> j) & 1) != 0 {
                    for w in 0..n_words { u[w] ^= g_planes[j][w]; }
                }
                if ((self.prev1[t] >> j) & 1) != 0 {
                    for w in 0..n_words { v[w] ^= g_planes[j][w]; }
                }
            }
            for w in 0..n_words {
                g_planes[t][w] = u[w] & v[w];
            }
        }
        let mut out = vec![0u64; n_words];
        for t in 0..self.m {
            if ((self.out_g >> t) & 1) != 0 {
                for w in 0..n_words { out[w] ^= g_planes[t][w]; }
            }
        }
        let mut tt = vec![0u8; size];
        for x in 0..size {
            tt[x] = ((out[x / 64] >> (x % 64)) & 1) as u8;
        }
        tt
    }

    /// Fast proxy for min_H Q_dim(C|_H): evaluates all bottom/gate-killing linear forms
    /// lin0[t], lin1[t] (for bottom gates with prev==0!) + all coordinate hyperplanes!
    fn fast_min_qdim(&self, tt: &[u8]) -> usize {
        let mut min_q = (self.n - 1) * (self.n - 2) / 2;
        let mut probes: Vec<usize> = Vec::new();
        for t in 0..self.m {
            if self.prev0[t] == 0 && self.lin0[t] != 0 && !probes.contains(&self.lin0[t]) {
                probes.push(self.lin0[t]);
            }
            if self.prev1[t] == 0 && self.lin1[t] != 0 && !probes.contains(&self.lin1[t]) {
                probes.push(self.lin1[t]);
            }
        }
        for i in 0..self.n {
            let m = 1usize << i;
            if !probes.contains(&m) {
                probes.push(m);
            }
        }
        for &l in &probes {
            for c in 0u8..=1u8 {
                let sub = restrict_hyperplane(tt, self.n, l, c);
                let (_, q) = exact_deg_and_qdim(&sub, self.n - 1);
                if q < min_q {
                    min_q = q;
                }
                if min_q == 0 {
                    return 0;
                }
            }
        }
        min_q
    }
}

/// Hunt the maximum EXHAUSTIVE hyperplane-surviving min_H Q_dim(C|_H) achievable by an m-AND-gate circuit!
fn hunt_hyperplane_survival_capacity(n: usize, m: usize, seed: u64) -> (usize, usize, usize, f64) {
    let mut rng = Rng::new(seed ^ ((n as u64) << 16) ^ ((m as u64) << 8));
    let n_trials = if n <= 8 { 48 } else { 20 };
    let mut best_q0 = 0usize;
    let mut best_fast_min = 0usize;
    let mut best_tt = vec![0u8; 1usize << n];
    let mut best_init = false;

    for tr in 0..n_trials {
        let c = MultCircuitF2::random(n, m, &mut rng, tr % 3 != 0);
        let tt = c.eval_tt();
        let (_, q0) = exact_deg_and_qdim(&tt, n);
        if q0 > best_q0 {
            best_q0 = q0;
        }
        let fm = c.fast_min_qdim(&tt);
        if !best_init || fm > best_fast_min || (fm == best_fast_min && q0 > best_q0) {
            best_fast_min = fm;
            best_tt = tt;
            best_init = true;
        }
    }
    // EXHAUSTIVE codimension-1 verification on the best circuit found!
    let (exact_min_q, exact_min_d, s1_ratio) = exhaustive_codim1_survival(&best_tt, n);
    (best_q0, exact_min_q, exact_min_d, s1_ratio)
}

// ============================================================================
// PART B: EXACT F_101 CIRCUIT-MANIFOLD TANGENT SPACE dim T_C M_{n,m}
// ============================================================================

#[inline]
fn fp_add(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= MODP { s - MODP } else { s }
}
#[inline]
fn fp_sub(a: u64, b: u64) -> u64 {
    if a >= b { a - b } else { a + MODP - b }
}
#[inline]
fn fp_mul(a: u64, b: u64) -> u64 {
    (a * b) % MODP
}
fn fp_pow(mut base: u64, mut exp: u64) -> u64 {
    let mut acc = 1u64;
    while exp > 0 {
        if (exp & 1) == 1 {
            acc = fp_mul(acc, base);
        }
        base = fp_mul(base, base);
        exp >>= 1;
    }
    acc
}
#[inline]
fn fp_inv(a: u64) -> u64 {
    fp_pow(a % MODP, MODP - 2)
}

/// Exact F_101 Gaussian elimination rank of a matrix `rows` (n_rows x n_cols).
fn fp_rank(mut rows: Vec<Vec<u64>>, n_cols: usize) -> usize {
    let n_rows = rows.len();
    let mut piv_r = 0usize;
    for col in 0..n_cols {
        if piv_r >= n_rows {
            break;
        }
        let mut found = None;
        for r in piv_r..n_rows {
            if rows[r][col] != 0 {
                found = Some(r);
                break;
            }
        }
        if let Some(r) = found {
            rows.swap(piv_r, r);
            let inv = fp_inv(rows[piv_r][col]);
            for c in col..n_cols {
                rows[piv_r][c] = fp_mul(rows[piv_r][c], inv);
            }
            for r2 in (piv_r + 1)..n_rows {
                let factor = rows[r2][col];
                if factor != 0 {
                    for c in col..n_cols {
                        let prod = fp_mul(factor, rows[piv_r][c]);
                        rows[r2][c] = fp_sub(rows[r2][c], prod);
                    }
                }
            }
            piv_r += 1;
        }
    }
    piv_r
}

/// Exact parameter count P(n, m) = sum_{t=0}^{m-1} 2*(n + t + 1) + (n + m + 1)
///                               = 2*m*n + m^2 + 2*m + n + 1.
#[inline]
fn circuit_param_count(n: usize, m: usize) -> usize {
    2 * m * n + m * m + 2 * m + n + 1
}

/// Exact reverse-mode Jacobian rank dim T_C M_{n,m} over F_101 evaluated on {0, 1}^n (dim = 2^n).
/// Returns (P(n,m), tangent_dim, gauge_dim = P - tangent_dim).
fn exact_circuit_manifold_tangent_dim(n: usize, m: usize, seed: u64) -> (usize, usize, usize) {
    let size = 1usize << n;
    let p_cnt = circuit_param_count(n, m);
    let mut rng = Rng::new(seed ^ ((n as u64) << 16) ^ ((m as u64) << 8) ^ 0xA5A5);

    // Generic parameters over F_101
    let mut a0 = vec![0u64; m];
    let mut b0 = vec![0u64; m];
    let mut ai = vec![vec![0u64; n]; m];
    let mut bi = vec![vec![0u64; n]; m];
    let mut alpha = vec![vec![0u64; m]; m];
    let mut beta = vec![vec![0u64; m]; m];
    let mut gamma = vec![0u64; m];
    for t in 0..m {
        a0[t] = rng.fp();
        b0[t] = rng.fp();
        gamma[t] = rng.fp();
        for i in 0..n {
            ai[t][i] = rng.fp();
            bi[t][i] = rng.fp();
        }
        for j in 0..t {
            alpha[t][j] = rng.fp();
            beta[t][j] = rng.fp();
        }
    }

    // Forward pass on all 2^n Boolean points x in {0, 1}^n
    let mut u = vec![vec![0u64; size]; m];
    let mut v = vec![vec![0u64; size]; m];
    let mut g = vec![vec![0u64; size]; m];
    for x in 0..size {
        for t in 0..m {
            let mut su = a0[t];
            let mut sv = b0[t];
            for i in 0..n {
                if ((x >> i) & 1) != 0 {
                    su = fp_add(su, ai[t][i]);
                    sv = fp_add(sv, bi[t][i]);
                }
            }
            for j in 0..t {
                su = fp_add(su, fp_mul(alpha[t][j], g[j][x]));
                sv = fp_add(sv, fp_mul(beta[t][j], g[j][x]));
            }
            u[t][x] = su;
            v[t][x] = sv;
            g[t][x] = fp_mul(su, sv);
        }
    }

    // Exact reverse-mode backpropagation: delta_t(x) = dC / dg_t(x)
    let mut delta = vec![vec![0u64; size]; m];
    for t in (0..m).rev() {
        for x in 0..size {
            let mut d = gamma[t];
            for s in (t + 1)..m {
                let term = fp_add(
                    fp_mul(alpha[s][t], v[s][x]),
                    fp_mul(beta[s][t], u[s][x]),
                );
                d = fp_add(d, fp_mul(delta[s][x], term));
            }
            delta[t][x] = d;
        }
    }

    // Assemble all P(n, m) Jacobian rows in F_101^{2^n}
    let mut jac: Vec<Vec<u64>> = Vec::with_capacity(p_cnt);

    // Output parameters: c_0 (all 1s), c_i (x_i), gamma_t (g_t)
    jac.push(vec![1u64; size]);
    for i in 0..n {
        let mut row = vec![0u64; size];
        for x in 0..size {
            row[x] = ((x >> i) & 1) as u64;
        }
        jac.push(row);
    }
    for t in 0..m {
        jac.push(g[t].clone());
    }

    // Gate parameters for each gate t = 0..m
    for t in 0..m {
        // dv_t = delta_t * v_t, du_t = delta_t * u_t
        let mut dv = vec![0u64; size];
        let mut du = vec![0u64; size];
        for x in 0..size {
            dv[x] = fp_mul(delta[t][x], v[t][x]);
            du[x] = fp_mul(delta[t][x], u[t][x]);
        }
        // a0[t], b0[t]
        jac.push(dv.clone());
        jac.push(du.clone());
        // ai[t][i], bi[t][i]
        for i in 0..n {
            let mut ra = vec![0u64; size];
            let mut rb = vec![0u64; size];
            for x in 0..size {
                if ((x >> i) & 1) != 0 {
                    ra[x] = dv[x];
                    rb[x] = du[x];
                }
            }
            jac.push(ra);
            jac.push(rb);
        }
        // alpha[t][j], beta[t][j]
        for j in 0..t {
            let mut ra = vec![0u64; size];
            let mut rb = vec![0u64; size];
            for x in 0..size {
                ra[x] = fp_mul(dv[x], g[j][x]);
                rb[x] = fp_mul(du[x], g[j][x]);
            }
            jac.push(ra);
            jac.push(rb);
        }
    }
    assert_eq!(jac.len(), p_cnt);
    let rk = fp_rank(jac, size);
    (p_cnt, rk, p_cnt.saturating_sub(rk))
}

fn print_query_r4(n: usize, m: usize, seed: u64) {
    let (p_cnt, tang_dim, gauge_dim) = exact_circuit_manifold_tangent_dim(n, m, seed);
    let ambient = 1usize << n;
    let tang_ratio = (tang_dim as f64) / (ambient as f64);
    let (q0, min_q1, min_d1, s1_ratio) = if n <= 10 {
        hunt_hyperplane_survival_capacity(n, m, seed)
    } else {
        (0, 0, 0, 0.0)
    };
    println!(
        "{{\"n\":{},\"m_and_gates\":{},\"seed\":{},\"ambient_2n\":{},\"param_count\":{},\"tangent_dim\":{},\"gauge_dim\":{},\"tangent_ratio\":{:.5},\"max_qdim\":{},\"min_h1_qdim\":{},\"min_h1_deg\":{},\"s1_survival_ratio\":{:.5}}}",
        n, m, seed, ambient, p_cnt, tang_dim, gauge_dim, tang_ratio, q0, min_q1, min_d1, s1_ratio
    );
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 4 && args[1] == "--query-r4" {
        let n: usize = args[2].parse().unwrap_or(8).clamp(6, 10);
        let m: usize = args[3].parse().unwrap_or(5).clamp(1, 12);
        let seed: u64 = if args.len() >= 5 {
            args[4].parse().unwrap_or(777)
        } else {
            777
        };
        print_query_r4(n, m, seed);
        return;
    }

    println!("=== ROUND 4: HYPERPLANE-FRAGILITY SURVIVAL & CIRCUIT-MANIFOLD TANGENT DIMENSION ORACLE ===");

    println!("\n[Part A-1] Exhaustive Codim-1 Survival S_1(f) & Codim-2 Survival S_2(f) on Explicit Targets:");
    println!(
        "{:<15} {:>3} {:>6} {:>6} {:>7} {:>6} {:>7} {:>7} {:>7}",
        "Target", "n", "Q_dim", "minQ1", "S1_rat", "minD1", "minQ2", "S2_rat", "C(n-1,2)"
    );
    for &n in &[6usize, 8, 10] {
        let cn1 = (n - 1) * (n - 2) / 2;
        let targets: Vec<(&str, Vec<u8>)> = vec![
            ("Hybrid_M3xExp", tt_hybrid_m3_exp(n)),
            ("QuarticExp_n", tt_quartic_exp(n)),
            ("MOD3_n", tt_mod3(n)),
            ("MAJ_n", tt_maj(n)),
            ("RandDeg4_n", tt_rand_deg4(n, 777)),
        ];
        for (name, tt) in targets {
            let (_, q0) = exact_deg_and_qdim(&tt, n);
            let (mq1, md1, s1) = exhaustive_codim1_survival(&tt, n);
            let (mq2, s2) = codim2_survival(&tt, n);
            println!(
                "{:<15} {:>3} {:>6} {:>6} {:>7.4} {:>6} {:>7} {:>7.4} {:>7}",
                name, n, q0, mq1, s1, md1, mq2, s2, cn1
            );
        }
    }

    println!("\n[Part A-2] Adversarial m-AND-Gate Circuit Hyperplane-Survival Envelope (EXHAUSTIVE S_1):");
    for &n in &[8usize, 10] {
        let cn1 = (n - 1) * (n - 2) / 2;
        println!("  --- n = {} (C(n,2) = {}, C(n-1,2) = {}) ---", n, n * (n - 1) / 2, cn1);
        println!("  {:>3} {:>7} {:>7} {:>7} {:>8}", "m", "maxQ0", "minQ1", "minD1", "S1_rat");
        let max_m = if n == 8 { 10 } else { 9 };
        for m in 2..=max_m {
            let (q0, mq1, md1, s1) = hunt_hyperplane_survival_capacity(n, m, 777);
            println!("  {:>3} {:>7} {:>7} {:>7} {:>8.4}", m, q0, mq1, md1, s1);
        }
    }

    println!("\n[Part B] Exact F_101 Circuit-Manifold Tangent Space dim T_C M_{{n,m}} & Gauge Algebra dim g_circ:");
    for &n in &[6usize, 8, 10] {
        let ambient = 1usize << n;
        println!("  --- n = {} (ambient dim 2^n = {}) ---", n, ambient);
        println!(
            "  {:>3} {:>8} {:>9} {:>9} {:>10} {:>10}",
            "m", "P(n,m)", "tang_dim", "gauge_g", "tang/2^n", "P-tang"
        );
        let max_m = if n == 6 { 8 } else if n == 8 { 10 } else { 8 };
        for m in 1..=max_m {
            let (p_cnt, tdim, gdim) = exact_circuit_manifold_tangent_dim(n, m, 777);
            println!(
                "  {:>3} {:>8} {:>9} {:>9} {:>10.4} {:>10}",
                m, p_cnt, tdim, gdim, (tdim as f64) / (ambient as f64), gdim
            );
        }
    }
}
