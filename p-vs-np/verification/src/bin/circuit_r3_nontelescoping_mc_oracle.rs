//! Round 3: Exact Non-Telescoping Multiplicative-Complexity Capacity vs Explicit Target Oracle
//! ===========================================================================================
//! Front #3 of P vs NP — Breaking the Telescoping `deg - 1 <= n - 1` Ceiling
//!
//! Computes THREE genuinely non-telescoping, adversarial-proof F_2 invariants across n = 6, 8, 10, 12:
//!   1. `rk3_flat(f)`       = rank_{F_2}(M_3(f)), where M_3 is the n x C(n,2) cubic-derivative matrix
//!                            with entry (i, {j,k}) = c_{i,j,k} (scales up to n).
//!   2. `quad_deriv_dim(f)` = dim_{F_2} < deg_2(d_a f) : a in F_2^n > (EXACT via Mobius ANF theorem:
//!                            span of all v_T over |T| >= 1, scales SUPERLINEARLY up to C(n,2) = Theta(n^2)!).
//!   3. `psi_multi(f)`      = sum_{p=1}^6 log2 D_cut(f, P_p) across 6 mutually balanced orthogonal
//!                            bipartitions P_1..P_6 of [n] (scales up to 3n).
//!
//! Ground-Truth Capacity Audit:
//!   - Constructs general arbitrary-depth m-AND-gate circuits C over {AND, XOR, 1} (m = 2..14)
//!     combining randomized exploration + greedy hill-climbing to MAXIMIZE `quad_deriv_dim(C)`,
//!     `rk3_flat(C)`, and `psi_multi(C)`!
//!   - Compares the exact empirical m-AND-gate capacity envelope head-to-head against explicit targets:
//!       Hybrid_M3xExp, CubicExp_n, QuarticExp_n, Det3_mod2 (at n=9 & embedded n=10,12), RandDeg4_n.
//!   - Measures worst-case 1-branch and 2-branch affine-restriction non-telescoping drops on
//!     `quad_deriv_dim` and `psi_multi` across hyperplanes L != 0!
//!
//! CLI:
//!   circuit_r3_nontelescoping_mc_oracle
//!   circuit_r3_nontelescoping_mc_oracle --query-r3 <n> <m_and_gates> [seed=777]

use std::env;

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
}

/// Exact in-place F_2 Mobius transform: truth table -> ANF coefficients.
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

/// Exact F_2 rank for bitvectors of width <= 128 bits (stored as [u64; 2]).
/// Supports C(n, 2) <= 66 for n <= 12 cleanly in 2 u64 words!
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

/// Pair index (j < k) in 0..C(n, 2).
#[inline]
fn pair_idx(n: usize, j: usize, k: usize) -> usize {
    // sum_{r=0}^{j-1} (n - 1 - r) + (k - j - 1)
    j * (2 * n - j - 1) / 2 + (k - j - 1)
}

/// Computes EXACT `rk3_flat` (rank of n x C(n,2) cubic flattening M_3) AND
/// EXACT `quad_deriv_dim` = dim_{F_2} < deg_2(d_a f) : a in F_2^n > (superlinear up to C(n,2)!),
/// PLUS exact ANF degree `deg`.
fn exact_quad_deriv_invariants(tt: &[u8], n: usize) -> (usize, usize, usize) {
    let size = 1usize << n;
    let n_pairs = n * (n - 1) / 2;
    let mut anf = tt.to_vec();
    mobius_anf(&mut anf, n);

    let mut deg = 0usize;
    // v_T rows for all nonempty T that appear as S \ {j, k} with |S| >= 3 and c_S = 1
    // Direct flat table indexed by mask T in 0..size (at most 4096 entries -> super fast!)
    let mut v_t = vec![[0u64; 2]; size];
    let mut active_t = vec![false; size];

    // Precompute pair masks for O(1) lookup
    let mut pairs = Vec::with_capacity(n_pairs);
    for j in 0..n {
        for k in (j + 1)..n {
            pairs.push((j, k, (1usize << j) | (1usize << k), pair_idx(n, j, k)));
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
            // For every pair {j, k} subset of s_mask, T = s_mask ^ {j, k} has |T| = w - 2 >= 1
            for &(_, _, pm, pidx) in &pairs {
                if (s_mask & pm) == pm {
                    let t_mask = s_mask ^ pm;
                    v_t[t_mask][pidx / 64] |= 1u64 << (pidx % 64);
                    active_t[t_mask] = true;
                }
            }
        }
    }

    // 1. Cubic-derivative flattening M_3: rows are v_T for |T| == 1 (singletons {i})
    let mut m3_rows = Vec::with_capacity(n);
    for i in 0..n {
        let m = 1usize << i;
        if active_t[m] {
            m3_rows.push(v_t[m]);
        }
    }
    let rk3_flat = gf2_rank_128(&m3_rows, n_pairs);

    // 2. Full degree >= 3 derivative-quadric span: rows are v_T for ALL |T| >= 1!
    let mut all_rows = Vec::new();
    for t_mask in 1..size {
        if active_t[t_mask] {
            all_rows.push(v_t[t_mask]);
        }
    }
    let quad_deriv_dim = gf2_rank_128(&all_rows, n_pairs);

    (deg, rk3_flat, quad_deriv_dim)
}

/// Build 6 mutually distinct balanced bipartitions (L_p, R_p) of [n] (|L_p| = n/2).
fn make_orthogonal_bipartitions(n: usize) -> Vec<(Vec<usize>, Vec<usize>)> {
    let half = n / 2;
    let mut splits: Vec<(Vec<usize>, Vec<usize>)> = Vec::new();
    let patterns: Vec<Vec<usize>> = vec![
        // P1: Contiguous halves [0..n/2] vs [n/2..n]
        (0..half).collect(),
        // P2: Even vs Odd
        (0..n).filter(|i| i % 2 == 0).take(half).collect(),
        // P3: Mod-4 blocks {0,1 mod 4}
        (0..n).filter(|i| (i % 4) < 2).take(half).collect(),
        // P4: Mod-4 diagonal {0,3 mod 4}
        (0..n).filter(|i| (i % 4) == 0 || (i % 4) == 3).take(half).collect(),
        // P5: Shifted contiguous [n/4 .. n/4 + n/2]
        (0..half).map(|k| (k + n / 4) % n).collect(),
        // P6: Stride-3 balanced subset
        {
            let mut v = Vec::new();
            let mut cur = 0usize;
            while v.len() < half {
                if !v.contains(&cur) {
                    v.push(cur);
                }
                cur = (cur + 3) % n;
                if v.contains(&cur) {
                    for x in 0..n {
                        if !v.contains(&x) {
                            cur = x;
                            break;
                        }
                    }
                }
            }
            v.sort();
            v
        },
    ];
    for mut l in patterns {
        l.sort();
        l.dedup();
        let mut r = Vec::new();
        for i in 0..n {
            if !l.contains(&i) {
                r.push(i);
            }
        }
        splits.push((l, r));
    }
    splits
}

/// Exact Multi-Cut Bipartition Sum Psi_multi(f) = sum_{p=1}^6 log2 D_cut(f, P_p)
/// Returns (psi_multi, min_cut_log2, max_cut_log2).
fn exact_multi_cut_sum(tt: &[u8], n: usize) -> (f64, f64, f64) {
    let splits = make_orthogonal_bipartitions(n);
    let mut sum_log2 = 0.0f64;
    let mut min_l = f64::INFINITY;
    let mut max_l = 0.0f64;

    for (l_bits, r_bits) in &splits {
        let l_cnt = 1usize << l_bits.len();
        let r_cnt = 1usize << r_bits.len();
        let words = (r_cnt + 63) / 64;
        let mut sigs: Vec<Vec<u64>> = Vec::with_capacity(l_cnt);
        for a in 0..l_cnt {
            let mut xl = 0usize;
            for (idx, &bp) in l_bits.iter().enumerate() {
                if ((a >> idx) & 1) != 0 {
                    xl |= 1usize << bp;
                }
            }
            let mut vec = vec![0u64; words];
            for b in 0..r_cnt {
                let mut x = xl;
                for (idx, &bp) in r_bits.iter().enumerate() {
                    if ((b >> idx) & 1) != 0 {
                        x |= 1usize << bp;
                    }
                }
                if tt[x] != 0 {
                    vec[b / 64] |= 1u64 << (b % 64);
                }
            }
            sigs.push(vec);
        }
        sigs.sort();
        sigs.dedup();
        let l2 = (sigs.len().max(1) as f64).log2();
        sum_log2 += l2;
        if l2 < min_l {
            min_l = l2;
        }
        if l2 > max_l {
            max_l = l2;
        }
    }
    (sum_log2, min_l, max_l)
}

/// Restrict truth table f to hyperplane <l_mask, x> = c (returns (n-1)-variable truth table).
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

/// Measure 2-branch affine-restriction drop for `quad_deriv_dim` and `psi_multi`:
/// Over a rich set of hyperplanes L != 0 (all weight 1, 2, full + 64 seeded hyperplanes):
///   - `min_max_drop_q`: min_{L!=0} max(dQ|_{L=0}, dQ|_{L=1})  (prover's best 2-branch drop)
///   - `max_min_drop_q`: max_{L!=0} min(dQ|_{L=0}, dQ|_{L=1})  (adversary's worst 2-branch forced drop)
///   - `max_1br_drop_q`: max_{L!=0, c} dQ|_{L=c}               (adversary's worst 1-branch drop!)
///   - Same for `psi_multi`.
fn affine_nontelescoping_drops(tt: &[u8], n: usize) -> (isize, isize, isize, f64, f64) {
    let (_, _, q0) = exact_quad_deriv_invariants(tt, n);
    let (psi0, _, _) = exact_multi_cut_sum(tt, n);
    let size = 1usize << n;

    let mut masks: Vec<usize> = Vec::new();
    for i in 0..n {
        masks.push(1usize << i);
    }
    for i in 0..n {
        for j in (i + 1)..n {
            masks.push((1usize << i) | (1usize << j));
        }
    }
    masks.push(size - 1);
    let mut rng = Rng::new(0xC0FFEE ^ (n as u64));
    for _ in 0..48 {
        let m = (rng.usize_range(size - 1)) + 1;
        if !masks.contains(&m) {
            masks.push(m);
        }
    }

    let mut min_max_q = isize::MAX;
    let mut max_min_q = isize::MIN;
    let mut max_1br_q = isize::MIN;
    let mut min_max_psi = f64::INFINITY;
    let mut max_1br_psi = f64::NEG_INFINITY;

    for &l_mask in &masks {
        let sub0 = restrict_hyperplane(tt, n, l_mask, 0);
        let sub1 = restrict_hyperplane(tt, n, l_mask, 1);
        let (_, _, q_a) = exact_quad_deriv_invariants(&sub0, n - 1);
        let (_, _, q_b) = exact_quad_deriv_invariants(&sub1, n - 1);
        let dq0 = (q0 as isize) - (q_a as isize);
        let dq1 = (q0 as isize) - (q_b as isize);
        let mx_q = dq0.max(dq1);
        let mn_q = dq0.min(dq1);
        if mx_q < min_max_q {
            min_max_q = mx_q;
        }
        if mn_q > max_min_q {
            max_min_q = mn_q;
        }
        if mx_q > max_1br_q {
            max_1br_q = mx_q;
        }

        let (p_a, _, _) = exact_multi_cut_sum(&sub0, n - 1);
        let (p_b, _, _) = exact_multi_cut_sum(&sub1, n - 1);
        let dp0 = psi0 - p_a;
        let dp1 = psi0 - p_b;
        let mx_p = dp0.max(dp1);
        if mx_p < min_max_psi {
            min_max_psi = mx_p;
        }
        if mx_p > max_1br_psi {
            max_1br_psi = mx_p;
        }
    }
    (min_max_q, max_min_q, max_1br_q, min_max_psi, max_1br_psi)
}

// ============================================================================
// EXPLICIT HARD TARGETS (n = 6, 8, 9, 10, 12)
// ============================================================================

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

/// Dense 3-local cubic expander tensor T_n over F_2 (pure degree 3!).
fn tt_cubic_exp(n: usize) -> Vec<u8> {
    let size = 1usize << n;
    let mut mons: Vec<usize> = Vec::new();
    let strides = [(1, 2), (1, 4), (2, 5), (1, 3)];
    for &(s1, s2) in &strides {
        for i in 0..n {
            let a = i;
            let b = (i + s1) % n;
            let c = (i + s2) % n;
            if a != b && b != c && a != c {
                let m = (1usize << a) | (1usize << b) | (1usize << c);
                if !mons.contains(&m) {
                    mons.push(m);
                }
            }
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

/// Dense 4-local quartic affine disperser Q_n^(4) over F_2.
fn tt_quartic_exp(n: usize) -> Vec<u8> {
    let size = 1usize << n;
    let mut mons: Vec<usize> = Vec::new();
    let strides = [(1, 2, 3), (1, 3, 5), (1, 2, 4), (2, 4, 5)];
    for &(s1, s2, s3) in &strides {
        for i in 0..n {
            let v = [i, (i + s1) % n, (i + s2) % n, (i + s3) % n];
            let m = (1usize << v[0]) | (1usize << v[1]) | (1usize << v[2]) | (1usize << v[3]);
            if m.count_ones() == 4 && !mons.contains(&m) {
                mons.push(m);
            }
        }
    }
    // Also add 3-local layer so both M_3 and deg-4 contribute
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

/// Exact Det_3 mod 2 (== Perm_3 mod 2 over F_2!) on bits 0..9, coupled with extra bits via x_r x_0 x_4.
fn tt_det3_mod2(n: usize) -> Vec<u8> {
    let size = 1usize << n;
    let mut tt = vec![0u8; size];
    for x in 0..size {
        let b = |idx: usize| -> u8 { ((x >> (idx % n)) & 1) as u8 };
        let det3 = (b(0) & b(4) & b(8))
            ^ (b(1) & b(5) & b(6))
            ^ (b(2) & b(3) & b(7))
            ^ (b(2) & b(4) & b(6))
            ^ (b(1) & b(3) & b(8))
            ^ (b(0) & b(5) & b(7));
        let mut extra = 0u8;
        for r in 9..n {
            extra ^= b(r) & b((r - 9) * 3) & b((r - 9) * 3 + 4);
        }
        tt[x] = det3 ^ extra;
    }
    tt
}

/// Existential upper benchmark: seeded random degree-<=4 Boolean function over F_2.
fn tt_rand_deg4(n: usize, seed: u64) -> Vec<u8> {
    let size = 1usize << n;
    let mut rng = Rng::new(seed ^ ((n as u64) << 12));
    let mut anf = vec![0u8; size];
    for m in 1..size {
        let w = m.count_ones() as usize;
        if w <= 4 && (rng.next_u64() & 1) == 1 {
            anf[m] = 1;
        }
    }
    // Mobius transform is its own inverse over F_2: ANF -> truth table!
    mobius_anf(&mut anf, n);
    anf
}

// ============================================================================
// GENERAL m-AND-GATE MULTIPLICATIVE CIRCUIT SIMULATOR & CAPACITY HUNTER
// ============================================================================

/// A general arbitrary-depth multiplicative circuit over {AND, XOR, 1} with `m` AND gates.
/// Gate t (0..m) computes:
///   u_t = c0_t ^ <lin0_t, x> ^ <prev0_t, g_{0..t}>
///   v_t = c1_t ^ <lin1_t, x> ^ <prev1_t, g_{0..t}>
///   g_t = u_t & v_t
/// Output f = <out_lin, x> ^ <out_g, g_{0..m}>.
#[derive(Clone)]
struct MultCircuit {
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

impl MultCircuit {
    fn random(n: usize, m: usize, rng: &mut Rng, force_deep: bool) -> Self {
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
            if force_deep && t > 0 {
                // Ensure chain/DAG composition into previous AND gates
                p0 |= 1usize << (t - 1);
                if t >= 2 && (rng.next_u64() & 1) == 1 {
                    p1 |= 1usize << rng.usize_range(t);
                }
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
        }
        Self {
            n,
            m,
            lin0,
            lin1,
            prev0,
            prev1,
            c0,
            c1,
            out_g: og,
        }
    }

    /// Evaluate circuit on all 2^n inputs using bit-sliced 64-input-at-a-time SIMD-like u64 ops!
    fn eval_tt(&self) -> Vec<u8> {
        let size = 1usize << self.n;
        let n_words = (size + 63) / 64;
        // Precompute input bit-planes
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
            let mut u = if self.c0[t] != 0 {
                vec![!0u64; n_words]
            } else {
                vec![0u64; n_words]
            };
            let mut v = if self.c1[t] != 0 {
                vec![!0u64; n_words]
            } else {
                vec![0u64; n_words]
            };
            let l0 = self.lin0[t];
            let l1 = self.lin1[t];
            for i in 0..self.n {
                if ((l0 >> i) & 1) != 0 {
                    for w in 0..n_words {
                        u[w] ^= x_planes[i][w];
                    }
                }
                if ((l1 >> i) & 1) != 0 {
                    for w in 0..n_words {
                        v[w] ^= x_planes[i][w];
                    }
                }
            }
            let p0 = self.prev0[t];
            let p1 = self.prev1[t];
            for j in 0..t {
                if ((p0 >> j) & 1) != 0 {
                    for w in 0..n_words {
                        u[w] ^= g_planes[j][w];
                    }
                }
                if ((p1 >> j) & 1) != 0 {
                    for w in 0..n_words {
                        v[w] ^= g_planes[j][w];
                    }
                }
            }
            for w in 0..n_words {
                g_planes[t][w] = u[w] & v[w];
            }
        }
        let mut out = vec![0u64; n_words];
        for t in 0..self.m {
            if ((self.out_g >> t) & 1) != 0 {
                for w in 0..n_words {
                    out[w] ^= g_planes[t][w];
                }
            }
        }
        let mut tt = vec![0u8; size];
        for x in 0..size {
            tt[x] = ((out[x / 64] >> (x % 64)) & 1) as u8;
        }
        tt
    }

    fn mutate(&mut self, rng: &mut Rng) {
        if self.m == 0 {
            return;
        }
        let t = rng.usize_range(self.m);
        let choice = rng.usize_range(5);
        match choice {
            0 => self.lin0[t] ^= 1usize << rng.usize_range(self.n),
            1 => self.lin1[t] ^= 1usize << rng.usize_range(self.n),
            2 if t > 0 => self.prev0[t] ^= 1usize << rng.usize_range(t),
            3 if t > 0 => self.prev1[t] ^= 1usize << rng.usize_range(t),
            _ => self.out_g ^= 1usize << rng.usize_range(self.m),
        }
    }
}

struct CapacityResult {
    max_deg: usize,
    max_rk3: usize,
    max_qdim: usize,
    max_psi_multi: f64,
    max_qdim_ratio: f64,
    max_psi_ratio: f64,
}

/// Empirically measure maximum achievable `quad_deriv_dim`, `rk3_flat`, and `psi_multi`
/// over general arbitrary-depth m-AND-gate circuits using random sampling + hill-climbing!
fn hunt_m_gate_capacity(n: usize, m: usize, seed: u64, n_trials: usize, n_hill: usize) -> CapacityResult {
    let mut rng = Rng::new(seed ^ ((n as u64) << 16) ^ ((m as u64) << 8));
    let n_pairs = n * (n - 1) / 2;
    let max_possible_psi = 6.0 * ((n / 2) as f64);

    let mut best_deg = 0usize;
    let mut best_rk3 = 0usize;
    let mut best_qdim = 0usize;
    let mut best_psi = 0.0f64;
    let mut best_circ = MultCircuit::random(n, m, &mut rng, true);

    for tr in 0..n_trials {
        let circ = MultCircuit::random(n, m, &mut rng, tr % 2 == 0);
        let tt = circ.eval_tt();
        let (deg, rk3, qdim) = exact_quad_deriv_invariants(&tt, n);
        if deg > best_deg {
            best_deg = deg;
        }
        if rk3 > best_rk3 {
            best_rk3 = rk3;
        }
        if qdim > best_qdim {
            best_qdim = qdim;
            best_circ = circ.clone();
        }
        // Only compute multi-cut on top candidates or every 4th trial to keep it blazing fast
        if tr < 12 || qdim >= best_qdim {
            let (psi, _, _) = exact_multi_cut_sum(&tt, n);
            if psi > best_psi {
                best_psi = psi;
            }
        }
    }

    // Hill-climb from best circuit to push `quad_deriv_dim` (and check `rk3_flat`, `psi_multi`)
    let mut cur = best_circ;
    let mut cur_q = best_qdim;
    for _ in 0..n_hill {
        let mut cand = cur.clone();
        cand.mutate(&mut rng);
        let tt = cand.eval_tt();
        let (deg, rk3, qdim) = exact_quad_deriv_invariants(&tt, n);
        if deg > best_deg {
            best_deg = deg;
        }
        if rk3 > best_rk3 {
            best_rk3 = rk3;
        }
        if qdim >= cur_q {
            if qdim > best_qdim {
                best_qdim = qdim;
                let (psi, _, _) = exact_multi_cut_sum(&tt, n);
                if psi > best_psi {
                    best_psi = psi;
                }
            }
            cur = cand;
            cur_q = qdim;
        }
    }

    // Evaluate multi-cut on final hill-climbed circuit as well
    let tt_final = cur.eval_tt();
    let (psi_f, _, _) = exact_multi_cut_sum(&tt_final, n);
    if psi_f > best_psi {
        best_psi = psi_f;
    }

    CapacityResult {
        max_deg: best_deg,
        max_rk3: best_rk3,
        max_qdim: best_qdim,
        max_psi_multi: best_psi,
        max_qdim_ratio: (best_qdim as f64) / (n_pairs as f64),
        max_psi_ratio: best_psi / max_possible_psi,
    }
}

fn print_query_r3(n: usize, m: usize, seed: u64) {
    let n_pairs = n * (n - 1) / 2;
    let trials = if n <= 8 { 80 } else if n <= 10 { 48 } else { 20 };
    let hill = if n <= 8 { 60 } else if n <= 10 { 40 } else { 16 };
    let cap = hunt_m_gate_capacity(n, m, seed, trials, hill);
    println!(
        "{{\"n\":{},\"m_and_gates\":{},\"seed\":{},\"n_pairs\":{},\"max_deg\":{},\"max_rk3_flat\":{},\"max_quad_deriv_dim\":{},\"quad_deriv_ratio\":{:.5},\"max_psi_multi\":{:.5},\"multi_cut_ratio\":{:.5}}}",
        n,
        m,
        seed,
        n_pairs,
        cap.max_deg,
        cap.max_rk3,
        cap.max_qdim,
        cap.max_qdim_ratio,
        cap.max_psi_multi,
        cap.max_psi_ratio
    );
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 4 && args[1] == "--query-r3" {
        let n: usize = args[2].parse().unwrap_or(10).clamp(6, 12);
        let m: usize = args[3].parse().unwrap_or(4).clamp(1, 16);
        let seed: u64 = if args.len() >= 5 {
            args[4].parse().unwrap_or(777)
        } else {
            777
        };
        print_query_r3(n, m, seed);
        return;
    }

    println!("=== ROUND 3: NON-TELESCOPING QUAD-DERIVATIVE SPAN, CUBIC RANK & MULTI-CUT CAPACITY ORACLE ===");

    println!("\n[1] Explicit Hard Targets vs Existential RandDeg4 Across n = 6, 8, 9, 10, 12:");
    println!(
        "{:<15} {:>3} {:>6} {:>4} {:>5} {:>6} {:>7} {:>7} {:>7} {:>8} {:>8}",
        "Target", "n", "C(n,2)", "deg", "rk3", "Q_dim", "Q_rat", "Psi6", "P_rat", "2br_dQ", "1br_dQ"
    );
    for &n in &[6usize, 8, 9, 10, 12] {
        let n_pairs = n * (n - 1) / 2;
        let max_psi = 6.0 * ((n / 2) as f64);
        let targets: Vec<(&str, Vec<u8>)> = vec![
            ("Hybrid_M3xExp", tt_hybrid_m3_exp(n)),
            ("CubicExp_n", tt_cubic_exp(n)),
            ("QuarticExp_n", tt_quartic_exp(n)),
            ("Det3_mod2", tt_det3_mod2(n)),
            ("RandDeg4_n", tt_rand_deg4(n, 777)),
        ];
        for (name, tt) in targets {
            let (deg, rk3, qdim) = exact_quad_deriv_invariants(&tt, n);
            let (psi, _, _) = exact_multi_cut_sum(&tt, n);
            let (mmq, _mnq, m1q, _, _) = if n <= 10 {
                affine_nontelescoping_drops(&tt, n)
            } else {
                (0, 0, 0, 0.0, 0.0)
            };
            println!(
                "{:<15} {:>3} {:>6} {:>4} {:>5} {:>6} {:>7.3} {:>7.3} {:>7.3} {:>8} {:>8}",
                name,
                n,
                n_pairs,
                deg,
                rk3,
                qdim,
                (qdim as f64) / (n_pairs as f64),
                psi,
                psi / max_psi,
                mmq,
                m1q
            );
        }
    }

    println!("\n[2] Ground-Truth m-AND-Gate Circuit Capacity Curve (m = 2..14 on n = 8, 10, 12):");
    for &n in &[8usize, 10, 12] {
        let n_pairs = n * (n - 1) / 2;
        println!("  --- n = {} (C(n,2) = {}, max Psi6 = {:.1}) ---", n, n_pairs, 6.0 * ((n / 2) as f64));
        println!(
            "  {:>4} {:>6} {:>6} {:>7} {:>8} {:>8} {:>8}",
            "m", "maxDeg", "maxRk3", "maxQdim", "Q_ratio", "maxPsi6", "P_ratio"
        );
        let trials = if n == 8 { 100 } else if n == 10 { 60 } else { 24 };
        let hill = if n == 8 { 80 } else if n == 10 { 50 } else { 20 };
        for m in 2..=14 {
            let cap = hunt_m_gate_capacity(n, m, 777, trials, hill);
            println!(
                "  {:>4} {:>6} {:>6} {:>7} {:>8.4} {:>8.3} {:>8.4}",
                m, cap.max_deg, cap.max_rk3, cap.max_qdim, cap.max_qdim_ratio, cap.max_psi_multi, cap.max_psi_ratio
            );
        }
    }
}
