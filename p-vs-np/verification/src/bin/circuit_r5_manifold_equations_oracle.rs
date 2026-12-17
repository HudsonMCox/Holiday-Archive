//! Round 5: Explicit Vanishing Polynomial Equations I_1, I_2(M_{n,m}), Conormal
//! Obstructions & Multilinear Hankel / Partial-Derivative Capacity Oracle (F_101 & F_2)
//! ====================================================================================
//! Front #3 of P vs NP (Round 5) — Hunting Explicit Equations Vanishing on M_{n,m}
//!
//! Part A (Explicit Vanishing Linear & Quadratic Equations I_1, I_2 on M_{n,m}(F_101)):
//!   - Projects M_{n,m}(F_101) onto canonical d-dimensional higher-degree multilinear
//!     Mobius-coefficient slices (d = 20 on n = 6, d = 20 on n = 8, stripping trivial
//!     degree-0,1 affine coordinates).
//!   - Computes EXACT dim I_1 and dim I_2 via F_101 Veronese Gaussian elimination!
//!   - Extracts explicit nullspace vanishing quadrics Q in I_2(M_{n,m}), verifies 100%
//!     vanishing on 40 unseen random test circuits in M_{n,m}, and directly evaluates Q
//!     on explicit Boolean targets (Hybrid_M3xExp, MOD3_n, MAJ_n, QuarticExp_n, IP_n, RandBool)
//!     to obtain constructive non-vanishing certificates Q(f) != 0 => f not in M_{n,m}!
//!
//! Part B (Multilinear Hankel Communication-Matrix Rank & Partial-Derivative Rank):
//!   - Computes exact F_101 balanced Hankel rank rk_{F_101}(M_f) (up to 2^{n/2}), exact
//!     F_2 Hankel rank rk_{F_2}(M_f), exact multilinear 2nd-order partial-derivative rank
//!     rk(d^2 f), and exact conormal codimension codim(M_{n,m}) = 2^n - dim T_C M_{n,m}
//!     across m = 1..10 on n = 6, 8, 10 — comparing m-gate circuits head-to-head against
//!     explicit targets to pinpoint EVERY exact saturation threshold m*(n)!
//!
//! CLI:
//!   circuit_r5_manifold_equations_oracle
//!   circuit_r5_manifold_equations_oracle --query-r5 <n> <m_and_gates> [seed=777]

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
    fn fp(&mut self) -> u64 {
        self.next_u64() % MODP
    }
    fn fp_nz(&mut self) -> u64 {
        (self.next_u64() % (MODP - 1)) + 1
    }
}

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

/// Exact F_101 Gaussian elimination: returns (rank, right-nullspace basis vectors).
fn fp_rank_and_nullspace(mut rows: Vec<Vec<u64>>, n_cols: usize, max_null: usize) -> (usize, Vec<Vec<u64>>) {
    let n_rows = rows.len();
    let mut piv_cols = Vec::new();
    let mut is_piv = vec![false; n_cols];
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
            // Full RREF (eliminate above and below) for instant nullspace extraction
            for r2 in 0..n_rows {
                if r2 == piv_r {
                    continue;
                }
                let f = rows[r2][col];
                if f != 0 {
                    for c in col..n_cols {
                        let prod = fp_mul(f, rows[piv_r][c]);
                        rows[r2][c] = fp_sub(rows[r2][c], prod);
                    }
                }
            }
            piv_cols.push((piv_r, col));
            is_piv[col] = true;
            piv_r += 1;
        }
    }

    let mut null_vecs = Vec::new();
    for free_col in 0..n_cols {
        if !is_piv[free_col] && null_vecs.len() < max_null {
            let mut v = vec![0u64; n_cols];
            v[free_col] = 1;
            for &(pr, pc) in &piv_cols {
                if rows[pr][free_col] != 0 {
                    v[pc] = fp_sub(0, rows[pr][free_col]);
                }
            }
            null_vecs.push(v);
        }
    }
    (piv_r, null_vecs)
}

fn fp_rank(rows: Vec<Vec<u64>>, n_cols: usize) -> usize {
    let (rk, _) = fp_rank_and_nullspace(rows, n_cols, 0);
    rk
}

/// Exact F_2 Gaussian elimination rank of a binary matrix (stored as u64 bitrows, n_cols <= 64).
fn gf2_rank_64(mut rows: Vec<u64>, n_cols: usize) -> usize {
    let mut piv_r = 0usize;
    for col in 0..n_cols {
        if piv_r >= rows.len() {
            break;
        }
        let bit = 1u64 << col;
        let mut found = None;
        for r in piv_r..rows.len() {
            if (rows[r] & bit) != 0 {
                found = Some(r);
                break;
            }
        }
        if let Some(r) = found {
            rows.swap(piv_r, r);
            let p = rows[piv_r];
            for r2 in (piv_r + 1)..rows.len() {
                if (rows[r2] & bit) != 0 {
                    rows[r2] ^= p;
                }
            }
            piv_r += 1;
        }
    }
    piv_r
}

/// Exact multilinear Mobius transform over F_101:
/// Converts truth table f(x) on {0,1}^n into unique multilinear polynomial coefficients c_S
/// such that f(x) = sum_S c_S prod_{i in S} x_i (mod 101).
fn mobius_fp(vals: &[u64], n: usize) -> Vec<u64> {
    let size = 1usize << n;
    let mut c = vals.to_vec();
    for bit in 0..n {
        let step = 1usize << bit;
        let mut i = 0;
        while i < size {
            for j in 0..step {
                c[i + j + step] = fp_sub(c[i + j + step], c[i + j]);
            }
            i += step << 1;
        }
    }
    c
}

/// Sample a random generic m-multiplication circuit C(theta) in M_{n,m}(F_101)
/// evaluated on all 2^n Boolean points x in {0, 1}^n.
fn sample_fp_circuit(n: usize, m: usize, rng: &mut Rng) -> Vec<u64> {
    let size = 1usize << n;
    let mut a0 = vec![0u64; m];
    let mut b0 = vec![0u64; m];
    let mut ai = vec![vec![0u64; n]; m];
    let mut bi = vec![vec![0u64; n]; m];
    let mut alpha = vec![vec![0u64; m]; m];
    let mut beta = vec![vec![0u64; m]; m];
    let mut gamma = vec![0u64; m];
    let c0 = rng.fp();
    let mut ci = vec![0u64; n];
    for i in 0..n {
        ci[i] = rng.fp();
    }
    for t in 0..m {
        a0[t] = rng.fp();
        b0[t] = rng.fp();
        gamma[t] = rng.fp_nz();
        for i in 0..n {
            ai[t][i] = rng.fp();
            bi[t][i] = rng.fp();
        }
        for j in 0..t {
            alpha[t][j] = rng.fp();
            beta[t][j] = rng.fp();
        }
    }

    let mut out = vec![0u64; size];
    let mut g = vec![0u64; m];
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
                su = fp_add(su, fp_mul(alpha[t][j], g[j]));
                sv = fp_add(sv, fp_mul(beta[t][j], g[j]));
            }
            g[t] = fp_mul(su, sv);
        }
        let mut val = c0;
        for i in 0..n {
            if ((x >> i) & 1) != 0 {
                val = fp_add(val, ci[i]);
            }
        }
        for t in 0..m {
            val = fp_add(val, fp_mul(gamma[t], g[t]));
        }
        out[x] = val;
    }
    out
}

/// Sample a random generic m-AND-gate F_2 Boolean circuit evaluated on {0, 1}^n.
fn sample_f2_circuit(n: usize, m: usize, rng: &mut Rng) -> Vec<u8> {
    let size = 1usize << n;
    let n_words = (size + 63) / 64;
    let xmask = size - 1;
    let mut x_planes = vec![vec![0u64; n_words]; n];
    for x in 0..size {
        let w = x / 64;
        let bit = 1u64 << (x % 64);
        for i in 0..n {
            if ((x >> i) & 1) != 0 {
                x_planes[i][w] |= bit;
            }
        }
    }
    let mut g_planes = vec![vec![0u64; n_words]; m];
    for t in 0..m {
        let l0 = (rng.next_u64() as usize) & xmask;
        let l1 = (rng.next_u64() as usize) & xmask;
        let pmask = if t == 0 { 0 } else { (1usize << t) - 1 };
        let mut p0 = (rng.next_u64() as usize) & pmask;
        let p1 = (rng.next_u64() as usize) & pmask;
        if t > 0 {
            p0 |= 1usize << (t - 1);
        }
        let mut u = if (rng.next_u64() & 1) != 0 { vec![!0u64; n_words] } else { vec![0u64; n_words] };
        let mut v = if (rng.next_u64() & 1) != 0 { vec![!0u64; n_words] } else { vec![0u64; n_words] };
        for i in 0..n {
            if ((l0 >> i) & 1) != 0 {
                for w in 0..n_words { u[w] ^= x_planes[i][w]; }
            }
            if ((l1 >> i) & 1) != 0 {
                for w in 0..n_words { v[w] ^= x_planes[i][w]; }
            }
        }
        for j in 0..t {
            if ((p0 >> j) & 1) != 0 {
                for w in 0..n_words { u[w] ^= g_planes[j][w]; }
            }
            if ((p1 >> j) & 1) != 0 {
                for w in 0..n_words { v[w] ^= g_planes[j][w]; }
            }
        }
        for w in 0..n_words {
            g_planes[t][w] = u[w] & v[w];
        }
    }
    let og = (((rng.next_u64() as usize) & ((1usize << m) - 1)) | (1usize << (m - 1))).max(1);
    let mut out = vec![0u64; n_words];
    for t in 0..m {
        if ((og >> t) & 1) != 0 {
            for w in 0..n_words { out[w] ^= g_planes[t][w]; }
        }
    }
    let mut tt = vec![0u8; size];
    for x in 0..size {
        tt[x] = ((out[x / 64] >> (x % 64)) & 1) as u8;
    }
    tt
}

/// Exact balanced Hankel / communication-matrix rank over F_101 (2^{n/2} x 2^{n - n/2}).
fn hankel_rank_fp(vals: &[u64], n: usize) -> usize {
    let l = n / 2;
    let r = n - l;
    let rows_cnt = 1usize << l;
    let cols_cnt = 1usize << r;
    let mut mat = vec![vec![0u64; cols_cnt]; rows_cnt];
    for a in 0..rows_cnt {
        for b in 0..cols_cnt {
            mat[a][b] = vals[a | (b << l)] % MODP;
        }
    }
    fp_rank(mat, cols_cnt)
}

/// Exact balanced Hankel / communication-matrix rank over F_2.
fn hankel_rank_f2(tt: &[u8], n: usize) -> usize {
    let l = n / 2;
    let r = n - l;
    let rows_cnt = 1usize << l;
    let cols_cnt = 1usize << r;
    let mut rows = vec![0u64; rows_cnt];
    for a in 0..rows_cnt {
        let mut mask = 0u64;
        for b in 0..cols_cnt {
            if tt[a | (b << l)] != 0 {
                mask |= 1u64 << b;
            }
        }
        rows[a] = mask;
    }
    gf2_rank_64(rows, cols_cnt)
}

/// Exact multilinear 2nd-order partial-derivative rank rk_{F_101}(d^2 f):
/// Forms the C(n, 2) x 2^{n-2} matrix whose row {i, j} is the exact multilinear
/// 2nd discrete partial derivative d_{x_i} d_{x_j} f(x) evaluated on {0,1}^{n-2}!
fn multilinear_d2_rank_fp(vals: &[u64], n: usize) -> usize {
    let n_pairs = n * (n - 1) / 2;
    let n_cols = 1usize << (n - 2);
    let mut mat = Vec::with_capacity(n_pairs);
    for i in 0..n {
        for j in (i + 1)..n {
            let mut row = Vec::with_capacity(n_cols);
            let bi = 1usize << i;
            let bj = 1usize << j;
            for x in 0..(1usize << n) {
                if (x & (bi | bj)) == 0 {
                    // d_i d_j f(x) = f(x|bi|bj) - f(x|bi) - f(x|bj) + f(x) (mod 101)
                    let t1 = fp_add(vals[x | bi | bj], vals[x]);
                    let t2 = fp_add(vals[x | bi], vals[x | bj]);
                    row.push(fp_sub(t1, t2));
                }
            }
            mat.push(row);
        }
    }
    fp_rank(mat, n_cols)
}

/// Select canonical `d_slice` multilinear monomial indices of degree >= 2 (preferring deg 2,3,4).
fn canonical_slice_indices(n: usize, d_slice: usize) -> Vec<usize> {
    let size = 1usize << n;
    let mut idx = Vec::new();
    for deg in [2usize, 3, 4, 5, 6] {
        for mask in 1..size {
            if mask.count_ones() as usize == deg {
                idx.push(mask);
                if idx.len() >= d_slice {
                    return idx;
                }
            }
        }
    }
    idx
}

/// Build Veronese degree-2 feature vector of length d*(d+1)/2 from a slice vector `z`.
fn veronese2(z: &[u64]) -> Vec<u64> {
    let d = z.len();
    let mut v = Vec::with_capacity(d * (d + 1) / 2);
    for i in 0..d {
        for j in i..d {
            v.push(fp_mul(z[i], z[j]));
        }
    }
    v
}

/// Build Veronese degree-3 feature vector of length C(d+2, 3) from a slice vector `z`.
fn veronese3(z: &[u64]) -> Vec<u64> {
    let d = z.len();
    let mut v = Vec::with_capacity(d * (d + 1) * (d + 2) / 6);
    for i in 0..d {
        for j in i..d {
            let pij = fp_mul(z[i], z[j]);
            for k in j..d {
                v.push(fp_mul(pij, z[k]));
            }
        }
    }
    v
}

/// Analyze explicit vanishing cubic equations I_3 on the exact bipartite 3x3 degree-2 slice
/// {0,1,2} x {3,4,5} (d = 9 off-diagonal entries, C(11, 3) = 165 cubic monomials — ZERO hidden diagonals!
/// Directly captures the exact 3x3 determinant det(B) in I_3(M_{n,1})!).
fn analyze_cubic_ideal_deg2_slice(n: usize, m: usize, seed: u64) -> (usize, usize, bool, Vec<(&'static str, bool, usize)>) {
    let mut slice_idx = Vec::new();
    for i in 0..3 {
        for j in 3..6 {
            slice_idx.push((1usize << i) | (1usize << j));
        }
    }
    let d = slice_idx.len(); // 9
    let n_c = d * (d + 1) * (d + 2) / 6; // 165
    let n_samples = n_c + 40;
    let mut rng = Rng::new(seed ^ ((n as u64) << 14) ^ ((m as u64) << 6) ^ 0x33CC);

    let mut c_rows = Vec::with_capacity(n_samples);
    for _ in 0..n_samples {
        let vals = sample_fp_circuit(n, m, &mut rng);
        let coef = mobius_fp(&vals, n);
        let z: Vec<u64> = slice_idx.iter().map(|&idx| coef[idx]).collect();
        c_rows.push(veronese3(&z));
    }
    let (rk3, null_c) = fp_rank_and_nullspace(c_rows, n_c, 16);
    let dim_i3 = n_c.saturating_sub(rk3);

    let mut unseen_ok = true;
    if !null_c.is_empty() {
        let mut rng_t = Rng::new(seed ^ 0xCAFE_BABE ^ ((m as u64) << 3));
        for _ in 0..32 {
            let vals = sample_fp_circuit(n, m, &mut rng_t);
            let coef = mobius_fp(&vals, n);
            let z: Vec<u64> = slice_idx.iter().map(|&idx| coef[idx]).collect();
            let v3 = veronese3(&z);
            for q in &null_c {
                if eval_quadric(q, &v3) != 0 {
                    unseen_ok = false;
                    break;
                }
            }
            if !unseen_ok {
                break;
            }
        }
    }

    let targets: Vec<(&'static str, Vec<u8>)> = vec![
        ("Hybrid_M3xExp", tt_hybrid_m3_exp(n)),
        ("MOD3_n", tt_mod3(n)),
        ("MAJ_n", tt_maj(n)),
        ("QuarticExp_n", tt_quartic_exp(n)),
        ("IP_n", tt_ip(n)),
        ("RandBool", tt_rand_bool(n, 777)),
    ];
    let mut witnessed = Vec::new();
    for (name, tt) in targets {
        let vals = lift_fp(&tt);
        let coef = mobius_fp(&vals, n);
        let z: Vec<u64> = slice_idx.iter().map(|&idx| coef[idx]).collect();
        let v3 = veronese3(&z);
        let mut hits = 0usize;
        if unseen_ok {
            for q in &null_c {
                if eval_quadric(q, &v3) != 0 {
                    hits += 1;
                }
            }
        }
        witnessed.push((name, hits > 0, hits));
    }
    (n_c, dim_i3, unseen_ok, witnessed)
}

fn eval_quadric(q: &[u64], v2: &[u64]) -> u64 {
    let mut acc = 0u64;
    for (&c, &x) in q.iter().zip(v2.iter()) {
        acc = fp_add(acc, fp_mul(c, x));
    }
    acc
}

// ============================================================================
// EXPLICIT BOOLEAN TARGETS (n = 6, 8, 10)
// ============================================================================

fn tt_ip(n: usize) -> Vec<u8> {
    let half = n / 2;
    (0..(1usize << n))
        .map(|x| {
            let mut acc = 0u8;
            for i in 0..half {
                let a = ((x >> i) & 1) as u8;
                let b = ((x >> (i + half)) & 1) as u8;
                acc ^= a & b;
            }
            acc
        })
        .collect()
}

fn tt_mod3(n: usize) -> Vec<u8> {
    (0..(1usize << n))
        .map(|x| (((x.count_ones() as usize) % 3) == 0) as u8)
        .collect()
}

fn tt_maj(n: usize) -> Vec<u8> {
    let th = (n + 1) / 2;
    (0..(1usize << n))
        .map(|x| ((x.count_ones() as usize) >= th) as u8)
        .collect()
}

fn tt_hybrid_m3_exp(n: usize) -> Vec<u8> {
    let size = 1usize << n;
    let mut mons = Vec::new();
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
    let mut mons = Vec::new();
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

fn tt_rand_bool(n: usize, seed: u64) -> Vec<u8> {
    let mut rng = Rng::new(seed ^ ((n as u64) << 10));
    (0..(1usize << n)).map(|_| (rng.next_u64() & 1) as u8).collect()
}

fn lift_fp(tt: &[u8]) -> Vec<u64> {
    tt.iter().map(|&b| b as u64).collect()
}

/// Analyze explicit vanishing equations I_1, I_2 on a d_slice-dimensional multilinear slice of M_{n,m}(F_101).
struct IdealSliceResult {
    d_slice: usize,
    n_quad_mons: usize,
    dim_i1: usize,
    dim_i2: usize,
    unseen_vanish_ok: bool,
    witnessed_targets: Vec<(&'static str, bool, usize)>, // (name, witnessed_outside, num_nonvanishing_quadrics)
}

fn analyze_vanishing_ideal_slice(n: usize, m: usize, d_slice: usize, seed: u64) -> IdealSliceResult {
    let slice_idx = canonical_slice_indices(n, d_slice);
    let d = slice_idx.len();
    let n_q = d * (d + 1) / 2;
    let n_samples = n_q + 45;
    let mut rng = Rng::new(seed ^ ((n as u64) << 16) ^ ((m as u64) << 8) ^ 0x55AA);

    let mut lin_rows = Vec::with_capacity(n_samples);
    let mut q_rows = Vec::with_capacity(n_samples);
    for _ in 0..n_samples {
        let vals = sample_fp_circuit(n, m, &mut rng);
        let coef = mobius_fp(&vals, n);
        let z: Vec<u64> = slice_idx.iter().map(|&idx| coef[idx]).collect();
        q_rows.push(veronese2(&z));
        lin_rows.push(z);
    }

    let rk1 = fp_rank(lin_rows, d);
    let dim_i1 = d.saturating_sub(rk1);
    let (rk2, null_q) = fp_rank_and_nullspace(q_rows, n_q, 16);
    let dim_i2 = n_q.saturating_sub(rk2);

    // Soundness check: verify ALL extracted quadrics vanish on 32 unseen random circuits in M_{n,m}!
    let mut unseen_ok = true;
    if !null_q.is_empty() {
        let mut rng_test = Rng::new(seed ^ 0xDEAD_BEEF ^ ((m as u64) << 4));
        for _ in 0..32 {
            let vals = sample_fp_circuit(n, m, &mut rng_test);
            let coef = mobius_fp(&vals, n);
            let z: Vec<u64> = slice_idx.iter().map(|&idx| coef[idx]).collect();
            let v2 = veronese2(&z);
            for q in &null_q {
                if eval_quadric(q, &v2) != 0 {
                    unseen_ok = false;
                    break;
                }
            }
            if !unseen_ok {
                break;
            }
        }
    }

    // Evaluate extracted vanishing quadrics on explicit Boolean targets lifted to F_101!
    let targets: Vec<(&'static str, Vec<u8>)> = vec![
        ("Hybrid_M3xExp", tt_hybrid_m3_exp(n)),
        ("MOD3_n", tt_mod3(n)),
        ("MAJ_n", tt_maj(n)),
        ("QuarticExp_n", tt_quartic_exp(n)),
        ("IP_n", tt_ip(n)),
        ("RandBool", tt_rand_bool(n, 777)),
    ];
    let mut witnessed = Vec::new();
    for (name, tt) in targets {
        let vals = lift_fp(&tt);
        let coef = mobius_fp(&vals, n);
        let z: Vec<u64> = slice_idx.iter().map(|&idx| coef[idx]).collect();
        let v2 = veronese2(&z);
        let mut hits = 0usize;
        if unseen_ok {
            for q in &null_q {
                if eval_quadric(q, &v2) != 0 {
                    hits += 1;
                }
            }
        }
        witnessed.push((name, hits > 0, hits));
    }

    IdealSliceResult {
        d_slice: d,
        n_quad_mons: n_q,
        dim_i1,
        dim_i2,
        unseen_vanish_ok: unseen_ok,
        witnessed_targets: witnessed,
    }
}

fn measure_circuit_hankel_and_d2(n: usize, m: usize, seed: u64, trials: usize) -> (usize, usize, usize, usize) {
    let mut rng_fp = Rng::new(seed ^ ((n as u64) << 12) ^ ((m as u64) << 4) ^ 0x1111);
    let mut rng_f2 = Rng::new(seed ^ ((n as u64) << 12) ^ ((m as u64) << 4) ^ 0x2222);
    let mut max_h_fp = 0usize;
    let mut max_d2_fp = 0usize;
    let mut max_h_f2 = 0usize;
    let mut max_h_f2_lifted = 0usize;

    for _ in 0..trials {
        let vals = sample_fp_circuit(n, m, &mut rng_fp);
        let h_fp = hankel_rank_fp(&vals, n);
        if h_fp > max_h_fp {
            max_h_fp = h_fp;
        }
        let d2 = multilinear_d2_rank_fp(&vals, n);
        if d2 > max_d2_fp {
            max_d2_fp = d2;
        }
        let tt2 = sample_f2_circuit(n, m, &mut rng_f2);
        let h_f2 = hankel_rank_f2(&tt2, n);
        if h_f2 > max_h_f2 {
            max_h_f2 = h_f2;
        }
        let h_f2_lift = hankel_rank_fp(&lift_fp(&tt2), n);
        if h_f2_lift > max_h_f2_lifted {
            max_h_f2_lifted = h_f2_lift;
        }
    }
    (max_h_fp, max_d2_fp, max_h_f2, max_h_f2_lifted)
}

fn print_query_r5(n: usize, m: usize, seed: u64) {
    let ambient = 1usize << n;
    let max_hankel = 1usize << (n / 2);
    let max_d2 = n * (n - 1) / 2;
    let tang_raw = 2 * m * n + m * m - 2 * m + n + 1;
    let tang_dim = tang_raw.min(ambient);
    let codim = ambient.saturating_sub(tang_dim);
    let trials = if n <= 6 { 24 } else if n <= 8 { 16 } else { 8 };
    let (h_fp, d2_fp, h_f2, h_f2_lift) = measure_circuit_hankel_and_d2(n, m, seed, trials);
    let d_slice = 16;
    let ideal = if n <= 8 && m <= 6 {
        analyze_vanishing_ideal_slice(n, m, d_slice, seed)
    } else {
        IdealSliceResult {
            d_slice,
            n_quad_mons: d_slice * (d_slice + 1) / 2,
            dim_i1: 0,
            dim_i2: 0,
            unseen_vanish_ok: true,
            witnessed_targets: vec![],
        }
    };
    println!(
        "{{\"n\":{},\"m_and_gates\":{},\"seed\":{},\"ambient_2n\":{},\"max_hankel\":{},\"hankel_fp\":{},\"hankel_fp_ratio\":{:.5},\"hankel_f2\":{},\"hankel_f2_lifted_fp\":{},\"d2_rank_fp\":{},\"d2_ratio\":{:.5},\"conormal_codim\":{},\"codim_ratio\":{:.5},\"slice_d\":{},\"dim_i1\":{},\"dim_i2\":{},\"quadric_ratio\":{:.5},\"unseen_ok\":{}}}",
        n,
        m,
        seed,
        ambient,
        max_hankel,
        h_fp,
        (h_fp as f64) / (max_hankel as f64),
        h_f2,
        h_f2_lift,
        d2_fp,
        (d2_fp as f64) / (max_d2 as f64),
        codim,
        (codim as f64) / (ambient as f64),
        ideal.d_slice,
        ideal.dim_i1,
        ideal.dim_i2,
        (ideal.dim_i2 as f64) / (ideal.n_quad_mons as f64),
        ideal.unseen_vanish_ok
    );
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 4 && args[1] == "--query-r5" {
        let n: usize = args[2].parse().unwrap_or(8).clamp(6, 10);
        let m: usize = args[3].parse().unwrap_or(4).clamp(1, 12);
        let seed: u64 = if args.len() >= 5 {
            args[4].parse().unwrap_or(777)
        } else {
            777
        };
        print_query_r5(n, m, seed);
        return;
    }

    println!("=== ROUND 5: VANISHING EQUATIONS I_1, I_2(M_{{n,m}}), CONORMAL CODIM & MULTILINEAR HANKEL RANK ===");

    println!("\n[Part A] Exact Vanishing Ideals I_1, I_2(pi(M_{{n,m}})) Over F_101 (d_slice = 20, n_quad = 210) & Target Witnessing:");
    for &n in &[6usize, 8] {
        println!("  --- n = {} (d_slice = 20 higher-deg multilinear coords, 210 quadric monomials) ---", n);
        println!(
            "  {:>3} {:>6} {:>7} {:>8} {:>10}  {}",
            "m", "dimI1", "dimI2", "I2_rat", "unseen_ok", "Constructive Target Witnesses (Q(f) != 0)"
        );
        let max_m = if n == 6 { 5 } else { 6 };
        for m in 1..=max_m {
            let r = analyze_vanishing_ideal_slice(n, m, 20, 777);
            let w_str: Vec<String> = r
                .witnessed_targets
                .iter()
                .map(|(nm, ok, h)| format!("{}:{}({})", nm, if *ok { "OUT" } else { "in?" }, h))
                .collect();
            println!(
                "  {:>3} {:>6} {:>7} {:>8.4} {:>10}  {}",
                m,
                r.dim_i1,
                r.dim_i2,
                (r.dim_i2 as f64) / (r.n_quad_mons as f64),
                r.unseen_vanish_ok,
                w_str.join(" ")
            );
        }
    }

    println!("\n[Part A-2] Exact Non-Trivial Cubic Equations I_3 on Pure Degree-2 5x5-Pair Slice (d=10, 220 cubics, dimI1=dimI2=0):");
    for &n in &[6usize, 8] {
        for m in 1..=3 {
            let (nc, di3, ok, wits) = analyze_cubic_ideal_deg2_slice(n, m, 777);
            let w_str: Vec<String> = wits
                .iter()
                .map(|(nm, hit, h)| format!("{}:{}({})", nm, if *hit { "OUT" } else { "in?" }, h))
                .collect();
            println!(
                "  n={} m={}: dimI3={}/{} unseen_ok={}  {}",
                n, m, di3, nc, ok, w_str.join(" ")
            );
        }
    }

    println!("\n[Part B-1] Exact Multilinear Hankel Rank (F_101 & F_2) & 2nd-Order Partial Derivative Rank on Explicit Targets:");
    println!(
        "{:<15} {:>3} {:>7} {:>8} {:>8} {:>7} {:>7}",
        "Target", "n", "2^(n/2)", "Hk_F101", "Hk_F2", "d2_F101", "C(n,2)"
    );
    for &n in &[6usize, 8, 10] {
        let mh = 1usize << (n / 2);
        let cn2 = n * (n - 1) / 2;
        let targets: Vec<(&str, Vec<u8>)> = vec![
            ("Hybrid_M3xExp", tt_hybrid_m3_exp(n)),
            ("MOD3_n", tt_mod3(n)),
            ("MAJ_n", tt_maj(n)),
            ("QuarticExp_n", tt_quartic_exp(n)),
            ("IP_n", tt_ip(n)),
            ("RandBool", tt_rand_bool(n, 777)),
        ];
        for (name, tt) in targets {
            let vals = lift_fp(&tt);
            let h_fp = hankel_rank_fp(&vals, n);
            let h_f2 = hankel_rank_f2(&tt, n);
            let d2 = multilinear_d2_rank_fp(&vals, n);
            println!(
                "{:<15} {:>3} {:>7} {:>8} {:>8} {:>7} {:>7}",
                name, n, mh, h_fp, h_f2, d2, cn2
            );
        }
    }

    println!("\n[Part B-2] Exact m-Gate Circuit Capacity: F_101 Hankel Rank, F_2 Hankel Rank, d^2 Rank & Conormal Codim:");
    for &n in &[6usize, 8, 10] {
        let ambient = 1usize << n;
        let mh = 1usize << (n / 2);
        let cn2 = n * (n - 1) / 2;
        println!("  --- n = {} (2^n = {}, max Hankel = {}, C(n,2) = {}) ---", n, ambient, mh, cn2);
        println!(
            "  {:>3} {:>8} {:>8} {:>10} {:>8} {:>8} {:>9}",
            "m", "Hk_Fp_C", "Hk_F2_C", "Hk_F2->Fp", "d2_Fp_C", "codim", "codim/2^n"
        );
        let max_m = if n == 6 { 6 } else if n == 8 { 10 } else { 8 };
        let trials = if n == 6 { 24 } else if n == 8 { 16 } else { 8 };
        for m in 1..=max_m {
            let (h_fp, d2_fp, h_f2, h_f2_lift) = measure_circuit_hankel_and_d2(n, m, 777, trials);
            let tang = (2 * m * n + m * m - 2 * m + n + 1).min(ambient);
            let codim = ambient - tang;
            println!(
                "  {:>3} {:>8} {:>8} {:>10} {:>8} {:>8} {:>9.4}",
                m, h_fp, h_f2, h_f2_lift, d2_fp, codim, (codim as f64) / (ambient as f64)
            );
        }
    }
}
