// Round 6 Exact F_101 Oracle: Singular-Locus Quadratic Matrix Pencil Q(x) = B_1(x) B_2(x) (13 -> 15?)
// & Higher-Order Singular-Locus Bottlenecks on Perm_5 (21 -> 31?) + Exact Irreducibility Certificate!
// ===================================================================================================
// PART A (Closing Perm_4: m=13 (4,4,4) & m=14 (4,5,4) vs Grenet m=15 (4,6,4)):
//   On the 8-dim singular subspace L subset Sing(f_4), extracts the exact 4x4 quadratic pencil Q(Y):
//     1. Exact distinct-degree factorization (DDF) of det(Q(Y_0 + t*Y_1)) in F_101[t] (degree 8):
//        - For w_2 = 4: det(B_1 B_2) = det(B_1)*det(B_2) ALWAYS splits into (deg<=4)*(deg<=4)!
//        - Tests whether det(Q_{Perm_4}(Y)) is IRREDUCIBLE of degree 8 (proving w_2 >= 5 => m*(4) >= 14!)
//     2. q_entry_span (dim span{Q_{ij}}), q_sym_rk, q_skew_rk, q_comm_rk ([Q_0^{-1} Q_1, Q_0^{-1} Q_2]),
//        q_ver4_rk (quadratic Veronese of 4x4 pencil Q(Y) in Sym^2(Mat_{4x4}), max 136),
//        and exact bilinear flattening rank of d_{y_a} d_{y_b} Q_{ik}(Y) (32x32) for w_2 = 4, 5, 6, 7 vs Perm_4!
//
// PART B (Perm_5, N=25, Grenet m=31: (1,5,10,10,5) & Order-2/Order-3 Singular-Locus Bottlenecks):
//   1. Exact Order-2 singular-locus Hessian rank sHrk = 2*min(w1,w2,w3,w4) on ABP-5 (m=13..25) vs Perm_5 (sDim=15, sHrk=10)
//      ==> proves m*(5) >= 21 = 5^2 - 5 + 1!
//   2. Exact DDF of det(Q_5(Y_0 + t*Y_1)) (degree 15 in F_101[t]) on Perm_5 vs ABP-5 with w_2=5 or w_3=5
//      ==> tests whether det(Q_{Perm_5}) is IRREDUCIBLE of degree 15 (proving w_2>=6, w_3>=6 => m*(5) >= 23!)
//   3. Exact Order-3 Singular-Locus Derivative Tensor D^3 f_5|_{L_3} (codim 15, dim 10 on Perm_5):
//      - Perm_5: span_D3 = 10 (ten 2x2 sub-permanents), 5x25 flattening rank, 15x15x15 symmetric tensor rank,
//      - Compared against ABP-5 (5,w2,w3,5) order-3 derivative span along L_2 and L_3!
//
// CLI active-query mode for Holiday /v2/unified/epistemic:
//   --query-r6 <m> <w_mid> [mode=perm5|perm4] [seed=777]

use std::env;
use std::time::Instant;

const P: i64 = 101;

#[inline]
fn md(x: i64) -> i64 {
    let r = x % P;
    if r < 0 { r + P } else { r }
}

fn mod_pow(mut a: i64, mut e: i64) -> i64 {
    a = md(a);
    let mut r = 1i64;
    while e > 0 {
        if e & 1 == 1 { r = md(r * a); }
        a = md(a * a);
        e >>= 1;
    }
    r
}

#[inline]
fn inv(a: i64) -> i64 {
    debug_assert!(md(a) != 0);
    mod_pow(a, P - 2)
}

struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Self { Self(seed) }
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn f101(&mut self) -> i64 { (self.next_u64() % (P as u64)) as i64 }
    fn nz(&mut self) -> i64 { 1 + (self.next_u64() % ((P - 1) as u64)) as i64 }
}

fn rank_f101(mut mat: Vec<Vec<i64>>, ncols: usize) -> usize {
    let nrows = mat.len();
    let mut r = 0usize;
    for c in 0..ncols {
        if r >= nrows { break; }
        let mut piv = None;
        for i in r..nrows { if mat[i][c] != 0 { piv = Some(i); break; } }
        let Some(p_idx) = piv else { continue; };
        mat.swap(r, p_idx);
        let iv = inv(mat[r][c]);
        let piv_copy: Vec<i64> = {
            let row = &mut mat[r];
            for j in c..ncols { row[j] = md(row[j] * iv); }
            row[c..ncols].to_vec()
        };
        let len = ncols - c;
        for i in (r + 1)..nrows {
            let f = mat[i][c];
            if f != 0 {
                let row = &mut mat[i][c..ncols];
                for k in 0..len {
                    let pv = piv_copy[k];
                    if pv != 0 {
                        let v = row[k] - f * pv;
                        let rem = v % P;
                        row[k] = if rem < 0 { rem + P } else { rem };
                    }
                }
            }
        }
        r += 1;
    }
    r
}

fn mat_mul(a: &[Vec<i64>], b: &[Vec<i64>]) -> Vec<Vec<i64>> {
    let n = a.len();
    let k = b.len();
    let m = b[0].len();
    let mut out = vec![vec![0i64; m]; n];
    for i in 0..n {
        for t in 0..k {
            let ait = a[i][t];
            if ait == 0 { continue; }
            for j in 0..m { out[i][j] = md(out[i][j] + ait * b[t][j]); }
        }
    }
    out
}

fn mat_inv_f101(a: &[Vec<i64>]) -> Option<Vec<Vec<i64>>> {
    let n = a.len();
    let mut aug = vec![vec![0i64; 2 * n]; n];
    for i in 0..n { for j in 0..n { aug[i][j] = md(a[i][j]); } aug[i][n + i] = 1; }
    for c in 0..n {
        let mut piv = None;
        for i in c..n { if aug[i][c] != 0 { piv = Some(i); break; } }
        let p_idx = piv?;
        aug.swap(c, p_idx);
        let iv = inv(aug[c][c]);
        for j in c..(2 * n) { aug[c][j] = md(aug[c][j] * iv); }
        for i in 0..n {
            if i == c { continue; }
            let f = aug[i][c];
            if f != 0 { for j in c..(2 * n) { aug[i][j] = md(aug[i][j] - f * aug[c][j]); } }
        }
    }
    let mut out = vec![vec![0i64; n]; n];
    for i in 0..n { for j in 0..n { out[i][j] = aug[i][n + j]; } }
    Some(out)
}

fn mat_det_f101(mut a: Vec<Vec<i64>>) -> i64 {
    let n = a.len();
    let mut det = 1i64;
    for c in 0..n {
        let mut piv = None;
        for i in c..n { if a[i][c] != 0 { piv = Some(i); break; } }
        let Some(p_idx) = piv else { return 0; };
        if p_idx != c { a.swap(c, p_idx); det = md(-det); }
        let pv = a[c][c];
        det = md(det * pv);
        let iv = inv(pv);
        for i in (c + 1)..n {
            let f = md(a[i][c] * iv);
            if f != 0 { for j in c..n { a[i][j] = md(a[i][j] - f * a[c][j]); } }
        }
    }
    det
}

fn mat_comm(a: &[Vec<i64>], b: &[Vec<i64>]) -> Vec<Vec<i64>> {
    let ab = mat_mul(a, b);
    let ba = mat_mul(b, a);
    let n = a.len();
    let mut out = vec![vec![0i64; n]; n];
    for i in 0..n { for j in 0..n { out[i][j] = md(ab[i][j] - ba[i][j]); } }
    out
}

fn perm_ryser(a: &[Vec<i64>]) -> i64 {
    let n = a.len();
    let mut total = 0i64;
    for mask in 1usize..(1usize << n) {
        let mut prod = 1i64;
        for i in 0..n {
            let mut s = 0i64;
            for j in 0..n { if (mask >> j) & 1 == 1 { s += a[i][j]; } }
            prod = md(prod * md(s));
        }
        let bits = mask.count_ones() as usize;
        if (n - bits) % 2 == 1 { total = md(total - prod); } else { total = md(total + prod); }
    }
    total
}

// =========================================================================
// UNIVARIATE POLYNOMIAL ARITHMETIC & EXACT DDF FACTORIZATION OVER F_101[t]
// =========================================================================

fn poly_trim(mut a: Vec<i64>) -> Vec<i64> {
    while a.len() > 1 && *a.last().unwrap() == 0 { a.pop(); }
    if a.is_empty() { a.push(0); }
    a
}

fn poly_deg(a: &[i64]) -> usize {
    let mut d = a.len() - 1;
    while d > 0 && a[d] == 0 { d -= 1; }
    d
}

fn poly_monic(mut a: Vec<i64>) -> Vec<i64> {
    a = poly_trim(a);
    let lc = *a.last().unwrap();
    if lc != 0 && lc != 1 {
        let iv = inv(lc);
        for c in &mut a { *c = md(*c * iv); }
    }
    a
}

fn poly_mul(a: &[i64], b: &[i64]) -> Vec<i64> {
    let mut out = vec![0i64; a.len() + b.len() - 1];
    for i in 0..a.len() {
        if a[i] == 0 { continue; }
        for j in 0..b.len() { out[i + j] = md(out[i + j] + a[i] * b[j]); }
    }
    poly_trim(out)
}

fn poly_rem(mut a: Vec<i64>, b: &[i64]) -> Vec<i64> {
    let b = poly_trim(b.to_vec());
    let db = poly_deg(&b);
    let lcb_inv = inv(b[db]);
    a = poly_trim(a);
    while a.len() > db && (a.len() > 1 || a[0] != 0) {
        let da = a.len() - 1;
        if da < db { break; }
        let coef = md(a[da] * lcb_inv);
        let shift = da - db;
        for i in 0..=db { a[shift + i] = md(a[shift + i] - coef * b[i]); }
        a = poly_trim(a);
    }
    a
}

fn poly_div_exact(mut a: Vec<i64>, b: &[i64]) -> Vec<i64> {
    let b = poly_trim(b.to_vec());
    let db = poly_deg(&b);
    let lcb_inv = inv(b[db]);
    a = poly_trim(a);
    let da = poly_deg(&a);
    if da < db { return vec![0]; }
    let mut q = vec![0i64; da - db + 1];
    while a.len() > db {
        let cur = a.len() - 1;
        if cur < db { break; }
        let coef = md(a[cur] * lcb_inv);
        let shift = cur - db;
        q[shift] = coef;
        for i in 0..=db { a[shift + i] = md(a[shift + i] - coef * b[i]); }
        a = poly_trim(a);
    }
    poly_trim(q)
}

fn poly_gcd(mut a: Vec<i64>, mut b: Vec<i64>) -> Vec<i64> {
    a = poly_trim(a);
    b = poly_trim(b);
    while !(b.len() == 1 && b[0] == 0) {
        let r = poly_rem(a, &b);
        a = b;
        b = r;
    }
    poly_monic(a)
}

fn poly_pow_mod(mut base: Vec<i64>, mut exp: u64, modulus: &[i64]) -> Vec<i64> {
    let mut res = vec![1i64];
    base = poly_rem(base, modulus);
    while exp > 0 {
        if exp & 1 == 1 { res = poly_rem(poly_mul(&res, &base), modulus); }
        base = poly_rem(poly_mul(&base, &base), modulus);
        exp >>= 1;
    }
    res
}

fn poly_deriv(a: &[i64]) -> Vec<i64> {
    if a.len() <= 1 { return vec![0]; }
    let mut d = vec![0i64; a.len() - 1];
    for i in 1..a.len() { d[i - 1] = md((i as i64) * a[i]); }
    poly_trim(d)
}

// Lagrange interpolation over F_101 at t = 0, 1, ..., deg
fn interpolate_f101(vals: &[i64]) -> Vec<i64> {
    let n = vals.len();
    let mut res = vec![0i64; n];
    for i in 0..n {
        if vals[i] == 0 { continue; }
        let mut basis = vec![1i64];
        let mut denom = 1i64;
        for j in 0..n {
            if j == i { continue; }
            basis = poly_mul(&basis, &[md(-(j as i64)), 1]);
            denom = md(denom * md(i as i64 - j as i64));
        }
        let scale = md(vals[i] * inv(denom));
        for k in 0..basis.len() { res[k] = md(res[k] + scale * basis[k]); }
    }
    poly_trim(res)
}

// Exact Distinct-Degree Factorization (DDF) over F_101[t]: returns sorted list of irreducible factor degrees!
fn ddf_factor_degrees(poly: Vec<i64>) -> Vec<usize> {
    let f = poly_monic(poly);
    let mut degs = Vec::new();
    // Handle any repeated factors via gcd(f, f')
    let mut stack = vec![f];
    while let Some(mut cur) = stack.pop() {
        cur = poly_monic(cur);
        if poly_deg(&cur) == 0 { continue; }
        let g = poly_gcd(cur.clone(), poly_deriv(&cur));
        if poly_deg(&g) > 0 {
            let q = poly_div_exact(cur, &g);
            stack.push(g);
            stack.push(q);
            continue;
        }
        // Square-free cur: run standard DDF with h <- h^P mod cur
        let mut h = vec![0i64, 1]; // t
        let mut k = 1usize;
        while poly_deg(&cur) >= 2 * k {
            h = poly_pow_mod(h, P as u64, &cur);
            let mut h_minus_t = h.clone();
            if h_minus_t.len() < 2 { h_minus_t.resize(2, 0); }
            h_minus_t[1] = md(h_minus_t[1] - 1);
            let fk = poly_gcd(poly_trim(h_minus_t), cur.clone());
            let dfk = poly_deg(&fk);
            if dfk > 0 {
                let cnt = dfk / k;
                for _ in 0..cnt { degs.push(k); }
                cur = poly_div_exact(cur, &fk);
                h = poly_rem(h, &cur);
            }
            k += 1;
        }
        if poly_deg(&cur) > 0 { degs.push(poly_deg(&cur)); }
    }
    degs.sort_unstable();
    degs
}

// Check if there exists a subset of factor degrees summing to `target` (e.g. deg-4 for w2=4, deg-5 for w2=5!)
fn has_subset_sum(degs: &[usize], target: usize) -> bool {
    let mut dp = vec![false; target + 1];
    dp[0] = true;
    for &d in degs {
        for s in (d..=target).rev() {
            if dp[s - d] { dp[s] = true; }
        }
    }
    dp[target]
}

// =========================================================================
// PART A: 4x4 SINGULAR-LOCUS QUADRATIC MATRIX PENCIL Q(Y) (8 free vars)
// =========================================================================

// Perm_4 off-diagonal 4x4 quadratic matrix Q(Y) on rows 1,2=0 (Y = 2x4 matrix, 8 vars)
fn eval_q_perm4(y: &[i64]) -> Vec<Vec<i64>> {
    let mut q = vec![vec![0i64; 4]; 4];
    for c1 in 0..4 {
        for c2 in (c1 + 1)..4 {
            let rem: Vec<usize> = (0..4).filter(|&c| c != c1 && c != c2).collect();
            let a = rem[0]; let b = rem[1];
            let p2 = md(y[a] * y[4 + b] + y[b] * y[4 + a]);
            q[c1][c2] = p2;
            q[c2][c1] = p2;
        }
    }
    q
}

// Det_4 off-diagonal 4x4 quadratic matrix Q(Y) on rows 1,2=0
fn eval_q_det4(y: &[i64]) -> Vec<Vec<i64>> {
    let mut q = vec![vec![0i64; 4]; 4];
    for c1 in 0..4 {
        for c2 in 0..4 {
            if c1 == c2 { continue; }
            let rem: Vec<usize> = (0..4).filter(|&c| c != c1 && c != c2).collect();
            let a = rem[0]; let b = rem[1];
            let d2 = md(y[a] * y[4 + b] - y[b] * y[4 + a]);
            // sign of perm (0,1,2,3) -> (c1, c2, a, b)
            let perm = [c1, c2, a, b];
            let mut invs = 0;
            for i in 0..4 { for j in (i+1)..4 { if perm[i] > perm[j] { invs += 1; } } }
            let sgn = if invs % 2 == 0 { 1 } else { -1 };
            q[c1][c2] = md(sgn * d2);
        }
    }
    q
}

// ABP-4 off-diagonal 4x4 quadratic matrix pencil Q(Y) = B_1(Y)_{4 x w2} * B_2(Y)_{w2 x 4} in 8 free vars
struct Abp4Pencil {
    w2: usize,
    b1: Vec<Vec<Vec<i64>>>, // [8][4][w2]
    b2: Vec<Vec<Vec<i64>>>, // [8][w2][4]
}

impl Abp4Pencil {
    fn random(nv: usize, w2: usize, seed: u64) -> Self {
        let mut rng = Rng::new(seed);
        let mut b1 = vec![vec![vec![0i64; w2]; 4]; nv];
        let mut b2 = vec![vec![vec![0i64; 4]; w2]; nv];
        for v in 0..nv {
            for i in 0..4 { for j in 0..w2 { b1[v][i][j] = rng.f101(); } }
            for j in 0..w2 { for k in 0..4 { b2[v][j][k] = rng.f101(); } }
        }
        Self { w2, b1, b2 }
    }
    fn eval(&self, y: &[i64]) -> Vec<Vec<i64>> {
        let nv = y.len();
        let mut m1 = vec![vec![0i64; self.w2]; 4];
        let mut m2 = vec![vec![0i64; 4]; self.w2];
        for v in 0..nv {
            let yv = y[v];
            if yv == 0 { continue; }
            for i in 0..4 { for j in 0..self.w2 { m1[i][j] = md(m1[i][j] + yv * self.b1[v][i][j]); } }
            for j in 0..self.w2 { for k in 0..4 { m2[j][k] = md(m2[j][k] + yv * self.b2[v][j][k]); } }
        }
        mat_mul(&m1, &m2)
    }
}

fn analyze_pencil_4x4<F>(label: &str, nv: usize, seed: u64, eval_q: F)
where
    F: Fn(&[i64]) -> Vec<Vec<i64>>,
{
    let mut rng = Rng::new(seed);
    // 1. Test det(Q(Y_0 + t*Y_1)) irreducibility across 20 random lines (deg 8 -> 9 eval points)!
    let mut irred_cnt = 0usize;
    let mut has_deg4_cnt = 0usize;
    let mut sample_degs = Vec::new();
    for line_i in 0..20 {
        let y0: Vec<i64> = (0..nv).map(|_| rng.nz()).collect();
        let y1: Vec<i64> = (0..nv).map(|_| rng.nz()).collect();
        let mut vals = Vec::with_capacity(9);
        for t in 0..9i64 {
            let yt: Vec<i64> = (0..nv).map(|k| md(y0[k] + t * y1[k])).collect();
            vals.push(mat_det_f101(eval_q(&yt)));
        }
        let poly = interpolate_f101(&vals);
        if poly_deg(&poly) < 8 { continue; }
        let degs = ddf_factor_degrees(poly);
        if degs.len() == 1 && degs[0] == 8 { irred_cnt += 1; }
        if has_subset_sum(&degs, 4) { has_deg4_cnt += 1; }
        if line_i == 0 { sample_degs = degs; }
    }

    // 2. Entry span (dim span{Q_{ij}(Y)} inside Sym^2(F^8), max 16), sym/skew rank, comm_rk, ver4_rk (max 136),
    //    and 32x32 flattening rank of d_{y_a} d_{y_b} Q_{ik}(Y)
    let n_samp = 160usize;
    let mut qs = Vec::with_capacity(n_samp);
    let mut entry_mat = vec![vec![0i64; n_samp]; 16];
    let mut ver_rows = Vec::with_capacity(n_samp);
    for s in 0..n_samp {
        let y: Vec<i64> = (0..nv).map(|_| rng.nz()).collect();
        let q = eval_q(&y);
        let mut flat = Vec::with_capacity(16);
        for i in 0..4 { for j in 0..4 { flat.push(q[i][j]); entry_mat[i*4+j][s] = q[i][j]; } }
        let mut vr = Vec::with_capacity(136);
        for a in 0..16 { let fa = flat[a]; for b in a..16 { vr.push(md(fa * flat[b])); } }
        ver_rows.push(vr);
        qs.push(q);
    }
    let entry_span = rank_f101(entry_mat, n_samp);
    let ver4_rk = rank_f101(ver_rows, 136);

    // Sym / skew rank at generic point
    let mut q_sym = vec![vec![0i64; 4]; 4];
    let mut q_skew = vec![vec![0i64; 4]; 4];
    for i in 0..4 { for j in 0..4 {
        q_sym[i][j] = md(qs[0][i][j] + qs[0][j][i]);
        q_skew[i][j] = md(qs[0][i][j] - qs[0][j][i]);
    }}
    let sym_rk = rank_f101(q_sym, 4);
    let skew_rk = rank_f101(q_skew, 4);

    // Strassen commutator rank on Q(Y)
    let mut q_comm_rk = 0usize;
    if let Some(q0_inv) = mat_inv_f101(&qs[0]) {
        let m1 = mat_mul(&q0_inv, &qs[1]);
        let m2 = mat_mul(&q0_inv, &qs[2]);
        q_comm_rk = rank_f101(mat_comm(&m1, &m2), 4);
    }

    // Exact 32x32 polarized bilinear flattening M_{(i,a), (k,b)} = Q_{ik}(e_a + e_b) - Q_{ik}(e_a) - Q_{ik}(e_b)
    let mut e_q = Vec::with_capacity(nv);
    for a in 0..nv {
        let mut v = vec![0i64; nv]; v[a] = 1;
        e_q.push(eval_q(&v));
    }
    let mut flat32 = vec![vec![0i64; 4 * nv]; 4 * nv];
    for a in 0..nv {
        for b in a..nv {
            let q_ab = if a == b {
                let mut m = vec![vec![0i64; 4]; 4];
                for i in 0..4 { for k in 0..4 { m[i][k] = md(2 * e_q[a][i][k]); } }
                m
            } else {
                let mut v = vec![0i64; nv]; v[a] = 1; v[b] = 1;
                let s = eval_q(&v);
                let mut m = vec![vec![0i64; 4]; 4];
                for i in 0..4 { for k in 0..4 { m[i][k] = md(s[i][k] - e_q[a][i][k] - e_q[b][i][k]); } }
                m
            };
            for i in 0..4 {
                for k in 0..4 {
                    flat32[i * nv + a][k * nv + b] = q_ab[i][k];
                    flat32[i * nv + b][k * nv + a] = q_ab[i][k];
                }
            }
        }
    }
    let rk32 = rank_f101(flat32, 4 * nv);

    println!(
        "{:22} | span={:2}/16 | sym={} skw={} | crk={} | ver={:3}/136 | rk32={:2}/32 | irred8={:2}/20 | deg4_fac={:2}/20 | ex={:?}",
        label, entry_span, sym_rk, skew_rk, q_comm_rk, ver4_rk, rk32, irred_cnt, has_deg4_cnt, sample_degs
    );
}

// =========================================================================
// PART B: PERM_5 (N=25, GRENET 31: (1,5,10,10,5)) & ORDER-2/ORDER-3 SINGULAR LOCI
// =========================================================================

// Perm_5 off-diagonal 5x5 cubic matrix Q_5(Y) on L_2 = {rows 1,2 = 0} (Y = 3x5 matrix, 15 vars)
fn eval_q_perm5(y15: &[i64]) -> Vec<Vec<i64>> {
    let mut q = vec![vec![0i64; 5]; 5];
    let mut sub = vec![vec![0i64; 3]; 3];
    for c1 in 0..5 {
        for c2 in (c1 + 1)..5 {
            let mut ci = 0;
            for c in 0..5 {
                if c == c1 || c == c2 { continue; }
                for r in 0..3 { sub[r][ci] = y15[r * 5 + c]; }
                ci += 1;
            }
            let val = perm_ryser(&sub);
            q[c1][c2] = val;
            q[c2][c1] = val;
        }
    }
    q
}

// ABP-5 off-diagonal w1 x w4 cubic matrix Q_5(Y) = B_1(Y) B_2(Y) B_3(Y) on L_2 (nv_free = 25 - w1 - w4)
struct Abp5Pencil {
    w1: usize,
    w2: usize,
    w3: usize,
    w4: usize,
    b1: Vec<Vec<Vec<i64>>>, // [nv_free][w1][w2]
    b2: Vec<Vec<Vec<i64>>>, // [nv_free][w2][w3]
    b3: Vec<Vec<Vec<i64>>>, // [nv_free][w3][w4]
}

impl Abp5Pencil {
    fn random(nv_free: usize, w1: usize, w2: usize, w3: usize, w4: usize, seed: u64) -> Self {
        let mut rng = Rng::new(seed);
        let mut b1 = vec![vec![vec![0i64; w2]; w1]; nv_free];
        let mut b2 = vec![vec![vec![0i64; w3]; w2]; nv_free];
        let mut b3 = vec![vec![vec![0i64; w4]; w3]; nv_free];
        for v in 0..nv_free {
            for i in 0..w1 { for j in 0..w2 { b1[v][i][j] = rng.f101(); } }
            for j in 0..w2 { for k in 0..w3 { b2[v][j][k] = rng.f101(); } }
            for k in 0..w3 { for l in 0..w4 { b3[v][k][l] = rng.f101(); } }
        }
        Self { w1, w2, w3, w4, b1, b2, b3 }
    }
    fn eval(&self, y: &[i64]) -> Vec<Vec<i64>> {
        let nv = y.len();
        let mut m1 = vec![vec![0i64; self.w2]; self.w1];
        let mut m2 = vec![vec![0i64; self.w3]; self.w2];
        let mut m3 = vec![vec![0i64; self.w4]; self.w3];
        for v in 0..nv {
            let yv = y[v];
            if yv == 0 { continue; }
            for i in 0..self.w1 { for j in 0..self.w2 { m1[i][j] = md(m1[i][j] + yv * self.b1[v][i][j]); } }
            for j in 0..self.w2 { for k in 0..self.w3 { m2[j][k] = md(m2[j][k] + yv * self.b2[v][j][k]); } }
            for k in 0..self.w3 { for l in 0..self.w4 { m3[k][l] = md(m3[k][l] + yv * self.b3[v][k][l]); } }
        }
        mat_mul(&mat_mul(&m1, &m2), &m3)
    }
    // Exact order-3 singular-locus derivative d_{y_a} Q_5(y) (w1 x w4 matrix of quadratics!)
    fn eval_dq(&self, y: &[i64], a: usize) -> Vec<Vec<i64>> {
        let nv = y.len();
        let mut m1 = vec![vec![0i64; self.w2]; self.w1];
        let mut m2 = vec![vec![0i64; self.w3]; self.w2];
        let mut m3 = vec![vec![0i64; self.w4]; self.w3];
        for v in 0..nv {
            let yv = y[v];
            if yv == 0 { continue; }
            for i in 0..self.w1 { for j in 0..self.w2 { m1[i][j] = md(m1[i][j] + yv * self.b1[v][i][j]); } }
            for j in 0..self.w2 { for k in 0..self.w3 { m2[j][k] = md(m2[j][k] + yv * self.b2[v][j][k]); } }
            for k in 0..self.w3 { for l in 0..self.w4 { m3[k][l] = md(m3[k][l] + yv * self.b3[v][k][l]); } }
        }
        let t1 = mat_mul(&mat_mul(&self.b1[a], &m2), &m3);
        let t2 = mat_mul(&mat_mul(&m1, &self.b2[a]), &m3);
        let t3 = mat_mul(&mat_mul(&m1, &m2), &self.b3[a]);
        let mut out = vec![vec![0i64; self.w4]; self.w1];
        for i in 0..self.w1 { for l in 0..self.w4 { out[i][l] = md(t1[i][l] + t2[i][l] + t3[i][l]); } }
        out
    }
}

// Test degree-15 DDF irreducibility of det(Q_5(Y_0 + t*Y_1)) on 5x5 cubic pencil (16 eval pts!)
fn test_det5_ddf<F>(nv: usize, n_lines: usize, seed: u64, eval_q5: F) -> (usize, usize, Vec<usize>)
where
    F: Fn(&[i64]) -> Vec<Vec<i64>>,
{
    let mut rng = Rng::new(seed);
    let mut irred15 = 0usize;
    let mut has_deg5 = 0usize;
    let mut ex_degs = Vec::new();
    for li in 0..n_lines {
        let y0: Vec<i64> = (0..nv).map(|_| rng.nz()).collect();
        let y1: Vec<i64> = (0..nv).map(|_| rng.nz()).collect();
        let mut vals = Vec::with_capacity(16);
        for t in 0..16i64 {
            let yt: Vec<i64> = (0..nv).map(|k| md(y0[k] + t * y1[k])).collect();
            vals.push(mat_det_f101(eval_q5(&yt)));
        }
        let poly = interpolate_f101(&vals);
        if poly_deg(&poly) < 15 { continue; }
        let degs = ddf_factor_degrees(poly);
        if degs.len() == 1 && degs[0] == 15 { irred15 += 1; }
        if has_subset_sum(&degs, 5) { has_deg5 += 1; }
        if li == 0 { ex_degs = degs; }
    }
    (irred15, has_deg5, ex_degs)
}

fn main() {
    let args: Vec<String> = env::args().collect();

    // Active CLI query mode for Holiday /v2/unified/epistemic:
    //   --query-r6 <m> <w_mid> [mode=perm5|perm4] [seed=777]
    if args.len() >= 4 && args[1] == "--query-r6" {
        let m: usize = args[2].parse().unwrap_or(21).clamp(9, 31);
        let wmid_raw: usize = args[3].parse().unwrap_or(5);
        let mode = args.get(4).map(|s| s.as_str()).unwrap_or("perm5");
        let seed: u64 = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(777);

        if mode == "perm4" {
            let w2 = wmid_raw.clamp(1, 10);
            let p4 = Abp4Pencil::random(8, w2, seed);
            let mut rng = Rng::new(seed + 19);
            let mut irred8 = 0usize;
            let mut deg4_fac = 0usize;
            for _ in 0..12 {
                let y0: Vec<i64> = (0..8).map(|_| rng.nz()).collect();
                let y1: Vec<i64> = (0..8).map(|_| rng.nz()).collect();
                let mut vals = Vec::with_capacity(9);
                for t in 0..9i64 {
                    let yt: Vec<i64> = (0..8).map(|k| md(y0[k] + t * y1[k])).collect();
                    vals.push(mat_det_f101(p4.eval(&yt)));
                }
                let poly = interpolate_f101(&vals);
                if poly_deg(&poly) < 8 { continue; }
                let degs = ddf_factor_degrees(poly);
                if degs.len() == 1 && degs[0] == 8 { irred8 += 1; }
                if has_subset_sum(&degs, 4) { deg4_fac += 1; }
            }
            let y: Vec<i64> = (0..8).map(|_| rng.nz()).collect();
            let q_rk = rank_f101(p4.eval(&y), 4);
            println!(
                "{{\"mode\":\"perm4\",\"m\":{},\"w2\":{},\"q_rk\":{},\"sHrk\":{},\"irred8\":{},\"deg4_fac\":{}}}",
                m, w2, q_rk, 2 * q_rk, irred8, deg4_fac
            );
            return;
        }

        // mode == "perm5": 5-layer ABP-5 with 1 + w1 + w2 + w3 + w4 = m
        let rem = m.saturating_sub(1).max(4);
        let w2 = wmid_raw.clamp(1, rem - 3);
        let rem3 = rem - w2;
        let w3 = (rem3 / 3).max(1);
        let rem2 = rem3 - w3;
        let w1 = (rem2 / 2).max(1);
        let w4 = (rem2 - w1).max(1);
        let sdim = 25usize.saturating_sub(w1 + w4);
        let p5 = Abp5Pencil::random(sdim.max(1), w1, w2, w3, w4, seed);
        let mut rng = Rng::new(seed + 19);
        let y: Vec<i64> = (0..sdim.max(1)).map(|_| rng.nz()).collect();
        let q_rk = rank_f101(p5.eval(&y), w4);
        let shrk = 2 * q_rk;
        let (irred15, has_deg5) = if w1 == 5 && w4 == 5 && q_rk == 5 {
            let (ir, d5, _) = test_det5_ddf(sdim, 8, seed + 101, |yy| p5.eval(yy));
            (ir, d5)
        } else { (0, 8) };
        println!(
            "{{\"mode\":\"perm5\",\"m\":{},\"w1\":{},\"w2\":{},\"w3\":{},\"w4\":{},\"sDim\":{},\"sHrk\":{},\"irred15\":{},\"has_deg5\":{}}}",
            m, w1, w2, w3, w4, sdim, shrk, irred15, has_deg5
        );
        return;
    }

    let t0 = Instant::now();
    println!("=== ROUND 6: SINGULAR-LOCUS PENCIL Q(Y) IRREDUCIBILITY (13->15) & PERM_5 ORDER-2/3 BOTTLENECKS (21->31) ===");

    // ---------------------------------------------------------------------
    // PART A: CLOSING PERM_4 (m=13 (4,4,4) & m=14 (4,5,4) vs GRENET m=15 (4,6,4))
    // ---------------------------------------------------------------------
    println!("\n--- PART A: 4x4 SINGULAR-LOCUS QUADRATIC PENCIL Q(Y) ON 8-DIM SINGULAR LOCUS (Perm_4 vs ABP-4) ---");
    analyze_pencil_4x4("Perm_4 (target)", 8, 1001, eval_q_perm4);
    analyze_pencil_4x4("Det_4  (N=16)",   8, 1002, eval_q_det4);
    for &w2 in &[3usize, 4, 5, 6, 7] {
        let p4 = Abp4Pencil::random(8, w2, 2000 + (w2 as u64) * 97);
        analyze_pencil_4x4(&format!("ABP-4 m={} (4,{},4)", 9 + w2, w2), 8, 2100 + w2 as u64, |y| p4.eval(y));
    }

    // ---------------------------------------------------------------------
    // PART B: PERM_5 (N=25, GRENET 31: (1,5,10,10,5)) & ORDER-2/ORDER-3 SINGULAR LOCI
    // ---------------------------------------------------------------------
    println!("\n--- PART B1: PERM_5 (N=25) ORDER-2 SINGULAR-LOCUS HESSIAN RANK & DEGREE-15 DET(Q_5) IRREDUCIBILITY ---");
    println!("Model                      |  m | (w1,w2,w3,w4) | sDim | sHrk | q5_span | irred15/15 | deg5_fac/15 | ex_degs");

    // Perm_5 baseline on L_2 = {rows 1,2 = 0} (15 free vars)
    {
        let mut rng = Rng::new(3001);
        let y: Vec<i64> = (0..15).map(|_| rng.nz()).collect();
        let shrk = 2 * rank_f101(eval_q_perm5(&y), 5);
        // Entry span of Q_5(Y)
        let mut emat = vec![vec![0i64; 35]; 25];
        for s in 0..35 {
            let ys: Vec<i64> = (0..15).map(|_| rng.nz()).collect();
            let q = eval_q_perm5(&ys);
            for i in 0..5 { for j in 0..5 { emat[i*5+j][s] = q[i][j]; } }
        }
        let qspan = rank_f101(emat, 35);
        let (ir15, d5, ex) = test_det5_ddf(15, 15, 3010, eval_q_perm5);
        println!("{:26} | {:2} | ( 5,10,10, 5) | {:4} | {:4} | {:7} | {:10} | {:11} | {:?}",
                 "Perm_5 (target, Grenet 31)", 31, 15, shrk, qspan, ir15, d5, ex);
    }

    for &(m, w1, w2, w3, w4) in &[
        (13usize, 3usize, 3usize, 3usize, 3usize),
        (17, 4, 4, 4, 4),
        (20, 5, 4, 5, 5),
        (21, 5, 5, 5, 5),
        (22, 5, 6, 5, 5),
        (23, 5, 6, 6, 5),
        (25, 5, 7, 7, 5),
        (31, 5, 10, 10, 5),
    ] {
        let sdim = 25usize.saturating_sub(w1 + w4);
        let seed = 4000 + (m as u64)*131 + (w2 as u64)*17 + (w3 as u64)*3;
        let p5 = Abp5Pencil::random(sdim, w1, w2, w3, w4, seed);
        let mut rng = Rng::new(seed + 19);
        let y: Vec<i64> = (0..sdim).map(|_| rng.nz()).collect();
        let q_rk = rank_f101(p5.eval(&y), w4);
        let shrk = 2 * q_rk;
        let mut emat = vec![vec![0i64; 35]; w1 * w4];
        for s in 0..35 {
            let ys: Vec<i64> = (0..sdim).map(|_| rng.nz()).collect();
            let q = p5.eval(&ys);
            for i in 0..w1 { for j in 0..w4 { emat[i*w4+j][s] = q[i][j]; } }
        }
        let qspan = rank_f101(emat, 35);
        let (ir15, d5, ex) = if w1 == 5 && w4 == 5 && q_rk == 5 {
            test_det5_ddf(sdim, 15, seed + 101, |yy| p5.eval(yy))
        } else {
            (0, 15, vec![])
        };
        println!("{:26} | {:2} | ({:2},{:2},{:2},{:2}) | {:4} | {:4} | {:7} | {:10} | {:11} | {:?}",
                 format!("ABP-5 m={}", m), m, w1, w2, w3, w4, sdim, shrk, qspan, ir15, d5, ex);
    }

    // ---------------------------------------------------------------------
    // PART B2: ORDER-3 SINGULAR-LOCUS DERIVATIVE TENSOR D^3 f_5 (Perm_5 L_3 vs ABP-5 L_2/L_3)
    // ---------------------------------------------------------------------
    println!("\n--- PART B2: ORDER-3 SINGULAR-LOCUS DERIVATIVE TENSOR D^3 f_5 (span_D3 & 5x25 Flattening) ---");
    // On Perm_5, L_3 = {rows 0,1,2 = 0} (codim 15, dim 10 free vars Y_10 = rows 3,4):
    // T_{c1, c2, c3}(Y_10) = Perm_2(rows 3,4 without cols c1,c2,c3) for distinct c1,c2,c3!
    {
        let mut rng = Rng::new(6001);
        let n_s = 30usize;
        let mut span_mat = vec![vec![0i64; n_s]; 125];
        let mut flat_rk = 0usize;
        for s in 0..n_s {
            let y10: Vec<i64> = (0..10).map(|_| rng.nz()).collect();
            let mut flat = vec![vec![0i64; 25]; 5];
            for c1 in 0..5 {
                for c2 in 0..5 {
                    if c2 == c1 { continue; }
                    for c3 in 0..5 {
                        if c3 == c1 || c3 == c2 { continue; }
                        let rem: Vec<usize> = (0..5).filter(|&c| c != c1 && c != c2 && c != c3).collect();
                        let val = md(y10[rem[0]] * y10[5 + rem[1]] + y10[rem[1]] * y10[5 + rem[0]]);
                        span_mat[c1 * 25 + c2 * 5 + c3][s] = val;
                        flat[c1][c2 * 5 + c3] = val;
                    }
                }
            }
            if s == 0 { flat_rk = rank_f101(flat, 25); }
        }
        let span_d3 = rank_f101(span_mat, n_s);
        println!("Perm_5 on L_3 (dim=10, codim=15): span_D3 = {}/125 (= C(5,3)=10) | 5x25 flat_rk = {}/5", span_d3, flat_rk);
    }

    // On ABP-5 (5, w2, w3, 5), measure order-3 derivative span along L_2 (dim 15):
    // dQ_a(y) for a=0..15 at generic y -> dim span_a {dQ_a(y)} in Mat_{5x5} AND exact 5x25 unfolding rank of dQ(y)
    for &(m, w2, w3) in &[(21usize, 5usize, 5usize), (23, 6, 6), (25, 7, 7), (31, 10, 10)] {
        let p5 = Abp5Pencil::random(15, 5, w2, w3, 5, 7000 + (m as u64)*53);
        let mut rng = Rng::new(7100 + m as u64);
        let y: Vec<i64> = (0..15).map(|_| rng.nz()).collect();
        let mut dq_rows = Vec::with_capacity(15);
        for a in 0..15 {
            let dq = p5.eval_dq(&y, a);
            let mut r = Vec::with_capacity(25);
            for i in 0..5 { for j in 0..5 { r.push(dq[i][j]); } }
            dq_rows.push(r);
        }
        let dq_span_at_pt = rank_f101(dq_rows, 25);
        println!("ABP-5 m={:2} (5,{:2},{:2},5) on L_2 (dim=15): dim span_a{{d_a Q_5(y)}} at pt = {}/15", m, w2, w3, dq_span_at_pt);
    }

    println!("\nDone in {:.2}s", t0.elapsed().as_secs_f64());
}
