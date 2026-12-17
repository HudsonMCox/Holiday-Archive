// Exact F_101 General (Non-Nilpotent-3) Det_m Linear Slices & Corank-2 Quartic Jets Oracle
// Tests whether the non-flattening Strassen Hessian Commutator rank drop (Det_4: 14 < 16 = Perm_4)
// and Stabilizer Orbit-Dimension separation persist across:
//   PART 1: EXACT FULL-POLYNOMIAL Jacobi Hessian Strassen Commutator rank & Lie commutator algebra
//           on Perm_n vs Det_n vs Grenet 7x7 (z^4 Perm_3) vs GENERAL (non-nilpotent!) m x m Det_m
//           linear slices (m = 4..20) — ZERO jet truncation!
//   PART 2: EXACT CORANK-2 QUARTIC JETS J_4^{(k=2)}(x) = det(B_{2 x (m-2)}(x) * C_{(m-2) x 2}(x))
//           (general Cauchy-Binet stratum, NO nilpotency!) compared head-to-head against
//           Perm_4 (N=16) and Perm_5 (N=20) on (h2, beta03, beta13, stab_dim, orbit_dim, hess_rk, comm_rk).
//   CLI query mode: `--query-corank2 <m> <slice_rank> [n_vars=20] [seed=777]` for Holiday closed-loop epistemic!

use std::collections::HashMap;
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
        for i in r..nrows {
            if mat[i][c] != 0 { piv = Some(i); break; }
        }
        let Some(p_idx) = piv else { continue; };
        mat.swap(r, p_idx);
        let iv = inv(mat[r][c]);
        for j in c..ncols { mat[r][j] = md(mat[r][j] * iv); }
        for i in (r + 1)..nrows {
            let f = mat[i][c];
            if f != 0 {
                for j in c..ncols {
                    mat[i][j] = md(mat[i][j] - f * mat[r][j]);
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
    for i in 0..n {
        for j in 0..n { aug[i][j] = md(a[i][j]); }
        aug[i][n + i] = 1;
    }
    for c in 0..n {
        let mut piv = None;
        for i in c..n {
            if aug[i][c] != 0 { piv = Some(i); break; }
        }
        let p_idx = piv?;
        aug.swap(c, p_idx);
        let iv = inv(aug[c][c]);
        for j in c..(2 * n) { aug[c][j] = md(aug[c][j] * iv); }
        for i in 0..n {
            if i == c { continue; }
            let f = aug[i][c];
            if f != 0 {
                for j in c..(2 * n) {
                    aug[i][j] = md(aug[i][j] - f * aug[c][j]);
                }
            }
        }
    }
    let mut out = vec![vec![0i64; n]; n];
    for i in 0..n {
        for j in 0..n { out[i][j] = aug[i][n + j]; }
    }
    Some(out)
}

fn mat_det_f101(mut a: Vec<Vec<i64>>) -> i64 {
    let n = a.len();
    let mut det = 1i64;
    for c in 0..n {
        let mut piv = None;
        for i in c..n {
            if a[i][c] != 0 { piv = Some(i); break; }
        }
        let Some(p_idx) = piv else { return 0; };
        if p_idx != c {
            a.swap(c, p_idx);
            det = md(-det);
        }
        let pv = a[c][c];
        det = md(det * pv);
        let iv = inv(pv);
        for i in (c + 1)..n {
            let f = md(a[i][c] * iv);
            if f != 0 {
                for j in c..n { a[i][j] = md(a[i][j] - f * a[c][j]); }
            }
        }
    }
    det
}

fn mat_comm(a: &[Vec<i64>], b: &[Vec<i64>]) -> Vec<Vec<i64>> {
    let ab = mat_mul(a, b);
    let ba = mat_mul(b, a);
    let n = a.len();
    let mut out = vec![vec![0i64; n]; n];
    for i in 0..n {
        for j in 0..n { out[i][j] = md(ab[i][j] - ba[i][j]); }
    }
    out
}

// =========================================================================
// PART 1: EXACT FULL-POLYNOMIAL HESSIANS & STRASSEN COMMUTATORS OVER F_101
// =========================================================================

// Exact permanent of n x n matrix via Ryser's formula (fast for n <= 6)
fn perm_ryser(a: &[Vec<i64>]) -> i64 {
    let n = a.len();
    let mut total = 0i64;
    for mask in 1usize..(1usize << n) {
        let mut prod = 1i64;
        for i in 0..n {
            let mut s = 0i64;
            for j in 0..n {
                if (mask >> j) & 1 == 1 { s += a[i][j]; }
            }
            prod = md(prod * md(s));
        }
        let bits = mask.count_ones() as usize;
        if (n - bits) % 2 == 1 { total = md(total - prod); } else { total = md(total + prod); }
    }
    total
}

// Exact Hessian of Perm_n(X) (N = n^2 variables x_{r,c}) at point X:
// d^2 Perm_n / (dx_{r1,c1} dx_{r2,c2}) = 0 if r1==r2 or c1==c2, else Perm_{n-2}(X without r1,r2 and c1,c2)!
fn hessian_perm_n(x_flat: &[i64], n: usize) -> Vec<Vec<i64>> {
    let nv = n * n;
    let mut h = vec![vec![0i64; nv]; nv];
    let mut sub = vec![vec![0i64; n - 2]; n - 2];
    for r1 in 0..n {
        for c1 in 0..n {
            let idx1 = r1 * n + c1;
            for r2 in 0..n {
                if r2 == r1 { continue; }
                for c2 in 0..n {
                    if c2 == c1 { continue; }
                    let idx2 = r2 * n + c2;
                    if idx2 < idx1 { continue; }
                    let mut ri = 0;
                    for r in 0..n {
                        if r == r1 || r == r2 { continue; }
                        let mut ci = 0;
                        for c in 0..n {
                            if c == c1 || c == c2 { continue; }
                            sub[ri][ci] = x_flat[r * n + c];
                            ci += 1;
                        }
                        ri += 1;
                    }
                    let val = if n == 2 { 1 } else { perm_ryser(&sub) };
                    h[idx1][idx2] = val;
                    h[idx2][idx1] = val;
                }
            }
        }
    }
    h
}

// Exact Hessian of padded z^p * Perm_n(X) in N = n^2 + 1 variables (last var = z)
fn hessian_padded_perm_n(x_z: &[i64], n: usize, pad_p: usize) -> Vec<Vec<i64>> {
    let n2 = n * n;
    let nv = n2 + 1;
    let z = x_z[n2];
    let zp = mod_pow(z, pad_p as i64);
    let zp1 = if pad_p >= 1 { md((pad_p as i64) * mod_pow(z, (pad_p - 1) as i64)) } else { 0 };
    let zp2 = if pad_p >= 2 { md((pad_p as i64) * ((pad_p - 1) as i64) * mod_pow(z, (pad_p - 2) as i64)) } else { 0 };

    let mut xmat = vec![vec![0i64; n]; n];
    for r in 0..n { for c in 0..n { xmat[r][c] = x_z[r * n + c]; } }
    let f_val = perm_ryser(&xmat);

    // First partials dPerm/dx_{r,c}
    let mut grad = vec![0i64; n2];
    let mut sub1 = vec![vec![0i64; n - 1]; n - 1];
    for r1 in 0..n {
        for c1 in 0..n {
            let mut ri = 0;
            for r in 0..n {
                if r == r1 { continue; }
                let mut ci = 0;
                for c in 0..n {
                    if c == c1 { continue; }
                    sub1[ri][ci] = xmat[r][c];
                    ci += 1;
                }
                ri += 1;
            }
            grad[r1 * n + c1] = perm_ryser(&sub1);
        }
    }
    let h_inner = hessian_perm_n(&x_z[0..n2], n);
    let mut h = vec![vec![0i64; nv]; nv];
    for i in 0..n2 {
        for j in 0..n2 { h[i][j] = md(zp * h_inner[i][j]); }
        h[i][n2] = md(zp1 * grad[i]);
        h[n2][i] = h[i][n2];
    }
    h[n2][n2] = md(zp2 * f_val);
    h
}

// Exact Hessian of ANY linear slice f(x) = det(A_0 + sum_{i=0..N-1} x_i A_i) of size m x m
// via Jacobi's exact formula: H_{ij} = det(M) * (tr(M_i) tr(M_j) - tr(M_i M_j)), M_i = M^{-1} A_i!
fn hessian_det_linear_slice(a0: &[Vec<i64>], ai: &[Vec<Vec<i64>>], x: &[i64]) -> Option<Vec<Vec<i64>>> {
    let m = a0.len();
    let nv = ai.len();
    let mut mat = a0.to_vec();
    for v in 0..nv {
        let xv = x[v];
        if xv == 0 { continue; }
        for r in 0..m {
            for c in 0..m {
                mat[r][c] = md(mat[r][c] + xv * ai[v][r][c]);
            }
        }
    }
    let det_m = mat_det_f101(mat.clone());
    if det_m == 0 { return None; }
    let m_inv = mat_inv_f101(&mat)?;

    let mut ms = Vec::with_capacity(nv);
    let mut trs = Vec::with_capacity(nv);
    for v in 0..nv {
        let mv = mat_mul(&m_inv, &ai[v]);
        let mut tr = 0i64;
        for d in 0..m { tr = md(tr + mv[d][d]); }
        trs.push(tr);
        ms.push(mv);
    }

    let mut h = vec![vec![0i64; nv]; nv];
    for i in 0..nv {
        for j in i..nv {
            let mut tr_ij = 0i64;
            for r in 0..m {
                for c in 0..m {
                    tr_ij = md(tr_ij + ms[i][r][c] * ms[j][c][r]);
                }
            }
            let val = md(det_m * md(trs[i] * trs[j] - tr_ij));
            h[i][j] = val;
            h[j][i] = val;
        }
    }
    Some(h)
}

// Build Grenet's exact 7x7 linear matrix A_Grenet(X, z) with det(A) = z^4 * Perm_3(X)
// Variables 0..9 = x_{00},x_{01},x_{02},x_{10},x_{11},x_{12},x_{20},x_{21},x_{22}, var 9 = z.
fn build_grenet_7x7() -> (Vec<Vec<i64>>, Vec<Vec<Vec<i64>>>) {
    // Standard Grenet 3x3 permanent branching program (7 vertices: S=0, L1={1,2,3}, L2={4,5,6}, T=0)
    // det(z*I_7 - A_edges) or direct 7x7 matrix:
    // Row 0 (S):   [ 0,  x00, x01, x02, 0,   0,   0  ]
    // Row 1 (c0):  [ 0,  z,   0,   0,   x11, x12, 0  ]  <- reaches {c0,c1}=4 via x11, {c0,c2}=5 via x12
    // Row 2 (c1):  [ 0,  0,   z,   0,   x10, 0,   x12]  <- reaches {c0,c1}=4 via x10, {c1,c2}=6 via x12
    // Row 3 (c2):  [ 0,  0,   0,   z,   0,   x10, x11]  <- reaches {c0,c2}=5 via x10, {c1,c2}=6 via x11
    // Row 4 (01):  [ x22,0,   0,   0,   z,   0,   0  ]  <- completes with x22
    // Row 5 (02):  [ x21,0,   0,   0,   0,   z,   0  ]  <- completes with x21
    // Row 6 (12):  [ x20,0,   0,   0,   0,   0,   z  ]  <- completes with x20
    // Let's check det: cycle S->1->4->S has length 3 (sign +1) and 4 fixed z's -> +z^4 * x00*x11*x22!
    // Wait: cycle length 3 is an EVEN permutation! And all 6 paths have length 3!
    // Wait: a 3-cycle in S_7 has sign (-1)^{3-1} = +1, and the other 4 elements are fixed (z on diag)!
    // Wait: let's make sure the diagonal is z on rows 1..6 and 0 on row 0!
    // Then EVERY 3-cycle 0 -> i -> j -> 0 gives +1 * (product of 3 x's) * z^4!
    let a0 = vec![vec![0i64; 7]; 7];
    let mut ai = vec![vec![vec![0i64; 7]; 7]; 10];
    // z = var 9 on diag (1,1)..(6,6)
    for d in 1..7 { ai[9][d][d] = 1; }
    // Row 0: x00(0)->(0,1), x01(1)->(0,2), x02(2)->(0,3)
    ai[0][0][1] = 1; ai[1][0][2] = 1; ai[2][0][3] = 1;
    // Row 1 (c0): x11(4)->(1,4), x12(5)->(1,5)
    ai[4][1][4] = 1; ai[5][1][5] = 1;
    // Row 2 (c1): x10(3)->(2,4), x12(5)->(2,6)
    ai[3][2][4] = 1; ai[5][2][6] = 1;
    // Row 3 (c2): x10(3)->(3,5), x11(4)->(3,6)
    ai[3][3][5] = 1; ai[4][3][6] = 1;
    // Rows 4,5,6 -> col 0: x22(8)->(4,0), x21(7)->(5,0), x20(6)->(6,0)
    ai[8][4][0] = 1; ai[7][5][0] = 1; ai[6][6][0] = 1;
    (a0, ai)
}

// Compute exact Strassen Commutator metrics from a list of symmetric N x N Hessians [H0, H1, ..., H7]
fn strassen_metrics_from_hessians(hs: &[Vec<Vec<i64>>], nv: usize) -> (usize, usize, usize, usize, usize) {
    let gen_rk = rank_f101(hs[0].clone(), nv);
    if gen_rk < nv {
        // Project onto full-rank image
        let mut rng = Rng::new(314159);
        if gen_rk < 2 { return (gen_rk, 0, 0, 0, 0); }
        for _ in 0..15 {
            let mut pmat = vec![vec![0i64; nv]; gen_rk];
            for i in 0..gen_rk { for j in 0..nv { pmat[i][j] = rng.f101(); } }
            let mut pt = vec![vec![0i64; gen_rk]; nv];
            for i in 0..gen_rk { for j in 0..nv { pt[j][i] = pmat[i][j]; } }
            let h0p = mat_mul(&mat_mul(&pmat, &hs[0]), &pt);
            if let Some(h0_inv) = mat_inv_f101(&h0p) {
                let mut ms = Vec::new();
                for t in 1..hs.len() {
                    let htp = mat_mul(&mat_mul(&pmat, &hs[t]), &pt);
                    ms.push(mat_mul(&h0_inv, &htp));
                }
                let c01 = mat_comm(&ms[0], &ms[1]);
                let crk = rank_f101(c01.clone(), gen_rk);
                let dcrk = rank_f101(mat_comm(&c01, &ms[2]), gen_rk);
                let mut flat = Vec::new();
                for a in 0..ms.len() {
                    for b in (a+1)..ms.len() {
                        let cm = mat_comm(&ms[a], &ms[b]);
                        let mut row = Vec::with_capacity(gen_rk * gen_rk);
                        for i in 0..gen_rk { for j in 0..gen_rk { row.push(cm[i][j]); } }
                        flat.push(row);
                    }
                }
                let cspan = rank_f101(flat, gen_rk * gen_rk);
                return (gen_rk, crk, dcrk, cspan, gen_rk - crk);
            }
        }
        return (gen_rk, 0, 0, 0, 0);
    }
    let Some(h0_inv) = mat_inv_f101(&hs[0]) else { return (gen_rk, 0, 0, 0, 0); };
    let mut ms = Vec::new();
    for t in 1..hs.len() {
        ms.push(mat_mul(&h0_inv, &hs[t]));
    }
    let c01 = mat_comm(&ms[0], &ms[1]);
    let crk = rank_f101(c01.clone(), nv);
    let dcrk = rank_f101(mat_comm(&c01, &ms[2]), nv);

    // Commutator span over 7 operators M_1..M_7 (up to 21 pairs) + check kernel dimension (nv - crk)
    let mut flat = Vec::new();
    for a in 0..ms.len() {
        for b in (a+1)..ms.len() {
            let cm = mat_comm(&ms[a], &ms[b]);
            let mut row = Vec::with_capacity(nv * nv);
            for i in 0..nv { for j in 0..nv { row.push(cm[i][j]); } }
            flat.push(row);
        }
    }
    let cspan = rank_f101(flat, nv * nv);
    (gen_rk, crk, dcrk, cspan, nv - crk)
}

// =========================================================================
// PART 2: EXACT CORANK-2 QUARTIC JETS J_4^{(k=2)} = det(B_{2 x r} C_{r x 2})
// =========================================================================

type Poly4 = HashMap<[u8; 4], i64>;

fn add_m4(p: &mut Poly4, mut m: [u8; 4], c: i64) {
    let c = md(c);
    if c == 0 { return; }
    m.sort_unstable();
    let e = p.entry(m).or_insert(0);
    *e = md(*e + c);
    if *e == 0 { p.remove(&m); }
}

fn build_corank2_det_jet(n_vars: usize, m: usize, slice_rank: usize, seed: u64) -> Poly4 {
    let mut rng = Rng::new(seed);
    let r = m.saturating_sub(2).max(2);
    let k_eff = slice_rank.min(n_vars).max(1);
    let mut basis = vec![vec![0i64; n_vars]; k_eff];
    if k_eff == n_vars {
        for i in 0..n_vars { basis[i][i] = 1; }
    } else {
        for i in 0..k_eff { for j in 0..n_vars { basis[i][j] = rng.f101(); } }
    }
    let mk_lin = |rng: &mut Rng| -> Vec<i64> {
        let mut out = vec![0i64; n_vars];
        for bi in 0..k_eff {
            let coef = rng.f101();
            if coef == 0 { continue; }
            for v in 0..n_vars { out[v] = md(out[v] + coef * basis[bi][v]); }
        }
        out
    };
    // B is 2 x r, C is r x 2 of linear forms in N variables
    let mut b_mat = vec![vec![vec![0i64; n_vars]; r]; 2];
    let mut c_mat = vec![vec![vec![0i64; n_vars]; 2]; r];
    for a in 0..2 { for j in 0..r { b_mat[a][j] = mk_lin(&mut rng); } }
    for j in 0..r { for b in 0..2 { c_mat[j][b] = mk_lin(&mut rng); } }

    // Q_{a,b}(x) = sum_{j=0..r} B_{a,j}(x) C_{j,b}(x) -> 4 quadratic forms
    let mut q = vec![vec![vec![vec![0i64; n_vars]; n_vars]; 2]; 2];
    for a in 0..2 {
        for b in 0..2 {
            for j in 0..r {
                for x0 in 0..n_vars {
                    let bv = b_mat[a][j][x0];
                    if bv == 0 { continue; }
                    for x1 in 0..n_vars {
                        let cv = c_mat[j][b][x1];
                        if cv == 0 { continue; }
                        let (lo, hi) = if x0 <= x1 { (x0, x1) } else { (x1, x0) };
                        q[a][b][lo][hi] = md(q[a][b][lo][hi] + bv * cv);
                    }
                }
            }
        }
    }
    let to_terms = |qm: &[Vec<i64>]| -> Vec<(u8, u8, i64)> {
        let mut t = Vec::new();
        for x0 in 0..n_vars {
            for x1 in x0..n_vars {
                if qm[x0][x1] != 0 { t.push((x0 as u8, x1 as u8, qm[x0][x1])); }
            }
        }
        t
    };
    let t00 = to_terms(&q[0][0]);
    let t11 = to_terms(&q[1][1]);
    let t01 = to_terms(&q[0][1]);
    let t10 = to_terms(&q[1][0]);

    // det(Q) = Q_{00} Q_{11} - Q_{01} Q_{10}
    let mut poly = Poly4::new();
    for &(a0, a1, ca) in &t00 {
        for &(b0, b1, cb) in &t11 {
            add_m4(&mut poly, [a0, a1, b0, b1], ca * cb);
        }
    }
    for &(a0, a1, ca) in &t01 {
        for &(b0, b1, cb) in &t10 {
            add_m4(&mut poly, [a0, a1, b0, b1], -ca * cb);
        }
    }
    poly
}

fn poly4_to_deriv_map(poly: &Poly4) -> HashMap<[u8; 4], i64> {
    let mut out = HashMap::with_capacity(poly.len());
    for (&m, &c) in poly {
        let mut mult = 1i64;
        let mut i = 0;
        while i < 4 {
            let mut j = i + 1;
            while j < 4 && m[j] == m[i] { j += 1; }
            let fact = match j - i { 1 => 1, 2 => 2, 3 => 6, 4 => 24, _ => 1 };
            mult *= fact;
            i = j;
        }
        out.insert(m, md(c * mult));
    }
    out
}

fn stabilizer_lie_dim(poly: &Poly4, n_vars: usize) -> (usize, usize) {
    let mut mon_idx: HashMap<[u8; 4], usize> = HashMap::new();
    let mut cols: Vec<Vec<(usize, i64)>> = Vec::with_capacity(n_vars * n_vars);
    for i in 0..n_vars {
        for j in 0..n_vars {
            let mut col_map: HashMap<[u8; 4], i64> = HashMap::new();
            for (&m, &c) in poly {
                let mut cnt_i = 0i64;
                let mut pos_i = 4usize;
                for k in 0..4 {
                    if m[k] as usize == i { cnt_i += 1; pos_i = k; }
                }
                if cnt_i == 0 { continue; }
                let mut m2 = m;
                m2[pos_i] = j as u8;
                m2.sort_unstable();
                let e = col_map.entry(m2).or_insert(0);
                *e = md(*e + c * cnt_i);
            }
            let mut entries = Vec::new();
            for (m2, v) in col_map {
                if v == 0 { continue; }
                let idx = if let Some(&id) = mon_idx.get(&m2) { id } else {
                    let id = mon_idx.len(); mon_idx.insert(m2, id); id
                };
                entries.push((idx, v));
            }
            cols.push(entries);
        }
    }
    let ncols = mon_idx.len();
    let mut mat = vec![vec![0i64; ncols]; cols.len()];
    for (r, entries) in cols.into_iter().enumerate() {
        for (c, v) in entries { mat[r][c] = v; }
    }
    let orb = rank_f101(mat, ncols);
    (n_vars * n_vars - orb, orb)
}

fn apolar_betti(poly: &Poly4, n_vars: usize) -> (usize, usize, usize, usize, usize) {
    let dmap = poly4_to_deriv_map(poly);
    let mut m2 = Vec::new();
    for a in 0..n_vars { for b in a..n_vars { m2.push((a as u8, b as u8)); } }
    let s2 = m2.len();
    let mut rref = vec![vec![0i64; s2]; s2];
    for (i, &(a, b)) in m2.iter().enumerate() {
        for (j, &(c, d)) in m2.iter().enumerate() {
            let mut key = [a, b, c, d]; key.sort_unstable();
            if let Some(&val) = dmap.get(&key) { rref[i][j] = val; }
        }
    }
    let mut piv_cols = Vec::new();
    let mut row = 0usize;
    for col in 0..s2 {
        if row >= s2 { break; }
        let mut piv = None;
        for r in row..s2 { if rref[r][col] != 0 { piv = Some(r); break; } }
        let Some(p_idx) = piv else { continue; };
        rref.swap(row, p_idx);
        let iv = inv(rref[row][col]);
        for j in col..s2 { rref[row][j] = md(rref[row][j] * iv); }
        for r in 0..s2 {
            if r == row { continue; }
            let f = rref[r][col];
            if f != 0 {
                for j in col..s2 { rref[r][j] = md(rref[r][j] - f * rref[row][j]); }
            }
        }
        piv_cols.push(col);
        row += 1;
    }
    let h2 = piv_cols.len();
    let dim_i2 = s2 - h2;
    let mut is_piv = vec![false; s2];
    for &c in &piv_cols { is_piv[c] = true; }
    let mut i2_basis = Vec::with_capacity(dim_i2);
    for free_c in 0..s2 {
        if is_piv[free_c] { continue; }
        let mut vec_b = vec![0i64; s2];
        vec_b[free_c] = 1;
        for (r, &pc) in piv_cols.iter().enumerate() {
            if rref[r][free_c] != 0 { vec_b[pc] = md(-rref[r][free_c]); }
        }
        i2_basis.push(vec_b);
    }
    let mut m3 = Vec::new();
    let mut m3_idx = HashMap::new();
    for a in 0..n_vars { for b in a..n_vars { for c in b..n_vars {
        m3_idx.insert([a as u8, b as u8, c as u8], m3.len());
        m3.push([a as u8, b as u8, c as u8]);
    }}}
    let s3 = m3.len();
    let mut cat31 = vec![vec![0i64; n_vars]; s3];
    for (i, &[a, b, c]) in m3.iter().enumerate() {
        for v in 0..n_vars {
            let mut key = [a, b, c, v as u8]; key.sort_unstable();
            if let Some(&val) = dmap.get(&key) { cat31[i][v] = val; }
        }
    }
    let h3 = rank_f101(cat31, n_vars);
    let dim_i3 = s3 - h3;
    let mut vi2_rows = Vec::with_capacity(n_vars * dim_i2);
    for bvec in &i2_basis {
        let nz_terms: Vec<(u8, u8, i64)> = bvec.iter().enumerate()
            .filter(|&(_, &val)| val != 0)
            .map(|(idx, &val)| (m2[idx].0, m2[idx].1, val)).collect();
        for v in 0..n_vars {
            let mut rvec = vec![0i64; s3];
            for &(a, b, val) in &nz_terms {
                let mut key = [a, b, v as u8]; key.sort_unstable();
                let id = m3_idx[&key];
                rvec[id] = md(rvec[id] + val);
            }
            vi2_rows.push(rvec);
        }
    }
    let dim_v_i2 = rank_f101(vi2_rows, s3);
    (h2, dim_i2, dim_i3, dim_i3.saturating_sub(dim_v_i2), (n_vars * dim_i2).saturating_sub(dim_v_i2))
}

fn eval_hessian_j4(dmap: &HashMap<[u8; 4], i64>, n_vars: usize, x: &[i64]) -> Vec<Vec<i64>> {
    let mut h = vec![vec![0i64; n_vars]; n_vars];
    for a in 0..n_vars {
        for b in a..n_vars {
            let mut acc = 0i64;
            for c in 0..n_vars {
                let xc = x[c];
                if xc == 0 { continue; }
                for d in 0..n_vars {
                    let xd = x[d];
                    if xd == 0 { continue; }
                    let mut key = [a as u8, b as u8, c as u8, d as u8];
                    key.sort_unstable();
                    if let Some(&val) = dmap.get(&key) { acc = md(acc + val * md(xc * xd)); }
                }
            }
            h[a][b] = acc; h[b][a] = acc;
        }
    }
    h
}

fn main() {
    let args: Vec<String> = env::args().collect();

    // Active closed-loop query mode for Holiday /v2/unified/epistemic on Corank-2 Det_m jets:
    if args.len() >= 4 && args[1] == "--query-corank2" {
        let m: usize = args[2].parse().unwrap_or(8).clamp(4, 20);
        let srk: usize = args[3].parse().unwrap_or(12).clamp(2, 20);
        let nv: usize = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(20);
        let seed: u64 = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(777);
        let poly = build_corank2_det_jet(nv, m, srk, seed);
        let (h2, dim_i2, dim_i3, b03, b13) = apolar_betti(&poly, nv);
        let (stab, orb) = stabilizer_lie_dim(&poly, nv);
        let dmap = poly4_to_deriv_map(&poly);
        let mut rng = Rng::new(seed + 19);
        let hs: Vec<_> = (0..8).map(|_| {
            let x: Vec<i64> = (0..nv).map(|_| rng.nz()).collect();
            eval_hessian_j4(&dmap, nv, &x)
        }).collect();
        let (hrk, crk, dcrk, cspan, cnull) = strassen_metrics_from_hessians(&hs, nv);
        println!(
            "{{\"m\":{},\"slice_rank\":{},\"n_vars\":{},\"h2\":{},\"dim_i2\":{},\"dim_i3\":{},\"beta03\":{},\"beta13\":{},\"stab_dim\":{},\"orbit_dim\":{},\"hess_rk\":{},\"comm_rk\":{},\"dcomm_rk\":{},\"comm_span\":{},\"comm_null\":{}}}",
            m, srk, nv, h2, dim_i2, dim_i3, b03, b13, stab, orb, hrk, crk, dcrk, cspan, cnull
        );
        return;
    }

    let t0 = Instant::now();
    println!("=== GENERAL (NON-NILPOTENT) Det_m SLICES & CORANK-2 JETS ORACLE OVER F_101 ===");

    println!("\n--- PART 1: EXACT FULL-POLYNOMIAL JACOBI HESSIAN STRASSEN COMMUTATORS (NO JET TRUNCATION!) ---");
    println!("Model                       |  N |  m | hess_rk | comm_rk | comm_null | dcomm_rk | comm_span");

    // 1A. Perm_n vs Det_n (full polynomials, n = 3, 4, 5)
    for &n in &[3usize, 4, 5] {
        let nv = n * n;
        let mut rng = Rng::new(1000 + n as u64);
        let xs: Vec<Vec<i64>> = (0..8).map(|_| (0..nv).map(|_| rng.nz()).collect()).collect();

        // Perm_n
        let hs_p: Vec<_> = xs.iter().map(|x| hessian_perm_n(x, n)).collect();
        let (hrk, crk, dcrk, cspan, cnull) = strassen_metrics_from_hessians(&hs_p, nv);
        println!("{:27} | {:2} | {:2} | {:7} | {:7} | {:9} | {:8} | {:9}",
                 format!("Perm_{} (full poly)", n), nv, n, hrk, crk, cnull, dcrk, cspan);

        // Det_n via exact Jacobi formula (A_0 = 0, A_{r,c} = E_{r,c})
        let a0 = vec![vec![0i64; n]; n];
        let mut ai = vec![vec![vec![0i64; n]; n]; nv];
        for r in 0..n { for c in 0..n { ai[r * n + c][r][c] = 1; } }
        let mut hs_d = Vec::new();
        for x in &xs {
            if let Some(h) = hessian_det_linear_slice(&a0, &ai, x) { hs_d.push(h); }
        }
        let (hrk, crk, dcrk, cspan, cnull) = strassen_metrics_from_hessians(&hs_d, nv);
        println!("{:27} | {:2} | {:2} | {:7} | {:7} | {:9} | {:8} | {:9}",
                 format!("Det_{}  (full poly)", n), nv, n, hrk, crk, cnull, dcrk, cspan);
    }

    // 1B. Grenet 7x7 soundness check: z^4 Perm_3(X) vs Det_7(A_Grenet(X, z)) (N = 10!)
    {
        let (ga0, gai) = build_grenet_7x7();
        let mut rng = Rng::new(7777);
        let mut xs = Vec::new();
        let mut hs_pad = Vec::new();
        let mut hs_gr = Vec::new();
        let mut exact_matches = 0usize;
        while hs_gr.len() < 8 {
            let x: Vec<i64> = (0..10).map(|_| rng.nz()).collect();
            if let Some(hg) = hessian_det_linear_slice(&ga0, &gai, &x) {
                let hp = hessian_padded_perm_n(&x, 3, 4);
                if hg == hp { exact_matches += 1; }
                hs_pad.push(hp);
                hs_gr.push(hg);
                xs.push(x);
            }
        }
        let (hrk1, crk1, dcrk1, cspan1, cnull1) = strassen_metrics_from_hessians(&hs_pad, 10);
        let (hrk2, crk2, dcrk2, cspan2, cnull2) = strassen_metrics_from_hessians(&hs_gr, 10);
        println!("{:27} | {:2} | {:2} | {:7} | {:7} | {:9} | {:8} | {:9}",
                 "z^4 * Perm_3 (N=10)", 10, 7, hrk1, crk1, cnull1, dcrk1, cspan1);
        println!("{:27} | {:2} | {:2} | {:7} | {:7} | {:9} | {:8} | {:9}  (exact H match: {}/8)",
                 "Grenet 7x7 Det_7 (N=10)", 10, 7, hrk2, crk2, cnull2, dcrk2, cspan2, exact_matches);
    }

    // 1C. GENERAL RANDOM LINEAR SLICES of Det_m in N=10 (vs Grenet/Perm_3), N=16 (vs Perm_4), N=25 (vs Perm_5)!
    for &(nv, m_list) in &[
        (10usize, &[4usize, 5, 6, 7, 8, 10][..]),
        (16usize, &[4usize, 5, 6, 8, 10, 12, 16][..]),
        (25usize, &[5usize, 6, 8, 10, 12, 16][..]),
    ] {
        for &m in m_list {
            let mut rng = Rng::new(9000 + (nv as u64) * 131 + (m as u64) * 17);
            let a0 = vec![vec![0i64; m]; m]; // homogeneous linear slice det(sum x_i A_i)
            let mut ai = vec![vec![vec![0i64; m]; m]; nv];
            for v in 0..nv {
                for r in 0..m { for c in 0..m { ai[v][r][c] = rng.f101(); } }
            }
            let mut hs = Vec::new();
            while hs.len() < 8 {
                let x: Vec<i64> = (0..nv).map(|_| rng.nz()).collect();
                if let Some(h) = hessian_det_linear_slice(&a0, &ai, &x) { hs.push(h); }
            }
            let (hrk, crk, dcrk, cspan, cnull) = strassen_metrics_from_hessians(&hs, nv);
            println!("{:27} | {:2} | {:2} | {:7} | {:7} | {:9} | {:8} | {:9}",
                     format!("GenLin Det_{} (homog)", m), nv, m, hrk, crk, cnull, dcrk, cspan);
        }
    }

    // 1D. Padded Perm_4: z^{m-4} Perm_4 (N=17) vs general Det_m (N=17)
    {
        let mut rng = Rng::new(4444);
        let xs: Vec<Vec<i64>> = (0..8).map(|_| (0..17).map(|_| rng.nz()).collect()).collect();
        let hs_p: Vec<_> = xs.iter().map(|x| hessian_padded_perm_n(x, 4, 4)).collect();
        let (hrk, crk, dcrk, cspan, cnull) = strassen_metrics_from_hessians(&hs_p, 17);
        println!("{:27} | {:2} | {:2} | {:7} | {:7} | {:9} | {:8} | {:9}",
                 "z^4 * Perm_4 (N=17)", 17, 8, hrk, crk, cnull, dcrk, cspan);
    }

    println!("\n--- PART 2: EXACT CORANK-2 QUARTIC JETS det(B_{{2 x (m-2)}} C_{{(m-2) x 2}}) (NO NILPOTENCY!) ---");
    println!("Target Perm_4 (N=16): h2=36, b03=0,  b13=800,  stab=6, orb=250, hrk=16, crk=16");
    println!("Target Perm_5 (N=20): h2=60, b03=20, b13=1500, stab=3, orb=397, hrk=20, crk=20");
    println!(" N |  m | srk |  h2 | dim_I2 | dim_I3 | beta03 | beta13 | stab | orb | hrk | crk | cnull");

    for &(nv, m, srk) in &[
        (16usize, 4usize, 16usize), (16, 5, 16), (16, 6, 16), (16, 7, 16), (16, 8, 16), (16, 10, 16),
        (16, 8, 10), (16, 10, 9),
        (20, 4, 20), (20, 5, 20), (20, 6, 20), (20, 7, 20), (20, 8, 20), (20, 10, 20),
        (20, 8, 12), (20, 8, 11), (20, 10, 11), (20, 12, 11),
    ] {
        let poly = build_corank2_det_jet(nv, m, srk, 31337 + (nv as u64)*53 + (m as u64)*19 + srk as u64);
        let (h2, dim_i2, dim_i3, b03, b13) = apolar_betti(&poly, nv);
        let (stab, orb) = stabilizer_lie_dim(&poly, nv);
        let dmap = poly4_to_deriv_map(&poly);
        let mut rng = Rng::new(7171 + m as u64);
        let hs: Vec<_> = (0..8).map(|_| {
            let x: Vec<i64> = (0..nv).map(|_| rng.nz()).collect();
            eval_hessian_j4(&dmap, nv, &x)
        }).collect();
        let (hrk, crk, _dcrk, _cspan, cnull) = strassen_metrics_from_hessians(&hs, nv);
        println!("{:2} | {:2} | {:3} | {:3} | {:6} | {:6} | {:6} | {:6} | {:4} | {:3} | {:3} | {:3} | {:5}",
                 nv, m, srk, h2, dim_i2, dim_i3, b03, b13, stab, orb, hrk, crk, cnull);
    }

    println!("\nDone in {:.2}s", t0.elapsed().as_secs_f64());
}
