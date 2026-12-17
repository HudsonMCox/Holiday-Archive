// Exact F_101 Corank-3 Quartic Jets & Nonlinear Quadratic Plucker/Veronese Hessian Syzygies Oracle
// ================================================================================================
// PART A: General Corank-3 Quartic Jets (NO nilpotency!):
//   J_4^{(k=3)}(x) = -tr(adj(A_{3x3}(x)) * B_{3xr}(x) * C_{rx3}(x)),  r = m - 3 >= 1,  det(A) === 0
//   Tests ALL maximal Atkinson-Lloyd / Dieudonne singular 3x3 linear matrix strata:
//     (i)   Skew-symmetric A_{3x3}: adj(A) = a * a^T (rank 1, 3 linear forms in A)
//     (ii)  Zero-row rank-2 A_{3x3}: row 3 = 0 (6 linear forms in A; equivalent to u*v(x)^T + w*z(x)^T)
//     (ii') Explicit u*v(x)^T + w*z(x)^T factorization (constant u,w; linear v(x),z(x)) to verify equivalence
//     (iii) 2x2-zero-block compression A_{3x3}: A_{1..3,1..3} has bottom-right 2x2 zero block (4 active forms)
//   Computes exact (h2, dim_I2, dim_I3, beta03, beta13, stab_dim, orbit_dim, hess_rk, comm_rk) over F_101
//   for N = 16, 20 and m = 4..12 plus degenerate slice_rank.
//
// PART B: Nonlinear Quadratic Plucker / Veronese Hessian Syzygies I_2(H(W)):
//   Computes genuinely nonlinear quadratic invariants of the Hessian map x -> H(x) in Sym^2(V*):
//     1. Projected d x d core quadratic Veronese rank R_Ver(d) in Sym^2(Sym^2(F^d))
//        and Plucker 2x2-minor rank R_Plk(d) in S_{(2,2)}(F^d) for d = 6 (max 231 / 105) & d = 7 (max 406 / 196)
//     2. Exact UNPROJECTED Hessian-span Veronese rank R_span = dim span{q_a * q_b} and
//        exact quadratic syzygy space dim I_2(H(W)) = C(h2+1, 2) - R_span (for h2 <= 80)
//   Benchmarked across Perm_4 vs Det_4 (N=16), Perm_5 vs Det_5 (N=20), Full-Poly Perm_5/Det_5 (N=25),
//   Corank-2 Det_m, and all Corank-3 Det_m strata!
//
// CLI active-query mode for Holiday /v2/unified/epistemic:
//   --query-corank3 <m> <slice_rank> [n_vars=20] [seed=777] [mode=skew|zerorow|block22]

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
// QUARTIC POLYNOMIAL ARITHMETIC OVER F_101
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

// Multiply two linear forms (length n_vars) into an upper-triangular quadratic form
fn mul_lin_pair(u: &[i64], v: &[i64], n_vars: usize) -> Vec<Vec<i64>> {
    let mut q = vec![vec![0i64; n_vars]; n_vars];
    for a in 0..n_vars {
        let ua = u[a];
        if ua == 0 { continue; }
        for b in 0..n_vars {
            let vb = v[b];
            if vb == 0 { continue; }
            let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
            q[lo][hi] = md(q[lo][hi] + ua * vb);
        }
    }
    q
}

fn add_quad_scaled(dst: &mut [Vec<i64>], src: &[Vec<i64>], scale: i64, n_vars: usize) {
    let s = md(scale);
    if s == 0 { return; }
    for a in 0..n_vars {
        for b in a..n_vars {
            if src[a][b] != 0 {
                dst[a][b] = md(dst[a][b] + s * src[a][b]);
            }
        }
    }
}

fn quad_to_terms(qm: &[Vec<i64>], n_vars: usize) -> Vec<(u8, u8, i64)> {
    let mut t = Vec::new();
    for a in 0..n_vars {
        for b in a..n_vars {
            if qm[a][b] != 0 { t.push((a as u8, b as u8, qm[a][b])); }
        }
    }
    t
}

fn add_quad_product(poly: &mut Poly4, q1: &[Vec<i64>], q2: &[Vec<i64>], scale: i64, n_vars: usize) {
    let s = md(scale);
    if s == 0 { return; }
    let t1 = quad_to_terms(q1, n_vars);
    let t2 = quad_to_terms(q2, n_vars);
    for &(a0, a1, ca) in &t1 {
        let sca = md(s * ca);
        for &(b0, b1, cb) in &t2 {
            add_m4(poly, [a0, a1, b0, b1], sca * cb);
        }
    }
}

// Sub-4x4 permanent / determinant quartic form on p x q matrix (Perm_4: 4x4, Perm_5: 4x5)
fn build_sub4_form(p: usize, q: usize, is_det: bool) -> Poly4 {
    let mut poly = Poly4::new();
    let mut r_subs = Vec::new();
    for r0 in 0..p { for r1 in (r0+1)..p { for r2 in (r1+1)..p { for r3 in (r2+1)..p {
        r_subs.push([r0, r1, r2, r3]);
    }}}}
    let mut c_subs = Vec::new();
    for c0 in 0..q { for c1 in (c0+1)..q { for c2 in (c1+1)..q { for c3 in (c2+1)..q {
        c_subs.push([c0, c1, c2, c3]);
    }}}}
    let perms: [([usize; 4], i64); 24] = [
        ([0,1,2,3], 1), ([0,1,3,2], -1), ([0,2,1,3], -1), ([0,2,3,1], 1),
        ([0,3,1,2], 1), ([0,3,2,1], -1), ([1,0,2,3], -1), ([1,0,3,2], 1),
        ([1,2,0,3], 1), ([1,2,3,0], -1), ([1,3,0,2], -1), ([1,3,2,0], 1),
        ([2,0,1,3], 1), ([2,0,3,1], -1), ([2,1,0,3], -1), ([2,1,3,0], 1),
        ([2,3,0,1], 1), ([2,3,1,0], -1), ([3,0,1,2], -1), ([3,0,2,1], 1),
        ([3,1,0,2], 1), ([3,1,2,0], -1), ([3,2,0,1], -1), ([3,2,1,0], 1),
    ];
    for rs in &r_subs {
        for cs in &c_subs {
            for (pm, sgn) in &perms {
                let coeff = if is_det { *sgn } else { 1 };
                let m = [
                    (rs[0] * q + cs[pm[0]]) as u8,
                    (rs[1] * q + cs[pm[1]]) as u8,
                    (rs[2] * q + cs[pm[2]]) as u8,
                    (rs[3] * q + cs[pm[3]]) as u8,
                ];
                add_m4(&mut poly, m, coeff);
            }
        }
    }
    poly
}

// General Corank-2 Quartic Jet: J_4^{(k=2)} = det(B_{2xr} C_{rx2}), r = m - 2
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
    let mut b_mat = vec![vec![vec![0i64; n_vars]; r]; 2];
    let mut c_mat = vec![vec![vec![0i64; n_vars]; 2]; r];
    for a in 0..2 { for j in 0..r { b_mat[a][j] = mk_lin(&mut rng); } }
    for j in 0..r { for b in 0..2 { c_mat[j][b] = mk_lin(&mut rng); } }

    let mut q = vec![vec![vec![vec![0i64; n_vars]; n_vars]; 2]; 2];
    for a in 0..2 {
        for b in 0..2 {
            for j in 0..r {
                let prod = mul_lin_pair(&b_mat[a][j], &c_mat[j][b], n_vars);
                add_quad_scaled(&mut q[a][b], &prod, 1, n_vars);
            }
        }
    }
    let mut poly = Poly4::new();
    add_quad_product(&mut poly, &q[0][0], &q[1][1], 1, n_vars);
    add_quad_product(&mut poly, &q[0][1], &q[1][0], -1, n_vars);
    poly
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Corank3Mode {
    Skew,      // A^T = -A (3 forms in A; adj(A) = a * a^T)
    ZeroRow,   // Row 2 of A is 0 (6 forms in A; adj(A) has nonzero col 2)
    Rank2Fact, // A = u*v(x)^T + w*z(x)^T (const u,w; linear v(x),z(x))
    Block22,   // Bottom-right 2x2 block of A is 0 (4 active forms in adj(A))
}

// Build EXACT Corank-3 Quartic Jet:
//   J_4^{(k=3)}(x) = -tr(adj(A_{3x3}(x)) * B_{3xr}(x) * C_{rx3}(x)),  r = m - 3 >= 1, det(A) === 0
fn build_corank3_det_jet(
    n_vars: usize,
    m: usize,
    slice_rank: usize,
    mode: Corank3Mode,
    seed: u64,
) -> Poly4 {
    let mut rng = Rng::new(seed);
    let r = m.saturating_sub(3).max(1);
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

    // Build A_{3x3}(x) (each entry is a linear form in n_vars) with det(A) === 0 identically!
    let mut a_mat = vec![vec![vec![0i64; n_vars]; 3]; 3];
    match mode {
        Corank3Mode::Skew => {
            let a1 = mk_lin(&mut rng);
            let a2 = mk_lin(&mut rng);
            let a3 = mk_lin(&mut rng);
            // A = [[0, a3, -a2], [-a3, 0, a1], [a2, -a1, 0]]
            for v in 0..n_vars {
                a_mat[0][1][v] = a3[v];
                a_mat[1][0][v] = md(-a3[v]);
                a_mat[0][2][v] = md(-a2[v]);
                a_mat[2][0][v] = a2[v];
                a_mat[1][2][v] = a1[v];
                a_mat[2][1][v] = md(-a1[v]);
            }
        }
        Corank3Mode::ZeroRow => {
            for i in 0..2 {
                for j in 0..3 {
                    a_mat[i][j] = mk_lin(&mut rng);
                }
            }
            // row 2 is identically 0
        }
        Corank3Mode::Rank2Fact => {
            // A(x) = u * v(x)^T + w * z(x)^T where u, w in F^3 are random constants, v(x), z(x) linear
            let u = [rng.nz(), rng.nz(), rng.nz()];
            let w = [rng.nz(), rng.nz(), rng.nz()];
            let vx = [mk_lin(&mut rng), mk_lin(&mut rng), mk_lin(&mut rng)];
            let zx = [mk_lin(&mut rng), mk_lin(&mut rng), mk_lin(&mut rng)];
            for i in 0..3 {
                for j in 0..3 {
                    for v in 0..n_vars {
                        a_mat[i][j][v] = md(u[i] * vx[j][v] + w[i] * zx[j][v]);
                    }
                }
            }
        }
        Corank3Mode::Block22 => {
            // Top row & left column linear, bottom-right 2x2 block identically 0
            a_mat[0][0] = mk_lin(&mut rng);
            a_mat[0][1] = mk_lin(&mut rng);
            a_mat[0][2] = mk_lin(&mut rng);
            a_mat[1][0] = mk_lin(&mut rng);
            a_mat[2][0] = mk_lin(&mut rng);
        }
    }

    // Build B_{3xr}(x) and C_{rx3}(x)
    let mut b_mat = vec![vec![vec![0i64; n_vars]; r]; 3];
    let mut c_mat = vec![vec![vec![0i64; n_vars]; 3]; r];
    for i in 0..3 { for j in 0..r { b_mat[i][j] = mk_lin(&mut rng); } }
    for j in 0..r { for i in 0..3 { c_mat[j][i] = mk_lin(&mut rng); } }

    // Compute exact adj(A)_{p,q}(x) as 3x3 matrix of quadratic forms:
    // adj(A)_{p,q} = (-1)^{p+q} * det(A without row q and col p)
    let mut adj = vec![vec![vec![vec![0i64; n_vars]; n_vars]; 3]; 3];
    for p in 0..3 {
        for q in 0..3 {
            let rows: Vec<usize> = (0..3).filter(|&ri| ri != q).collect();
            let cols: Vec<usize> = (0..3).filter(|&ci| ci != p).collect();
            let sgn = if (p + q) % 2 == 0 { 1 } else { -1 };
            let t1 = mul_lin_pair(&a_mat[rows[0]][cols[0]], &a_mat[rows[1]][cols[1]], n_vars);
            let t2 = mul_lin_pair(&a_mat[rows[0]][cols[1]], &a_mat[rows[1]][cols[0]], n_vars);
            add_quad_scaled(&mut adj[p][q], &t1, sgn, n_vars);
            add_quad_scaled(&mut adj[p][q], &t2, -sgn, n_vars);
        }
    }

    // Compute Q_{q,p}(x) = (B * C)_{q,p}(x) = sum_{j=0..r} B_{q,j}(x) C_{j,p}(x)
    let mut bc = vec![vec![vec![vec![0i64; n_vars]; n_vars]; 3]; 3];
    for q in 0..3 {
        for p in 0..3 {
            for j in 0..r {
                let prod = mul_lin_pair(&b_mat[q][j], &c_mat[j][p], n_vars);
                add_quad_scaled(&mut bc[q][p], &prod, 1, n_vars);
            }
        }
    }

    // J_4 = -tr(adj(A) * B * C) = - sum_{p,q=0..3} adj(A)_{p,q} * (BC)_{q,p}
    let mut poly = Poly4::new();
    for p in 0..3 {
        for q in 0..3 {
            add_quad_product(&mut poly, &adj[p][q], &bc[q][p], -1, n_vars);
        }
    }
    poly
}

// =========================================================================
// EXACT INVARIANTS: APOLAR BETTI, STABILIZER/ORBIT, HESSIAN, STRASSEN,
// AND QUADRATIC PLUCKER / VERONESE HESSIAN SYZYGIES I_2(H(W))
// =========================================================================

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

fn strassen_metrics_from_hessians(hs: &[Vec<Vec<i64>>], nv: usize) -> (usize, usize, usize) {
    let gen_rk = rank_f101(hs[0].clone(), nv);
    if gen_rk < 2 { return (gen_rk, 0, gen_rk); }
    if gen_rk < nv {
        let mut rng = Rng::new(314159);
        for _ in 0..15 {
            let mut pmat = vec![vec![0i64; nv]; gen_rk];
            for i in 0..gen_rk { for j in 0..nv { pmat[i][j] = rng.f101(); } }
            let mut pt = vec![vec![0i64; gen_rk]; nv];
            for i in 0..gen_rk { for j in 0..nv { pt[j][i] = pmat[i][j]; } }
            let h0p = mat_mul(&mat_mul(&pmat, &hs[0]), &pt);
            if let Some(h0_inv) = mat_inv_f101(&h0p) {
                let h1p = mat_mul(&mat_mul(&pmat, &hs[1]), &pt);
                let h2p = mat_mul(&mat_mul(&pmat, &hs[2]), &pt);
                let m1 = mat_mul(&h0_inv, &h1p);
                let m2 = mat_mul(&h0_inv, &h2p);
                let crk = rank_f101(mat_comm(&m1, &m2), gen_rk);
                return (gen_rk, crk, gen_rk - crk);
            }
        }
        return (gen_rk, 0, gen_rk);
    }
    let Some(h0_inv) = mat_inv_f101(&hs[0]) else { return (gen_rk, 0, gen_rk); };
    let m1 = mat_mul(&h0_inv, &hs[1]);
    let m2 = mat_mul(&h0_inv, &hs[2]);
    let crk = rank_f101(mat_comm(&m1, &m2), nv);
    (gen_rk, crk, nv - crk)
}

// Fast Hessian evaluation using pre-indexed sparse derivative list per (a,b) pair!
// Makes evaluating 500+ Hessians instant even at N=20!
struct FastHessEval {
    n_vars: usize,
    // For each upper-tri (a <= b), list of (c, d, coeff) where H_{a,b}(x) = sum coeff * x_c * x_d
    terms: Vec<Vec<(usize, usize, i64)>>,
}

impl FastHessEval {
    fn from_poly(poly: &Poly4, n_vars: usize) -> Self {
        let dmap = poly4_to_deriv_map(poly);
        let mut terms = Vec::with_capacity(n_vars * (n_vars + 1) / 2);
        for a in 0..n_vars {
            for b in a..n_vars {
                let mut t = Vec::new();
                for c in 0..n_vars {
                    for d in c..n_vars {
                        let mut key = [a as u8, b as u8, c as u8, d as u8];
                        key.sort_unstable();
                        if let Some(&val) = dmap.get(&key) {
                            let mult = if c == d { val } else { md(2 * val) };
                            if mult != 0 { t.push((c, d, mult)); }
                        }
                    }
                }
                terms.push(t);
            }
        }
        Self { n_vars, terms }
    }

    fn eval(&self, x: &[i64]) -> Vec<Vec<i64>> {
        let nv = self.n_vars;
        let mut h = vec![vec![0i64; nv]; nv];
        let mut idx = 0;
        for a in 0..nv {
            for b in a..nv {
                let mut acc = 0i64;
                for &(c, d, coeff) in &self.terms[idx] {
                    acc = md(acc + coeff * md(x[c] * x[d]));
                }
                h[a][b] = acc;
                h[b][a] = acc;
                idx += 1;
            }
        }
        h
    }
}

// PART B1: Projected d x d core Quadratic Veronese & Plucker 2x2-Minor Invariants:
//   B(x) = P * H(x) * P^T in Sym^2(F^d),  D = d*(d+1)/2
//   - ver_rk: rank of {B(x) otimes_sym B(x)} in Sym^2(Sym^2(F^d)), max = D*(D+1)/2
//   - plk_rk: rank of Lambda^2(B(x)) (all 2x2 minors of B(x)), max = d^2*(d^2-1)/12 = dim S_{(2,2)}(F^d)
//   - sym4_rk: rank of totally symmetric projection S_{(4)}(F^d) = C(d+3,4)
fn quadratic_plucker_veronese_core(
    heval: &FastHessEval,
    d: usize,
    seed: u64,
) -> (usize, usize, usize, usize) {
    let nv = heval.n_vars;
    let mut rng = Rng::new(seed);
    let mut pmat = vec![vec![0i64; nv]; d];
    for i in 0..d { for j in 0..nv { pmat[i][j] = rng.f101(); } }
    let mut pt = vec![vec![0i64; d]; nv];
    for i in 0..d { for j in 0..nv { pt[j][i] = pmat[i][j]; } }

    let d_sym = d * (d + 1) / 2;
    let ver_cols = d_sym * (d_sym + 1) / 2;
    let l_pairs: Vec<(usize, usize)> = {
        let mut v = Vec::new();
        for i in 0..d { for j in (i + 1)..d { v.push((i, j)); } }
        v
    };
    let l_dim = l_pairs.len();
    let plk_cols = l_dim * (l_dim + 1) / 2;
    let plk_max = (d * d * (d * d - 1)) / 12;

    let n_samples = ver_cols + 35;
    let mut ver_rows = Vec::with_capacity(n_samples);
    let mut plk_rows = Vec::with_capacity(n_samples);

    for _ in 0..n_samples {
        let x: Vec<i64> = (0..nv).map(|_| rng.nz()).collect();
        let h = heval.eval(&x);
        let b = mat_mul(&mat_mul(&pmat, &h), &pt);

        // Flat upper-triangle of B (length d_sym)
        let mut bf = Vec::with_capacity(d_sym);
        for i in 0..d { for j in i..d { bf.push(b[i][j]); } }

        // Veronese vector Sym^2(bf)
        let mut vrow = Vec::with_capacity(ver_cols);
        for a in 0..d_sym {
            let ba = bf[a];
            for c in a..d_sym { vrow.push(md(ba * bf[c])); }
        }
        ver_rows.push(vrow);

        // Plucker 2x2 minors Lambda^2(B) (symmetric l_dim x l_dim matrix, upper triangle)
        let mut prow = Vec::with_capacity(plk_cols);
        for p1 in 0..l_dim {
            let (i1, i2) = l_pairs[p1];
            for p2 in p1..l_dim {
                let (j1, j2) = l_pairs[p2];
                let det2 = md(b[i1][j1] * b[i2][j2] - b[i1][j2] * b[i2][j1]);
                prow.push(det2);
            }
        }
        plk_rows.push(prow);
    }

    let ver_rk = rank_f101(ver_rows, ver_cols);
    let plk_rk = rank_f101(plk_rows, plk_cols);
    (ver_rk, ver_cols - ver_rk, plk_rk, plk_max.saturating_sub(plk_rk))
}

// PART B2: EXACT UNPROJECTED Hessian-Span Quadratic Syzygies I_2(H(W)):
//   Let q_1(x), ..., q_k(x) (k = h_2) be an exact basis of the quadratic partial derivatives
//   (equivalently, coordinate functions of H(x) in a basis of W_H = span{H(x)}).
//   Compute R_span = dim span{ q_a(x) * q_b(x) : 1 <= a <= b <= k } inside Sym^4(V*),
//   and dim I_2(H(W)) = C(k+1, 2) - R_span (the exact number of independent quadratic equations
//   vanishing on the Hessian image variety H(V) inside P(W_H)!).
//   Works fast for k <= 65 (covers Perm_4, Det_4, Perm_5, Det_5, and low-h2 Corank-2/3 jets!).
fn exact_hessian_span_i2(poly: &Poly4, n_vars: usize, seed: u64) -> Option<(usize, usize, usize)> {
    let dmap = poly4_to_deriv_map(poly);
    let mut m2 = Vec::new();
    for a in 0..n_vars { for b in a..n_vars { m2.push((a as u8, b as u8)); } }
    let s2 = m2.len();

    // Build Cat_2 matrix (s2 x s2); pivot rows form a basis of the quadratic partial derivatives!
    let mut mat = vec![vec![0i64; s2]; s2];
    for (i, &(a, b)) in m2.iter().enumerate() {
        for (j, &(c, d)) in m2.iter().enumerate() {
            let mut key = [a, b, c, d]; key.sort_unstable();
            if let Some(&val) = dmap.get(&key) { mat[i][j] = val; }
        }
    }
    // Find pivot rows via row reduction on transpose (or column pivots on symmetric Cat_2!)
    let mut rref = mat.clone();
    let mut piv_rows = Vec::new();
    let mut r = 0usize;
    for c in 0..s2 {
        if r >= s2 { break; }
        let mut piv = None;
        for i in r..s2 { if rref[i][c] != 0 { piv = Some(i); break; } }
        let Some(p_idx) = piv else { continue; };
        rref.swap(r, p_idx);
        let iv = inv(rref[r][c]);
        for j in c..s2 { rref[r][j] = md(rref[r][j] * iv); }
        for i in (r + 1)..s2 {
            let f = rref[i][c];
            if f != 0 {
                for j in c..s2 { rref[i][j] = md(rref[i][j] - f * rref[r][j]); }
            }
        }
        piv_rows.push(c); // Since Cat_2 is symmetric, pivot columns == linearly independent row indices!
        r += 1;
    }
    let k = piv_rows.len();
    if k == 0 || k > 65 { return None; }

    // Pre-extract sparse terms for each basis quadratic form q_idx(x) = sum_{c<=d} coeff * x_c * x_d
    // Note: H_{a,b}(x) = sum_{c,d} D_{a,b,c,d} x_c x_d = sum_{c<=d} (1 or 2) D_{a,b,c,d} x_c x_d
    let mut q_basis: Vec<Vec<(usize, usize, i64)>> = Vec::with_capacity(k);
    for &row_id in &piv_rows {
        let mut terms = Vec::new();
        for (col_id, &(c, d)) in m2.iter().enumerate() {
            let val = mat[row_id][col_id];
            if val != 0 {
                let mult = if c == d { val } else { md(2 * val) };
                terms.push((c as usize, d as usize, mult));
            }
        }
        q_basis.push(terms);
    }

    let n_pairs = k * (k + 1) / 2;
    let n_samples = n_pairs + 40;
    let mut rng = Rng::new(seed);

    // Evaluate [q_a(x) q_b(x)] at n_samples random points -> rank over F_101
    // Note: transpose orientation (rows = samples, cols = pairs) vs (rows = pairs, cols = samples):
    // both have identical rank! Here n_samples ~ n_pairs + 40, ncols = n_pairs.
    let mut rows = Vec::with_capacity(n_samples);
    for _ in 0..n_samples {
        let x: Vec<i64> = (0..n_vars).map(|_| rng.nz()).collect();
        let mut qvals = vec![0i64; k];
        for (qi, terms) in q_basis.iter().enumerate() {
            let mut acc = 0i64;
            for &(c, d, coeff) in terms {
                acc = md(acc + coeff * md(x[c] * x[d]));
            }
            qvals[qi] = acc;
        }
        let mut vrow = Vec::with_capacity(n_pairs);
        for a in 0..k {
            let qa = qvals[a];
            for b in a..k { vrow.push(md(qa * qvals[b])); }
        }
        rows.push(vrow);
    }
    let rk = rank_f101(rows, n_pairs);
    Some((n_pairs, rk, n_pairs - rk))
}

fn eval_model_full(
    poly: &Poly4,
    n_vars: usize,
    seed: u64,
    compute_span_i2: bool,
) -> (usize, usize, usize, usize, usize, usize, usize, usize, usize, usize, usize, usize, usize, Option<(usize, usize, usize)>) {
    let (h2, _dim_i2, _dim_i3, b03, b13) = apolar_betti(poly, n_vars);
    let (stab, orb) = stabilizer_lie_dim(poly, n_vars);
    let heval = FastHessEval::from_poly(poly, n_vars);
    let mut rng = Rng::new(seed + 19);
    let hs: Vec<_> = (0..5).map(|_| {
        let x: Vec<i64> = (0..n_vars).map(|_| rng.nz()).collect();
        heval.eval(&x)
    }).collect();
    let (hrk, crk, _cnull) = strassen_metrics_from_hessians(&hs, n_vars);
    let (v6, i2v6, p6, i2p6) = quadratic_plucker_veronese_core(&heval, 6, seed + 101);
    let (v7, _i2v7, p7, _i2p7) = quadratic_plucker_veronese_core(&heval, 7, seed + 202);
    let span_i2 = if compute_span_i2 {
        exact_hessian_span_i2(poly, n_vars, seed + 303)
    } else {
        None
    };
    (h2, b03, b13, stab, orb, hrk, crk, v6, i2v6, p6, i2p6, v7, p7, span_i2)
}

fn main() {
    let args: Vec<String> = env::args().collect();

    // Fast asymptotic stabilizer law check at large N (e.g. N=26, r=1..5) so active forms < N:
    if args.len() >= 2 && args[1] == "--sweep-law" {
        let nv: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(26);
        println!("=== ASYMPTOTIC CORANK-3 STABILIZER LAW SWEEP (N={}) ===", nv);
        for &(mode, label, nforms_fn) in &[
            (Corank3Mode::Skew,    "C3-Skew    (6r+3 forms)", (|r: usize| 6 * r + 3) as fn(usize) -> usize),
            (Corank3Mode::ZeroRow, "C3-ZeroRow (4r+6 forms)", (|r: usize| 4 * r + 6) as fn(usize) -> usize),
            (Corank3Mode::Block22, "C3-Block22 (4r+4 forms)", (|r: usize| 4 * r + 4) as fn(usize) -> usize),
        ] {
            println!("\n>>> {}", label);
            println!("  r | m | nforms | stab | orb | nforms*N - orb | hrk");
            for r in 1usize..=5 {
                let m = r + 3;
                let nf = nforms_fn(r);
                let seed = 77111 + (nv as u64) * 41 + (r as u64) * 19;
                let poly = build_corank3_det_jet(nv, m, nv, mode, seed);
                let (stab, orb) = stabilizer_lie_dim(&poly, nv);
                let heval = FastHessEval::from_poly(&poly, nv);
                let mut rng = Rng::new(seed + 13);
                let x: Vec<i64> = (0..nv).map(|_| rng.nz()).collect();
                let hrk = rank_f101(heval.eval(&x), nv);
                let diff: i64 = (nf * nv) as i64 - (orb as i64);
                println!("  {} | {} | {:6} | {:4} | {:3} | {:14} | {:3}", r, m, nf, stab, orb, diff, hrk);
            }
        }
        return;
    }

    // Active closed-loop query mode for Holiday /v2/unified/epistemic:
    //   --query-corank3 <m> <slice_rank> [n_vars=20] [seed=777] [mode=skew|zerorow|block22]
    if args.len() >= 4 && args[1] == "--query-corank3" {
        let m: usize = args[2].parse().unwrap_or(6).clamp(4, 16);
        let srk: usize = args[3].parse().unwrap_or(14).clamp(2, 24);
        let nv: usize = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(20);
        let seed: u64 = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(777);
        let mode_str = args.get(6).map(|s| s.as_str()).unwrap_or("skew");
        let mode = match mode_str {
            "zerorow" => Corank3Mode::ZeroRow,
            "rank2fact" => Corank3Mode::Rank2Fact,
            "block22" => Corank3Mode::Block22,
            _ => Corank3Mode::Skew,
        };
        let poly = build_corank3_det_jet(nv, m, srk, mode, seed);
        let (h2, dim_i2, dim_i3, b03, b13) = apolar_betti(&poly, nv);
        let (stab, orb) = stabilizer_lie_dim(&poly, nv);
        let heval = FastHessEval::from_poly(&poly, nv);
        let mut rng = Rng::new(seed + 19);
        let hs: Vec<_> = (0..5).map(|_| {
            let x: Vec<i64> = (0..nv).map(|_| rng.nz()).collect();
            heval.eval(&x)
        }).collect();
        let (hrk, crk, cnull) = strassen_metrics_from_hessians(&hs, nv);
        let (v6, i2v6, p6, i2p6) = quadratic_plucker_veronese_core(&heval, 6, seed + 101);
        println!(
            "{{\"mode\":\"{}\",\"m\":{},\"r\":{},\"slice_rank\":{},\"n_vars\":{},\"h2\":{},\"dim_i2\":{},\"dim_i3\":{},\"beta03\":{},\"beta13\":{},\"stab_dim\":{},\"orbit_dim\":{},\"hess_rk\":{},\"comm_rk\":{},\"comm_null\":{},\"ver6_rk\":{},\"i2_ver6\":{},\"plk6_rk\":{},\"i2_plk6\":{}}}",
            mode_str, m, m.saturating_sub(3), srk, nv, h2, dim_i2, dim_i3, b03, b13, stab, orb, hrk, crk, cnull, v6, i2v6, p6, i2p6
        );
        return;
    }

    let t0 = Instant::now();
    println!("=== CORANK-3 QUARTIC JETS & NONLINEAR QUADRATIC PLUCKER/VERONESE HESSIAN SYZYGIES (F_101) ===");

    println!("\n--- PART A: GENERAL CORANK-3 QUARTIC JETS J_4^(k=3) = -tr(adj(A_3x3) B_3xr C_rx3), det(A)=0 ---");
    for &(mode, label) in &[
        (Corank3Mode::Skew,      "STRATUM (i):   SKEW-SYMMETRIC A_3x3 (adj(A) = a*a^T)"),
        (Corank3Mode::ZeroRow,   "STRATUM (ii):  ZERO-ROW RANK-2 A_3x3 (row 3 = 0)"),
        (Corank3Mode::Rank2Fact, "STRATUM (ii'): EXPLICIT u*v(x)^T + w*z(x)^T RANK-2 A_3x3"),
        (Corank3Mode::Block22,   "STRATUM (iii): 2x2-ZERO-BLOCK COMPRESSION A_3x3"),
    ] {
        println!("\n>>> {}", label);
        println!(" N |  m | r | srk |  h2 | beta03 | beta13 | stab | orb | hrk | crk | ver6/231 | plk6/105 | ver7/406 | plk7/196");
        let configs: Vec<(usize, usize, usize)> = if mode == Corank3Mode::Rank2Fact {
            vec![(16, 4, 16), (16, 5, 16), (16, 6, 16), (20, 5, 20), (20, 6, 20), (20, 7, 20)]
        } else {
            vec![
                (16, 4, 16), (16, 5, 16), (16, 6, 16), (16, 7, 16), (16, 8, 16), (16, 10, 16), (16, 12, 16),
                (16, 8, 10), (16, 10, 9),
                (20, 4, 20), (20, 5, 20), (20, 6, 20), (20, 7, 20), (20, 8, 20), (20, 10, 20), (20, 12, 20),
                (20, 8, 12), (20, 10, 11), (20, 12, 11),
            ]
        };
        for (nv, m, srk) in configs {
            let seed = 41337 + (nv as u64) * 97 + (m as u64) * 31 + (srk as u64) * 7;
            let poly = build_corank3_det_jet(nv, m, srk, mode, seed);
            let (h2, b03, b13, stab, orb, hrk, crk, v6, _i2v6, p6, _i2p6, v7, p7, _) =
                eval_model_full(&poly, nv, seed, false);
            println!(
                "{:2} | {:2} | {:1} | {:3} | {:3} | {:6} | {:6} | {:4} | {:3} | {:3} | {:3} | {:8} | {:8} | {:8} | {:8}",
                nv, m, m - 3, srk, h2, b03, b13, stab, orb, hrk, crk, v6, p6, v7, p7
            );
        }
    }

    println!("\n--- PART B: NONLINEAR QUADRATIC PLUCKER / VERONESE HESSIAN SYZYGIES I_2(H(W)) ---");
    println!("Model                       |  N |  h2 | stab | orb | hrk | ver6/231 | plk6/105 | ver7/406 | plk7/196 | span_Ver / C(h2+1,2) | dim I_2(H(W))");

    // 1. Perm_4 vs Det_4 (N=16)
    for &(name, p, q, is_det) in &[
        ("Perm_4 (N=16)", 4usize, 4usize, false),
        ("Det_4  (N=16)", 4, 4, true),
        ("Perm_5 (N=20)", 4, 5, false),
        ("Det_5  (N=20)", 4, 5, true),
    ] {
        let nv = p * q;
        let poly = build_sub4_form(p, q, is_det);
        let seed = 88001 + (nv as u64) * 13 + if is_det { 1 } else { 0 };
        let (h2, _b03, _b13, stab, orb, hrk, _crk, v6, _i2v6, p6, _i2p6, v7, p7, sp) =
            eval_model_full(&poly, nv, seed, true);
        let (sp_str, i2_str) = match sp {
            Some((tot, rk, i2)) => (format!("{:4}/{:4}", rk, tot), format!("{:5}", i2)),
            None => ("    N/A  ".to_string(), "  N/A".to_string()),
        };
        println!(
            "{:27} | {:2} | {:3} | {:4} | {:3} | {:3} | {:8} | {:8} | {:8} | {:8} | {:20} | {}",
            name, nv, h2, stab, orb, hrk, v6, p6, v7, p7, sp_str, i2_str
        );
    }

    // 2. Corank-2 Det_m (N=16, N=20)
    for &(nv, m) in &[(16usize, 4usize), (16, 5), (16, 6), (16, 7), (20, 4), (20, 5), (20, 6), (20, 7)] {
        let seed = 91000 + (nv as u64) * 37 + (m as u64) * 11;
        let poly = build_corank2_det_jet(nv, m, nv, seed);
        let (h2, _b03, _b13, stab, orb, hrk, _crk, v6, _i2v6, p6, _i2p6, v7, p7, sp) =
            eval_model_full(&poly, nv, seed, true);
        let (sp_str, i2_str) = match sp {
            Some((tot, rk, i2)) => (format!("{:4}/{:4}", rk, tot), format!("{:5}", i2)),
            None => ("  (h2>65)".to_string(), "  N/A".to_string()),
        };
        println!(
            "{:27} | {:2} | {:3} | {:4} | {:3} | {:3} | {:8} | {:8} | {:8} | {:8} | {:20} | {}",
            format!("Corank2 Det_{} (r={})", m, m - 2), nv, h2, stab, orb, hrk, v6, p6, v7, p7, sp_str, i2_str
        );
    }

    // 3. Corank-3 Det_m (Skew, ZeroRow, Block22) for key (N, m)
    for &(label, mode, nv, m) in &[
        ("C3-Skew    Det_4 (r=1)", Corank3Mode::Skew,    16usize, 4usize),
        ("C3-Skew    Det_5 (r=2)", Corank3Mode::Skew,    16, 5),
        ("C3-Skew    Det_6 (r=3)", Corank3Mode::Skew,    16, 6),
        ("C3-Skew    Det_7 (r=4)", Corank3Mode::Skew,    20, 7),
        ("C3-ZeroRow Det_4 (r=1)", Corank3Mode::ZeroRow, 16, 4),
        ("C3-ZeroRow Det_5 (r=2)", Corank3Mode::ZeroRow, 16, 5),
        ("C3-ZeroRow Det_6 (r=3)", Corank3Mode::ZeroRow, 16, 6),
        ("C3-ZeroRow Det_7 (r=4)", Corank3Mode::ZeroRow, 20, 7),
        ("C3-Block22 Det_4 (r=1)", Corank3Mode::Block22, 16, 4),
        ("C3-Block22 Det_5 (r=2)", Corank3Mode::Block22, 16, 5),
        ("C3-Block22 Det_6 (r=3)", Corank3Mode::Block22, 16, 6),
        ("C3-Block22 Det_7 (r=4)", Corank3Mode::Block22, 20, 7),
    ] {
        let seed = 95000 + (nv as u64) * 53 + (m as u64) * 17;
        let poly = build_corank3_det_jet(nv, m, nv, mode, seed);
        let (h2, _b03, _b13, stab, orb, hrk, _crk, v6, _i2v6, p6, _i2p6, v7, p7, sp) =
            eval_model_full(&poly, nv, seed, true);
        let (sp_str, i2_str) = match sp {
            Some((tot, rk, i2)) => (format!("{:4}/{:4}", rk, tot), format!("{:5}", i2)),
            None => ("  (h2>65)".to_string(), "  N/A".to_string()),
        };
        println!(
            "{:27} | {:2} | {:3} | {:4} | {:3} | {:3} | {:8} | {:8} | {:8} | {:8} | {:20} | {}",
            label, nv, h2, stab, orb, hrk, v6, p6, v7, p7, sp_str, i2_str
        );
    }

    println!("\nDone in {:.2}s", t0.elapsed().as_secs_f64());
}
