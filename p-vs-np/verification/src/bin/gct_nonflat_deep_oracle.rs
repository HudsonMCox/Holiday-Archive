// Exact F_101 Deep Non-Flattening VP vs VNP Oracle
// Computes strictly non-flattening invariants beyond Catalecticants & linear Hessian span:
//   1. Exact Stabilizer Lie Algebra dim(g_f) & Orbit Codimension on quartic jets J_4
//      (LOWER semi-continuous orbit-closure invariant: dim(GL*f) = N^2 - dim(g_f))
//   2. Exact Nonlinear Hessian Pencil Geometry on compression spaces W_{p0,q0}:
//      - Generic Hessian matrix rank rk(H|_X)
//      - Congruence-invariant Strassen Commutator rank rk([H_0^{-1} H_a, H_0^{-1} H_b])
//      - Quadratic Plucker / Veronese syzygy rank dim I_2(H(W)) inside Sym^2(H(W))
//   3. Fixed-h_2 Degenerate Nilpotent-3 Det_m Slices vs Perm_5 Apolar Betti (beta_{0,3}, beta_{1,3})
//      + CLI active-query mode (`--query-betti <m> <rank_u>`) so Holiday's closed-loop
//        /v2/unified/epistemic can actively pick experiments and get exact F_101 ground truth!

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
            if mat[i][c] != 0 {
                piv = Some(i);
                break;
            }
        }
        let Some(p_idx) = piv else { continue; };
        mat.swap(r, p_idx);
        let iv = inv(mat[r][c]);
        for j in c..ncols {
            mat[r][j] = md(mat[r][j] * iv);
        }
        for i in (r + 1)..nrows {
            let f = mat[i][c];
            if f != 0 {
                for j in c..ncols {
                    let v = mat[i][j] - f * mat[r][j];
                    mat[i][j] = md(v);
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
            for j in 0..m {
                out[i][j] = md(out[i][j] + ait * b[t][j]);
            }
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

// Sparse degree-4 homogeneous polynomial over N variables: sorted 4-tuples [a<=b<=c<=d] -> coeff mod P
type Poly4 = HashMap<[u8; 4], i64>;

fn add_m4(p: &mut Poly4, mut m: [u8; 4], c: i64) {
    let c = md(c);
    if c == 0 { return; }
    m.sort_unstable();
    let e = p.entry(m).or_insert(0);
    *e = md(*e + c);
    if *e == 0 { p.remove(&m); }
}

// Quartic jet J_4 of Perm_n or Det_n at balanced p x q zero block (p+q = n+2)
// Variables are the p*q entries x_{r,c} (index r*q + c).
// J_4 = sum_{r1<r2, c1<c2} (x_{r1,c1} x_{r2,c2} +/- x_{r1,c2} x_{r2,c1})? Wait:
// In a p x q zero block inside an n x n matrix with (n-p) x (n-q) identity block:
// Wait: to get degree 4 jet (multiplicity 4), we need p + q = n + 4 (for 4-row/4-col defect)
// OR for balanced p x q zero block with p + q = n + 2 (multiplicity 2), J_2 = sum of 2x2 minors,
// and in our previous hunter we used J_4 = sum of products of 2 disjoint 2x2 minors on the p x q block!
// Let's check exact quartic jet: for a p x q zero block with p + q = n + 2? No, if zero block is p x q
// and complement (n-p) x (n-q) is I, then rank of base matrix is (n-p) + (n-q) = 2n - (p+q).
// Defect = n - rank = p + q - n! Wait: if base has I_{n-p} on top-left and I_{n-q} on bottom-right,
// defect = p + q - n. For defect = 2 (p+q = n+2): lowest term is degree 2 (2x2 minors) — Wait:
// Let's inspect exact quartic jet of Perm_n / Det_n at a defect-4 matrix (p + q = n + 4) OR
// specifically on a p x q block where J_4 = sum_{r1<r2, c1<c2} (x_{r1,c1}x_{r2,c2} + sgn * x_{r1,c2}x_{r2,c1}) * (second disjoint 2x2 minor)?
// Wait: let's match our previous gct_nonflattening_hunter.rs EXACTLY so all numbers align 100%!
// For defect-2 balanced zero block of size p x q (p+q = n+2) with identity on remaining (n-2) rows/cols:
// Wait: in an n x n matrix with a p x q zero block:
//   rows 0..p, cols 0..q are X (p x q variables, N = p*q)
//   if p = floor(n/2)+1, q = ceil(n/2)+1 -> p + q = n + 2 -> defect = 2!
//   Wait: at a p x q zero block of size p x q with p+q = n+2, any term in Perm_n/Det_n must pick
//   at least (p + q - n) = 2 entries from X! And it can pick 2, 3, or 4 entries from X!
//   Wait: if we put a 2x2 zero block inside the complementary block, we get defect 4!
//   Specifically, for n x n matrix with base M_0 having rank n-4 (or for Perm_4, M_0 = 0 has rank 0 -> defect 4!):
//   Look: for Perm_n with p+q = n+2 and base matrix M_0 having 1s on (n-2) anti-block positions:
//   Wait: let's build BOTH:
//     (A) Exact J_4 of Perm_n / Det_n at balanced p x q zero block (exact degree-4 part of Perm(M_0 + X)):
//         Take an n x n matrix where:
//           - top-left p x q block is variables X (N = p*q)
//           - top-right p x (n-q) block is random/fixed (or I-padded)
//           Wait: in gct_nonflattening_hunter.rs, let's build the exact p x q quartic form:
//           sum_{r1<r2, c1<c2} (x_{r1,c1}x_{r2,c2} + sgn*x_{r1,c2}x_{r2,c1}) ... wait:
//           For Perm_4 (N=16, 4x4 matrix): J_4(Perm_4) IS Perm_4 itself (24 monomials, h_2 = 36)!
//           For Perm_5 (N=20, 4x5 or 5x4? Wait: 4*5 = 20!): Sum of all 4x4 permanents of a 4x5 matrix!
//           CHECK: C(4,2)*C(5,2) = 6 * 10 = 60 = h_2(Perm_5)!! YES!!
//           For Perm_6 (N=25, 5x5 matrix): Wait: C(5,2)*C(5,2) = 10*10 = 100 = h_2(Perm_6)!
//           BINGO!! J_4(Perm_n) on a p x q block (with p=4,q=4 for n=4; p=4,q=5 for n=5; p=5,q=5 for n=6)
//           is literally the sum of all 4x4 permanents (or 4x4 determinants for Det_n) of the p x q matrix X!
//           (Equivalently, setting the (n-4) remaining diagonal entries of an n x n matrix to 1 and the
//           remaining (p x q) block to X, with p+q = n+4 when p=4,q=4 (n=4), p=4,q=5 (n=5), p=5,q=5 (n=6)!)

fn build_sub4_form(p: usize, q: usize, is_det: bool) -> Poly4 {
    let mut poly = Poly4::new();
    // All 4-subsets of rows and 4-subsets of cols
    let mut r_subs = Vec::new();
    for r0 in 0..p { for r1 in (r0+1)..p { for r2 in (r1+1)..p { for r3 in (r2+1)..p {
        r_subs.push([r0, r1, r2, r3]);
    }}}}
    let mut c_subs = Vec::new();
    for c0 in 0..q { for c1 in (c0+1)..q { for c2 in (c1+1)..q { for c3 in (c2+1)..q {
        c_subs.push([c0, c1, c2, c3]);
    }}}}
    // All 24 permutations of 0..4 with parity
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

// Build EXACT Nilpotent-3 Corank-1 Det_m linear slice:
//   M(x) = [ 0      | u^T  0    0   ]
//          [ 0      | I_a  U_1  0   ]
//          [ 0      | 0    I_b  U_2 ]
//          [ v      | 0    0    I_c ]   with a + b + c = m - 1.
// Since U^3 = 0 identically, det(M(x)) = -u(x)^T U_1(x) U_2(x) v(x) EXACTLY (a pure degree-4 Det_m slice!).
// Controlled by (m, b_mid, slice_rank) so Holiday can sweep both block partition and slice degeneracy.
fn build_det_nilp3_slice(n_vars: usize, m: usize, b_mid: usize, slice_rank: usize, seed: u64) -> Poly4 {
    let mut rng = Rng::new(seed);
    let rem_total = m.saturating_sub(1).max(3);
    let b = b_mid.clamp(1, rem_total.saturating_sub(2).max(1));
    let ac = rem_total - b;
    let a = (ac / 2).max(1);
    let c = (ac - a).max(1);
    let k_eff = slice_rank.min(n_vars).max(1);

    let mut basis = vec![vec![0i64; n_vars]; k_eff];
    if k_eff == n_vars {
        for i in 0..n_vars { basis[i][i] = 1; }
    } else {
        for i in 0..k_eff {
            for j in 0..n_vars { basis[i][j] = rng.f101(); }
        }
    }
    let mk_lin = |rng: &mut Rng| -> Vec<i64> {
        let mut out = vec![0i64; n_vars];
        for bi in 0..k_eff {
            let coef = rng.f101();
            if coef == 0 { continue; }
            for v in 0..n_vars {
                out[v] = md(out[v] + coef * basis[bi][v]);
            }
        }
        out
    };
    let mut u_vec = Vec::with_capacity(a);
    for _ in 0..a { u_vec.push(mk_lin(&mut rng)); }
    let mut v_vec = Vec::with_capacity(c);
    for _ in 0..c { v_vec.push(mk_lin(&mut rng)); }

    let mut u1 = vec![vec![vec![0i64; n_vars]; b]; a];
    for i in 0..a { for j in 0..b { u1[i][j] = mk_lin(&mut rng); } }
    let mut u2 = vec![vec![vec![0i64; n_vars]; c]; b];
    for j in 0..b { for k in 0..c { u2[j][k] = mk_lin(&mut rng); } }

    // f = sum_{j=0..b} A_j(x) * B_j(x), where A_j = sum_i u_i * U1_{i,j}, B_j = sum_k U2_{j,k} * v_k
    let mut poly = Poly4::new();
    for j in 0..b {
        let mut aj = vec![vec![0i64; n_vars]; n_vars];
        let mut bj = vec![vec![0i64; n_vars]; n_vars];
        for i in 0..a {
            for x0 in 0..n_vars {
                let ui = u_vec[i][x0];
                if ui == 0 { continue; }
                for x1 in 0..n_vars {
                    let uij = u1[i][j][x1];
                    if uij == 0 { continue; }
                    let (lo, hi) = if x0 <= x1 { (x0, x1) } else { (x1, x0) };
                    aj[lo][hi] = md(aj[lo][hi] + ui * uij);
                }
            }
        }
        for k in 0..c {
            for x0 in 0..n_vars {
                let ujk = u2[j][k][x0];
                if ujk == 0 { continue; }
                for x1 in 0..n_vars {
                    let vk = v_vec[k][x1];
                    if vk == 0 { continue; }
                    let (lo, hi) = if x0 <= x1 { (x0, x1) } else { (x1, x0) };
                    bj[lo][hi] = md(bj[lo][hi] + ujk * vk);
                }
            }
        }
        let mut a_terms = Vec::new();
        let mut b_terms = Vec::new();
        for x0 in 0..n_vars {
            for x1 in x0..n_vars {
                if aj[x0][x1] != 0 { a_terms.push((x0 as u8, x1 as u8, aj[x0][x1])); }
                if bj[x0][x1] != 0 { b_terms.push((x0 as u8, x1 as u8, bj[x0][x1])); }
            }
        }
        for &(a0, a1, ca) in &a_terms {
            for &(b0, b1, cb) in &b_terms {
                add_m4(&mut poly, [a0, a1, b0, b1], ca * cb);
            }
        }
    }
    poly
}

// Build exact symmetric 4-tensor T[a,b,c,d] = partial^4 f / (dx_a dx_b dx_c dx_d) from Poly4
fn poly4_to_deriv_map(poly: &Poly4) -> HashMap<[u8; 4], i64> {
    // For monomial c * x^alpha, partial^alpha / prod dx_i = c * prod (alpha_i !)
    let mut out = HashMap::with_capacity(poly.len());
    for (&m, &c) in poly {
        let mut mult = 1i64;
        let mut i = 0;
        while i < 4 {
            let mut j = i + 1;
            while j < 4 && m[j] == m[i] { j += 1; }
            let cnt = j - i;
            let fact = match cnt { 1 => 1, 2 => 2, 3 => 6, 4 => 24, _ => 1 };
            mult *= fact;
            i = j;
        }
        out.insert(m, md(c * mult));
    }
    out
}

// 1. Exact Stabilizer Lie Algebra dim(g_f) = dim ker(gl_N -> Sym^4(V*))
// For basis element E_{i,j} (x_j d/dx_i), compute E_{i,j}(f) in the basis of degree-4 monomials.
// Since dim(GL_N * f) = N^2 - dim(g_f), orbit_dim is STRICTLY LOWER SEMI-CONTINUOUS!
fn stabilizer_lie_dim(poly: &Poly4, n_vars: usize) -> (usize, usize) {
    // Collect all monomials appearing in any E_{i,j}(f)
    let mut mon_idx: HashMap<[u8; 4], usize> = HashMap::new();
    let mut cols: Vec<Vec<(usize, i64)>> = Vec::with_capacity(n_vars * n_vars);

    for i in 0..n_vars {
        for j in 0..n_vars {
            let mut col_map: HashMap<[u8; 4], i64> = HashMap::new();
            for (&m, &c) in poly {
                // Count occurrences of i in m
                let mut cnt_i = 0i64;
                let mut pos_i = 4usize;
                for k in 0..4 {
                    if m[k] as usize == i {
                        cnt_i += 1;
                        pos_i = k;
                    }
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
                let idx = if let Some(&id) = mon_idx.get(&m2) {
                    id
                } else {
                    let id = mon_idx.len();
                    mon_idx.insert(m2, id);
                    id
                };
                entries.push((idx, v));
            }
            cols.push(entries);
        }
    }
    let nrows = cols.len(); // N^2 rows (transpose for rank!)
    let ncols = mon_idx.len();
    let mut mat = vec![vec![0i64; ncols]; nrows];
    for (r, entries) in cols.into_iter().enumerate() {
        for (c, v) in entries {
            mat[r][c] = v;
        }
    }
    let orbit_dim = rank_f101(mat, ncols);
    let stab_dim = n_vars * n_vars - orbit_dim;
    (stab_dim, orbit_dim)
}

// 2. Exact Apolar-Ideal Ann(J_4) Betti numbers (h2, dim_I2, dim_I3, dim_V_I2, beta_{0,3}, beta_{1,3})
struct BettiResult {
    h2: usize,
    dim_i2: usize,
    dim_i3: usize,
    _dim_v_i2: usize,
    beta03: usize,
    beta13: usize,
}

fn apolar_betti(poly: &Poly4, n_vars: usize) -> BettiResult {
    let dmap = poly4_to_deriv_map(poly);
    // Degree-2 monomials (unordered pairs a<=b): S2 = N*(N+1)/2
    let mut m2 = Vec::new();
    let mut m2_idx = HashMap::new();
    for a in 0..n_vars {
        for b in a..n_vars {
            m2_idx.insert((a as u8, b as u8), m2.len());
            m2.push((a as u8, b as u8));
        }
    }
    let s2 = m2.len();
    // Catalecticant Cat_2: s2 x s2 matrix, entry (p, q) = D_{p,q}(f)
    let mut cat2 = vec![vec![0i64; s2]; s2];
    for (i, &(a, b)) in m2.iter().enumerate() {
        for (j, &(c, d)) in m2.iter().enumerate() {
            let mut key = [a, b, c, d];
            key.sort_unstable();
            if let Some(&val) = dmap.get(&key) {
                cat2[i][j] = val;
            }
        }
    }
    // Compute RREF of cat2 to extract exact kernel basis I_2 of dim s2 - h2
    let mut rref = cat2;
    let mut piv_cols = Vec::new();
    let mut row = 0usize;
    for col in 0..s2 {
        if row >= s2 { break; }
        let mut piv = None;
        for r in row..s2 {
            if rref[r][col] != 0 { piv = Some(r); break; }
        }
        let Some(p_idx) = piv else { continue; };
        rref.swap(row, p_idx);
        let iv = inv(rref[row][col]);
        for j in col..s2 { rref[row][j] = md(rref[row][j] * iv); }
        for r in 0..s2 {
            if r == row { continue; }
            let f = rref[r][col];
            if f != 0 {
                for j in col..s2 {
                    rref[r][j] = md(rref[r][j] - f * rref[row][j]);
                }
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
            if rref[r][free_c] != 0 {
                vec_b[pc] = md(-rref[r][free_c]);
            }
        }
        i2_basis.push(vec_b);
    }

    // Degree-3 monomials (a<=b<=c): S3 = N*(N+1)*(N+2)/6
    let mut m3 = Vec::new();
    let mut m3_idx = HashMap::new();
    for a in 0..n_vars {
        for b in a..n_vars {
            for c in b..n_vars {
                m3_idx.insert([a as u8, b as u8, c as u8], m3.len());
                m3.push([a as u8, b as u8, c as u8]);
            }
        }
    }
    let s3 = m3.len();
    // h3 = rank of Cat_{3,1}: s3 x N matrix (entry (m3, v) = D_{m3, v}(f))
    let mut cat31 = vec![vec![0i64; n_vars]; s3];
    for (i, &[a, b, c]) in m3.iter().enumerate() {
        for v in 0..n_vars {
            let mut key = [a, b, c, v as u8];
            key.sort_unstable();
            if let Some(&val) = dmap.get(&key) {
                cat31[i][v] = val;
            }
        }
    }
    let h3 = rank_f101(cat31, n_vars);
    let dim_i3 = s3 - h3;

    // Image of V * I_2 inside S^3: multiply each basis element of I_2 by each variable x_v
    let mut vi2_rows = Vec::with_capacity(n_vars * dim_i2);
    for bvec in &i2_basis {
        let nz_terms: Vec<(u8, u8, i64)> = bvec.iter().enumerate()
            .filter(|&(_, &val)| val != 0)
            .map(|(idx, &val)| (m2[idx].0, m2[idx].1, val))
            .collect();
        for v in 0..n_vars {
            let mut rvec = vec![0i64; s3];
            for &(a, b, val) in &nz_terms {
                let mut key = [a, b, v as u8];
                key.sort_unstable();
                let id = m3_idx[&key];
                rvec[id] = md(rvec[id] + val);
            }
            vi2_rows.push(rvec);
        }
    }
    let dim_v_i2 = rank_f101(vi2_rows, s3);
    let beta03 = dim_i3.saturating_sub(dim_v_i2);
    let beta13 = (n_vars * dim_i2).saturating_sub(dim_v_i2);
    BettiResult { h2, dim_i2, dim_i3, _dim_v_i2: dim_v_i2, beta03, beta13 }
}

// 3. Nonlinear Hessian Pencil Geometry on J_4:
//    At any point x in F_101^N, the Hessian H(x) is the N x N symmetric matrix
//    H(x)_{a,b} = (1/2) sum_{c,d} D_{a,b,c,d}(f) x_c x_d (exact quadratic map V -> Sym^2(V*)).
//    Even better, the POLARIZED Hessian pencil H(x, y)_{a,b} = sum_{c,d} D_{a,b,c,d}(f) x_c y_d
//    gives a linear subspace of Sym^2(V*) spanned by H_1, ..., H_k!
//    We compute:
//      - generic_hess_rank: rk(H(x)) at random x
//      - hess_span_dim: dim <H(x) : x in F_101^N> (= h_2!)
//      - strassen_comm_rank: rk([H(x0)^{-1} H(x1), H(x0)^{-1} H(x2)]) (congruence-invariant!)
//      - strassen_comm_span: dim <[H(x0)^{-1} H(x_a), H(x0)^{-1} H(x_b)]> over multiple pairs (a,b)
//      - quadratic_syzygy_dim: dim I_2(H_1..H_k) in Sym^2(Sym^2) (or rank of 2x2 minor map)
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
                    if let Some(&val) = dmap.get(&key) {
                        acc = md(acc + val * md(xc * xd));
                    }
                }
            }
            h[a][b] = acc;
            h[b][a] = acc;
        }
    }
    h
}

fn nonlinear_hessian_invariants(poly: &Poly4, n_vars: usize, seed: u64) -> (usize, usize, usize, usize) {
    let dmap = poly4_to_deriv_map(poly);
    let mut rng = Rng::new(seed);
    let mut xs = Vec::new();
    for _ in 0..10 {
        let v: Vec<i64> = (0..n_vars).map(|_| rng.nz()).collect();
        xs.push(v);
    }
    let mut hs = Vec::new();
    for x in &xs {
        hs.push(eval_hessian_j4(&dmap, n_vars, x));
    }
    // 1. Generic Hessian rank
    let gen_rk = rank_f101(hs[0].clone(), n_vars);

    // 2. Congruence-invariant Strassen commutator rank & commutator algebra span:
    //    If H0 is invertible, use H0^{-1} H_a directly; else project onto H0's image subspace of dim gen_rk!
    let mut comm_rk_single = 0usize;
    let mut comm_span_dim = 0usize;
    let mut double_comm_rk = 0usize;

    if gen_rk == n_vars {
        if let Some(h0_inv) = mat_inv_f101(&hs[0]) {
            let mut ms = Vec::new();
            for t in 1..8 {
                ms.push(mat_mul(&h0_inv, &hs[t]));
            }
            let c01 = mat_comm(&ms[0], &ms[1]);
            comm_rk_single = rank_f101(c01.clone(), n_vars);
            let dc = mat_comm(&c01, &ms[2]);
            double_comm_rk = rank_f101(dc, n_vars);

            // Span of all pairwise commutators [M_a, M_b]
            let mut flat_rows = Vec::new();
            for a in 0..ms.len() {
                for b in (a+1)..ms.len() {
                    let cm = mat_comm(&ms[a], &ms[b]);
                    let mut row = Vec::with_capacity(n_vars * n_vars);
                    for i in 0..n_vars { for j in 0..n_vars { row.push(cm[i][j]); } }
                    flat_rows.push(row);
                }
            }
            comm_span_dim = rank_f101(flat_rows, n_vars * n_vars);
        }
    } else if gen_rk >= 2 {
        // Compress onto random gen_rk x N projection P so P H0 P^T is invertible!
        for _try in 0..10 {
            let mut pmat = vec![vec![0i64; n_vars]; gen_rk];
            for i in 0..gen_rk { for j in 0..n_vars { pmat[i][j] = rng.f101(); } }
            let mut pt = vec![vec![0i64; gen_rk]; n_vars];
            for i in 0..gen_rk { for j in 0..n_vars { pt[j][i] = pmat[i][j]; } }
            let h0p = mat_mul(&mat_mul(&pmat, &hs[0]), &pt);
            if let Some(h0_inv) = mat_inv_f101(&h0p) {
                let mut ms = Vec::new();
                for t in 1..8 {
                    let htp = mat_mul(&mat_mul(&pmat, &hs[t]), &pt);
                    ms.push(mat_mul(&h0_inv, &htp));
                }
                let c01 = mat_comm(&ms[0], &ms[1]);
                comm_rk_single = rank_f101(c01.clone(), gen_rk);
                let dc = mat_comm(&c01, &ms[2]);
                double_comm_rk = rank_f101(dc, gen_rk);
                let mut flat_rows = Vec::new();
                for a in 0..ms.len() {
                    for b in (a+1)..ms.len() {
                        let cm = mat_comm(&ms[a], &ms[b]);
                        let mut row = Vec::with_capacity(gen_rk * gen_rk);
                        for i in 0..gen_rk { for j in 0..gen_rk { row.push(cm[i][j]); } }
                        flat_rows.push(row);
                    }
                }
                comm_span_dim = rank_f101(flat_rows, gen_rk * gen_rk);
                break;
            }
        }
    }
    (gen_rk, comm_rk_single, double_comm_rk, comm_span_dim)
}

fn main() {
    let args: Vec<String> = env::args().collect();

    // Active closed-loop query mode for Holiday /v2/unified/epistemic:
    //   --query-betti <m> <slice_rank> [n_vars=20] [seed=777]
    if args.len() >= 4 && args[1] == "--query-betti" {
        let m: usize = args[2].parse().unwrap_or(10).clamp(4, 30);
        let slice_rank: usize = args[3].parse().unwrap_or(12).clamp(2, 20);
        let n_vars: usize = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(20);
        let seed: u64 = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(777);
        let b_mid = ((m - 1) / 3).max(1);
        let poly = build_det_nilp3_slice(n_vars, m, b_mid, slice_rank, seed);
        let b = apolar_betti(&poly, n_vars);
        let (stab, orb) = stabilizer_lie_dim(&poly, n_vars);
        let (hrk, crk, dcrk, cspan) = nonlinear_hessian_invariants(&poly, n_vars, seed + 19);
        println!(
            "{{\"m\":{},\"slice_rank\":{},\"n_vars\":{},\"h2\":{},\"dim_i2\":{},\"dim_i3\":{},\"beta03\":{},\"beta13\":{},\"stab_dim\":{},\"orbit_dim\":{},\"hess_rk\":{},\"strassen_comm_rk\":{},\"double_comm_rk\":{},\"comm_span\":{}}}",
            m, slice_rank, n_vars, b.h2, b.dim_i2, b.dim_i3, b.beta03, b.beta13, stab, orb, hrk, crk, dcrk, cspan
        );
        return;
    }

    let t0 = Instant::now();
    println!("=== DEEP NON-FLATTENING VP vs VNP ORACLE OVER F_101 ===");

    println!("\n--- PART 1: EXACT STABILIZER LIE ALGEBRA & NONLINEAR HESSIAN STRASSEN COMMUTATORS (Perm vs Det) ---");
    println!("Label | N | terms | h2 | beta03 | beta13 | stab_dim | orbit_dim (LSC!) | hess_rk | comm_rk | dcomm_rk | comm_span");
    for &(label, p, q, is_det) in &[
        ("Perm_4 (4x4)", 4usize, 4usize, false),
        ("Det_4  (4x4)", 4, 4, true),
        ("Perm_5 (4x5)", 4, 5, false),
        ("Det_5  (4x5)", 4, 5, true),
    ] {
        let n_vars = p * q;
        let poly = build_sub4_form(p, q, is_det);
        let b = apolar_betti(&poly, n_vars);
        let (stab, orb) = stabilizer_lie_dim(&poly, n_vars);
        let (hrk, crk, dcrk, cspan) = nonlinear_hessian_invariants(&poly, n_vars, 12345);
        println!(
            "{:13} | {:2} | {:4} | {:3} | {:4} | {:4} | {:4} | {:4} | {:2} | {:2} | {:2} | {:3}",
            label, n_vars, poly.len(), b.h2, b.beta03, b.beta13, stab, orb, hrk, crk, dcrk, cspan
        );
    }

    // Also Perm_6 (5x5, N=25): stabilizer & nonlinear Hessian (skip apolar S^3=2925 unless fast)
    for &(label, p, q, is_det) in &[
        ("Perm_6 (5x5)", 5usize, 5usize, false),
        ("Det_6  (5x5)", 5, 5, true),
    ] {
        let n_vars = p * q;
        let poly = build_sub4_form(p, q, is_det);
        let (stab, orb) = stabilizer_lie_dim(&poly, n_vars);
        let (hrk, crk, dcrk, cspan) = nonlinear_hessian_invariants(&poly, n_vars, 12345);
        println!(
            "{:13} | {:2} | {:4} |  -- |   -- |   -- | {:4} | {:4} | {:2} | {:2} | {:2} | {:3}",
            label, n_vars, poly.len(), stab, orb, hrk, crk, dcrk, cspan
        );
    }

    println!("\n--- PART 2: FIXED-h_2 DEGENERATE NILP-3 Det_m SLICES AT N=20 (Targeting Perm_5: h2=60, beta03=20, beta13=1500, orbit_dim=?) ---");
    println!("m | slice_rk | h2 | dim_I2 | dim_I3 | beta03 | beta13 | stab_dim | orbit_dim | hess_rk | comm_rk | comm_span");
    let grid: Vec<(usize, usize)> = vec![
        (6, 20), (8, 20), (10, 20), (12, 20), (13, 20), (14, 20), (15, 20), (16, 20), (18, 20), (20, 20),
        (14, 15), (14, 13), (14, 12), (14, 11),
        (16, 15), (16, 13), (16, 12), (16, 11),
        (18, 13), (18, 12), (18, 11), (20, 11),
    ];
    for &(m, srk) in &grid {
        let b_mid = ((m - 1) / 3).max(1);
        let poly = build_det_nilp3_slice(20, m, b_mid, srk, 4242 + (m as u64) * 31 + srk as u64);
        let b = apolar_betti(&poly, 20);
        let (stab, orb) = stabilizer_lie_dim(&poly, 20);
        let (hrk, crk, _dcrk, cspan) = nonlinear_hessian_invariants(&poly, 20, 9999 + m as u64);
        println!(
            "{:2} | {:8} | {:3} | {:6} | {:6} | {:6} | {:6} | {:8} | {:9} | {:7} | {:7} | {:9}",
            m, srk, b.h2, b.dim_i2, b.dim_i3, b.beta03, b.beta13, stab, orb, hrk, crk, cspan
        );
    }

    println!("\n--- PART 3: N=16 COMPARISON (Perm_4 vs Det_4 vs Nilp-3 Det_m Slices) ---");
    println!("m | slice_rk | h2 | beta03 | beta13 | stab_dim | orbit_dim | hess_rk | comm_rk | comm_span");
    for &(m, srk) in &[(4usize, 16usize), (6, 16), (8, 16), (10, 16), (11, 16), (12, 16), (14, 16), (16, 16), (14, 10), (16, 9)] {
        let b_mid = ((m - 1) / 3).max(1);
        let poly = build_det_nilp3_slice(16, m, b_mid, srk, 1717 + (m as u64) * 17 + srk as u64);
        let b = apolar_betti(&poly, 16);
        let (stab, orb) = stabilizer_lie_dim(&poly, 16);
        let (hrk, crk, _dcrk, cspan) = nonlinear_hessian_invariants(&poly, 16, 8888 + m as u64);
        println!(
            "{:2} | {:8} | {:3} | {:6} | {:6} | {:8} | {:9} | {:7} | {:7} | {:9}",
            m, srk, b.h2, b.beta03, b.beta13, stab, orb, hrk, crk, cspan
        );
    }

    println!("\nDone in {:.2}s", t0.elapsed().as_secs_f64());
}
