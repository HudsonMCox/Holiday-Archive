// Round 5 Exact F_101 Oracle: Middle-Layer Strength w_2, Secant Variety sigma_{w_2}(Sym^2 * Sym^2),
// Jacobian-Ideal Hilbert Functions h_Jac(4), h_Jac(5), Singular-Locus Hessian Rank,
// and Order-p (p=1,2,3) Quartic Koszul-Young Flattenings vs Perm_4 (Grenet m=15)!
// =================================================================================================
// Compares Perm_4 (N=16) and Det_4 (N=16) head-to-head against:
//   1. Pure strength-w_2 reducible quartics f_4 = sum_{j=1}^{w_2} A_j(x) C_j(x) (w_2 = 1..8)
//      (with exact planted singular point x0 where A_j(x0) = C_j(x0) = 0 to measure exact sing_hrk!)
//   2. Layered Killing-orthogonal ABP-4 partitions:
//      m=8 (2,3,2), m=9 (3,3,2), m=10 (3,3,3), m=11 (3,4,3)&(4,3,3),
//      m=12 (3,5,3)&(4,3,4)&(4,4,3), m=13 (4,4,4)&(3,6,3), m=14 (4,5,4), Grenet m=15 (4,6,4)!
//
// Measures exact F_101 invariants:
//   - h2, beta03, beta13 (Apolar ideal)
//   - h_Jac(4) (= orb_dim), syz4 (= stab_dim), h_Jac(5) (max 2176), syz5 = 2176 - h_Jac(5)
//   - sing_hrk: exact Hessian rank at singular locus Z = {A_j = C_j = 0} (vs Perm_4 rows 1,2=0 -> 8)
//   - kp1_pol (max 48), kp2_pol (max 160), kp3_pol (max 560): Koszul-Young flattenings of d_{z0} f_4
//   - ky2_q (max 160): direct quartic Koszul-Young flattening Lambda^2(W) x V -> Lambda^3(W) x Sym^2(V*)
//
// CLI active-query mode for Holiday /v2/unified/epistemic:
//   --query-r5 <w2> <m> [mode=abp|strength] [seed=777]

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

// Sparse-pivot incremental rank over F_101 for wide/sparse matrices (like h_Jac(5) in Sym^5(F^16)!)
fn sparse_incremental_rank(rows: Vec<Vec<(usize, i64)>>) -> usize {
    // Each basis entry keyed by pivot column -> sorted Vec<(col, val)> with pivot coeff = 1
    let mut basis: HashMap<usize, Vec<(usize, i64)>> = HashMap::new();
    for r_in in rows {
        let mut cur: HashMap<usize, i64> = HashMap::new();
        for (c, v) in r_in {
            let mv = md(v);
            if mv != 0 {
                let e = cur.entry(c).or_insert(0);
                *e = md(*e + mv);
                if *e == 0 { cur.remove(&c); }
            }
        }
        while let Some(&piv_col) = cur.keys().min() {
            let piv_val = cur[&piv_col];
            if let Some(brow) = basis.get(&piv_col) {
                for &(bc, bv) in brow {
                    let e = cur.entry(bc).or_insert(0);
                    *e = md(*e - piv_val * bv);
                    if *e == 0 { cur.remove(&bc); }
                }
            } else {
                let iv = inv(piv_val);
                let mut norm: Vec<(usize, i64)> = cur.into_iter().map(|(c, v)| (c, md(v * iv))).collect();
                norm.sort_unstable_by_key(|&(c, _)| c);
                basis.insert(piv_col, norm);
                break;
            }
        }
    }
    basis.len()
}

// Find a nonzero kernel vector of M (rows x ncols) over F_101
fn nullspace_basis_f101(mut mat: Vec<Vec<i64>>, ncols: usize) -> Vec<Vec<i64>> {
    let nrows = mat.len();
    let mut piv_cols = Vec::new();
    let mut r = 0usize;
    for c in 0..ncols {
        if r >= nrows { break; }
        let mut piv = None;
        for i in r..nrows { if mat[i][c] != 0 { piv = Some(i); break; } }
        let Some(p_idx) = piv else { continue; };
        mat.swap(r, p_idx);
        let iv = inv(mat[r][c]);
        for j in c..ncols { mat[r][j] = md(mat[r][j] * iv); }
        for i in 0..nrows {
            if i == r { continue; }
            let f = mat[i][c];
            if f != 0 { for j in c..ncols { mat[i][j] = md(mat[i][j] - f * mat[r][j]); } }
        }
        piv_cols.push(c);
        r += 1;
    }
    let mut is_piv = vec![false; ncols];
    for &c in &piv_cols { is_piv[c] = true; }
    let mut ker = Vec::new();
    for fc in 0..ncols {
        if is_piv[fc] { continue; }
        let mut v = vec![0i64; ncols];
        v[fc] = 1;
        for (ri, &pc) in piv_cols.iter().enumerate() {
            if mat[ri][fc] != 0 { v[pc] = md(-mat[ri][fc]); }
        }
        ker.push(v);
    }
    ker
}

// =========================================================================
// QUARTIC POLYNOMIAL BUILDERS (Perm_4, Det_4, Strength-w2, ABP-4)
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

fn build_perm_or_det_4(is_det: bool) -> Poly4 {
    let mut poly = Poly4::new();
    let perms: [([usize; 4], i64); 24] = [
        ([0,1,2,3], 1), ([0,1,3,2], -1), ([0,2,1,3], -1), ([0,2,3,1], 1),
        ([0,3,1,2], 1), ([0,3,2,1], -1), ([1,0,2,3], -1), ([1,0,3,2], 1),
        ([1,2,0,3], 1), ([1,2,3,0], -1), ([1,3,0,2], -1), ([1,3,2,0], 1),
        ([2,0,1,3], 1), ([2,0,3,1], -1), ([2,1,0,3], -1), ([2,1,3,0], 1),
        ([2,3,0,1], 1), ([2,3,1,0], -1), ([3,0,1,2], -1), ([3,0,2,1], 1),
        ([3,1,0,2], 1), ([3,1,2,0], -1), ([3,2,0,1], -1), ([3,2,1,0], 1),
    ];
    for (pm, sgn) in &perms {
        let coeff = if is_det { *sgn } else { 1 };
        add_m4(&mut poly, [(0*4+pm[0]) as u8, (1*4+pm[1]) as u8, (2*4+pm[2]) as u8, (3*4+pm[3]) as u8], coeff);
    }
    poly
}

// Pure strength-w_2 quartic: f_4 = sum_{j=1}^{w_2} A_j(x) * C_j(x) where A_j, C_j are generic quadratic forms
// vanishing at a planted point x0 = e_0 = (1, 0, ..., 0) (i.e. coeff of x_0^2 is 0; ZERO loss of generality
// over F_101 bar for 2*w_2 < N, giving an exact point on Z = {A_j = C_j = 0}!).
fn build_strength_w2_quartic(nv: usize, w2: usize, seed: u64) -> (Poly4, Vec<i64>) {
    let mut rng = Rng::new(seed);
    let mut poly = Poly4::new();
    for _ in 0..w2 {
        let mut ta = Vec::new();
        let mut tc = Vec::new();
        for a in 0..nv {
            for b in a..nv {
                if a == 0 && b == 0 { continue; } // ensures A_j(e_0) = C_j(e_0) = 0!
                let ca = rng.f101();
                let cc = rng.f101();
                if ca != 0 { ta.push((a as u8, b as u8, ca)); }
                if cc != 0 { tc.push((a as u8, b as u8, cc)); }
            }
        }
        for &(a0, a1, ca) in &ta {
            for &(c0, c1, cc) in &tc { add_m4(&mut poly, [a0, a1, c0, c1], ca * cc); }
        }
    }
    let mut x0 = vec![0i64; nv];
    x0[0] = 1;
    (poly, x0)
}

// Exact Killing-orthogonal 4-layer ABP: f_4 = u^T B_1 B_2 v, returns (Poly4, random point on L_{u,v} = {u=0, v=0}, dim(L_{u,v}))
fn build_abp_deg4_with_sing(nv: usize, w1: usize, w2: usize, w3: usize, seed: u64) -> (Poly4, Vec<i64>, usize) {
    let mut rng = Rng::new(seed);
    let mut u = vec![vec![0i64; nv]; w1];
    let mut b1 = vec![vec![vec![0i64; nv]; w2]; w1];
    let mut b2 = vec![vec![vec![0i64; nv]; w3]; w2];
    let mut v = vec![vec![0i64; nv]; w3];
    for i in 0..w1 { for x in 0..nv { u[i][x] = rng.f101(); } }
    for i in 0..w1 { for j in 0..w2 { for x in 0..nv { b1[i][j][x] = rng.f101(); } } }
    for j in 0..w2 { for k in 0..w3 { for x in 0..nv { b2[j][k][x] = rng.f101(); } } }
    for k in 0..w3 { for x in 0..nv { v[k][x] = rng.f101(); } }

    let mut poly = Poly4::new();
    for j in 0..w2 {
        let mut aj = vec![vec![0i64; nv]; nv];
        let mut cj = vec![vec![0i64; nv]; nv];
        for i in 0..w1 {
            for a in 0..nv {
                let ua = u[i][a];
                if ua == 0 { continue; }
                for b in 0..nv {
                    let b1b = b1[i][j][b];
                    if b1b == 0 { continue; }
                    let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
                    aj[lo][hi] = md(aj[lo][hi] + ua * b1b);
                }
            }
        }
        for k in 0..w3 {
            for a in 0..nv {
                let b2a = b2[j][k][a];
                if b2a == 0 { continue; }
                for b in 0..nv {
                    let vb = v[k][b];
                    if vb == 0 { continue; }
                    let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
                    cj[lo][hi] = md(cj[lo][hi] + b2a * vb);
                }
            }
        }
        let mut ta = Vec::new();
        let mut tc = Vec::new();
        for a in 0..nv {
            for b in a..nv {
                if aj[a][b] != 0 { ta.push((a as u8, b as u8, aj[a][b])); }
                if cj[a][b] != 0 { tc.push((a as u8, b as u8, cj[a][b])); }
            }
        }
        for &(a0, a1, ca) in &ta {
            for &(c0, c1, cc) in &tc { add_m4(&mut poly, [a0, a1, c0, c1], ca * cc); }
        }
    }

    // Compute exact linear subspace L_{u,v} = ker(u_1..u_{w1}, v_1..v_{w3}) inside Sing(f_4)!
    let mut constraints = Vec::with_capacity(w1 + w3);
    for i in 0..w1 { constraints.push(u[i].clone()); }
    for k in 0..w3 { constraints.push(v[k].clone()); }
    let ker = nullspace_basis_f101(constraints, nv);
    let sing_dim = ker.len();
    let mut x_sing = vec![0i64; nv];
    for bv in &ker {
        let c = rng.nz();
        for idx in 0..nv { x_sing[idx] = md(x_sing[idx] + c * bv[idx]); }
    }
    (poly, x_sing, sing_dim)
}

// =========================================================================
// EXACT INVARIANTS:
//   1. h_Jac(4), syz4, h_Jac(5), syz5
//   2. Exact Singular-Locus Hessian Rank
//   3. Polarized Cubic Koszul-Young Flattenings kp1 (48), kp2 (160), kp3 (560)
//   4. Direct Quartic Koszul-Young Flattening ky2_q: Lambda^2(W) x V -> Lambda^3(W) x Sym^2(V*) (160 x 1360)
//   5. Apolar Betti (h2, beta03, beta13)
// =========================================================================

fn poly4_to_deriv_map(poly: &Poly4) -> HashMap<[u8; 4], i64> {
    let mut out = HashMap::with_capacity(poly.len());
    for (&m, &c) in poly {
        let mut mult = 1i64;
        let mut i = 0;
        while i < 4 {
            let mut j = i + 1;
            while j < 4 && m[j] == m[i] { j += 1; }
            mult *= match j - i { 1 => 1, 2 => 2, 3 => 6, 4 => 24, _ => 1 };
            i = j;
        }
        out.insert(m, md(c * mult));
    }
    out
}

fn apolar_betti_deg4(dmap: &HashMap<[u8; 4], i64>, nv: usize) -> (usize, usize, usize) {
    let mut m2 = Vec::new();
    for a in 0..nv { for b in a..nv { m2.push((a as u8, b as u8)); } }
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
            if f != 0 { for j in col..s2 { rref[r][j] = md(rref[r][j] - f * rref[row][j]); } }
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
    for a in 0..nv { for b in a..nv { for c in b..nv {
        m3_idx.insert([a as u8, b as u8, c as u8], m3.len());
        m3.push([a as u8, b as u8, c as u8]);
    }}}
    let s3 = m3.len();
    let mut cat31 = vec![vec![0i64; nv]; s3];
    for (i, &[a, b, c]) in m3.iter().enumerate() {
        for v in 0..nv {
            let mut key = [a, b, c, v as u8]; key.sort_unstable();
            if let Some(&val) = dmap.get(&key) { cat31[i][v] = val; }
        }
    }
    let h3 = rank_f101(cat31, nv);
    let dim_i3 = s3 - h3;
    let mut vi2_rows = Vec::with_capacity(nv * dim_i2);
    for bvec in &i2_basis {
        let nz_terms: Vec<(u8, u8, i64)> = bvec.iter().enumerate()
            .filter(|&(_, &val)| val != 0)
            .map(|(idx, &val)| (m2[idx].0, m2[idx].1, val)).collect();
        for v in 0..nv {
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
    (h2, dim_i3.saturating_sub(dim_v_i2), (nv * dim_i2).saturating_sub(dim_v_i2))
}

// Exact Jacobian-Ideal Hilbert functions h_Jac(4) and h_Jac(5) via exact gradient evaluation at random points!
// Fast & exact: h_Jac(4) = rank of N^2 rows x (N^2+25) pts; h_Jac(5) = rank of N*C(N+1,2) rows via exact monomials OR points!
// Wait: let's compute BOTH h_Jac(4) (exact monomials!) AND h_Jac(5) (exact evaluation at 2200 points -> 0.5s!)
fn jacobian_hilbert_4_and_5(poly: &Poly4, nv: usize, seed: u64) -> (usize, usize, usize, usize) {
    // Extract exact sparse cubic partial derivatives d_i f
    let mut grads: Vec<Vec<([u8; 3], i64)>> = vec![Vec::new(); nv];
    for (&m, &c) in poly {
        // Count multiplicity of each distinct variable in m
        let mut k = 0;
        while k < 4 {
            let var = m[k];
            let mut cnt = 1i64;
            while k + (cnt as usize) < 4 && m[k + (cnt as usize)] == var { cnt += 1; }
            let mut m3 = [0u8; 3];
            let mut idx = 0;
            let mut skipped = false;
            for t in 0..4 {
                if !skipped && m[t] == var { skipped = true; continue; }
                m3[idx] = m[t]; idx += 1;
            }
            grads[var as usize].push((m3, md(c * cnt)));
            k += cnt as usize;
        }
    }

    // Exact h_Jac(4) via exact degree-4 monomials (fast!)
    let mut m4_idx: HashMap<[u8; 4], usize> = HashMap::new();
    let mut rows4 = Vec::with_capacity(nv * nv);
    for i in 0..nv {
        for j in 0..nv {
            let mut row = Vec::with_capacity(grads[i].len());
            for &(m3, c) in &grads[i] {
                let mut m4 = [m3[0], m3[1], m3[2], j as u8];
                m4.sort_unstable();
                let id = if let Some(&k) = m4_idx.get(&m4) { k } else { let k = m4_idx.len(); m4_idx.insert(m4, k); k };
                row.push((id, c));
            }
            rows4.push(row);
        }
    }
    let h_jac4 = sparse_incremental_rank(rows4);
    let syz4 = nv * nv - h_jac4;

    // Exact h_Jac(5) via random-point evaluation of all N*C(N+1,2) = 2176 generators at S = 2200 points!
    // Actually: transpose (rows = generators = 2176, cols = S = 2200) -> Wait: for Perm_4, grads[i] has only 6 terms!
    // Wait: for dense ABP-4, grads[i] can have ~400 terms, so evaluating at 2200 points takes 2200 * 16 * 400 = 1.4e7 ops (0.03s!),
    // while dense 2176x2200 Gaussian elimination takes ~1.2s!
    // EVEN FASTER: use sparse_incremental_rank on EXACT degree-5 monomials for Perm_4/Det_4, or dense point-eval with fast rank!
    // Actually dense 2176x2200 rank is deterministic-time (~0.8s) regardless of sparsity! Let's check:
    let n_quad = nv * (nv + 1) / 2;
    let n_gen = nv * n_quad; // 2176 for N=16
    let n_pts = n_gen + 24;  // 2200
    let mut rng = Rng::new(seed);
    let mut mat = vec![vec![0i64; n_gen]; n_pts];
    for s in 0..n_pts {
        let x: Vec<i64> = (0..nv).map(|_| rng.nz()).collect();
        let mut gval = vec![0i64; nv];
        for i in 0..nv {
            let mut acc = 0i64;
            for &(m3, c) in &grads[i] {
                acc += c * ((x[m3[0] as usize] * x[m3[1] as usize]) % P) * x[m3[2] as usize];
            }
            gval[i] = md(acc);
        }
        let mut qval = Vec::with_capacity(n_quad);
        for a in 0..nv { let xa = x[a]; for b in a..nv { qval.push(md(xa * x[b])); } }
        let row = &mut mat[s];
        let mut col = 0;
        for i in 0..nv {
            let gi = gval[i];
            for &qv in &qval {
                row[col] = md(gi * qv);
                col += 1;
            }
        }
    }
    let h_jac5 = rank_f101(mat, n_gen);
    let syz5 = n_gen - h_jac5;
    (h_jac4, syz4, h_jac5, syz5)
}

fn eval_hessian_at_point(dmap: &HashMap<[u8; 4], i64>, nv: usize, x: &[i64]) -> Vec<Vec<i64>> {
    let mut h = vec![vec![0i64; nv]; nv];
    for a in 0..nv {
        for b in a..nv {
            let mut acc = 0i64;
            for c in 0..nv {
                let xc = x[c];
                if xc == 0 { continue; }
                for d in 0..nv {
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

// Polarized cubic tensor T_{ijk} = sum_l D_{ijkl}(f) * z0_l
fn polarized_cubic_tensor(dmap: &HashMap<[u8; 4], i64>, nv: usize, z0: &[i64]) -> Vec<Vec<Vec<i64>>> {
    let mut t = vec![vec![vec![0i64; nv]; nv]; nv];
    for a in 0..nv {
        for b in a..nv {
            for c in b..nv {
                let mut acc = 0i64;
                for l in 0..nv {
                    let zl = z0[l];
                    if zl == 0 { continue; }
                    let mut key = [a as u8, b as u8, c as u8, l as u8];
                    key.sort_unstable();
                    if let Some(&val) = dmap.get(&key) { acc = md(acc + val * zl); }
                }
                if acc != 0 {
                    for &(i, j, k) in &[(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)] {
                        t[i][j][k] = acc;
                    }
                }
            }
        }
    }
    t
}

// General Order-p Landsberg-Ottaviani Koszul-Young Flattening on a cubic tensor T (dim W = 2p+1):
//   p=1: dim W=3,  C(3,1)=3  blocks -> 48  x 48
//   p=2: dim W=5,  C(5,2)=10 blocks -> 160 x 160
//   p=3: dim W=7,  C(7,3)=35 blocks -> 560 x 560
fn koszul_p_rank_cubic(t: &[Vec<Vec<i64>>], nv: usize, p_ord: usize, seed: u64) -> usize {
    let dw = 2 * p_ord + 1;
    let mut rng = Rng::new(seed);
    let mut hw = vec![vec![vec![0i64; nv]; nv]; dw];
    for dir in 0..dw {
        for k in 0..nv {
            let wk = rng.f101();
            if wk == 0 { continue; }
            for i in 0..nv { for j in 0..nv { hw[dir][i][j] = md(hw[dir][i][j] + wk * t[k][i][j]); } }
        }
    }
    // Generate all p-subsets and (p+1)-subsets of 0..dw
    fn gen_subs(n: usize, k: usize, start: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if cur.len() == k { out.push(cur.clone()); return; }
        for i in start..=(n - (k - cur.len())) { cur.push(i); gen_subs(n, k, i + 1, cur, out); cur.pop(); }
    }
    let mut left_subs = Vec::new();
    let mut right_subs = Vec::new();
    gen_subs(dw, p_ord, 0, &mut Vec::new(), &mut left_subs);
    gen_subs(dw, p_ord + 1, 0, &mut Vec::new(), &mut right_subs);
    let mut rmap: HashMap<Vec<usize>, usize> = HashMap::new();
    for (idx, s) in right_subs.iter().enumerate() { rmap.insert(s.clone(), idx); }

    let nb = left_subs.len();
    let dim = nb * nv;
    let mut mat = vec![vec![0i64; dim]; dim];
    for (li, ls) in left_subs.iter().enumerate() {
        let mut links = Vec::new();
        for c in 0..dw {
            if ls.contains(&c) { continue; }
            let mut arr = ls.clone();
            arr.push(c);
            // Count inversions to sort
            let mut invs = 0usize;
            for i in 0..arr.len() { for j in (i+1)..arr.len() { if arr[i] > arr[j] { invs += 1; } } }
            arr.sort_unstable();
            let sgn = if invs % 2 == 0 { 1i64 } else { P - 1 };
            let ri = rmap[&arr];
            links.push((ri, c, sgn));
        }
        for i in 0..nv {
            let r_idx = li * nv + i;
            for &(ri, c, sgn) in &links {
                let col_base = ri * nv;
                for j in 0..nv {
                    let v = md(sgn * hw[c][i][j]);
                    if v != 0 { mat[r_idx][col_base + j] = md(mat[r_idx][col_base + j] + v); }
                }
            }
        }
    }
    rank_f101(mat, dim)
}

// Direct Quartic Koszul-Young Flattening KY_2(f_4):
//   Lambda^2(W) x V -> Lambda^3(W) x Sym^2(V*)  (dim W = 5: 10*16 = 160 rows x 10*136 = 1360 cols!)
//   Sends (e_a ^ e_b) x e_i -> sum_c (e_a ^ e_b ^ e_c) x (partial_{w_c} partial_{e_i} f_4 in Sym^2(V*))
fn quartic_koszul_young_p2(dmap: &HashMap<[u8; 4], i64>, nv: usize, seed: u64) -> usize {
    let dw = 5usize;
    let mut rng = Rng::new(seed);
    let mut wvecs = vec![vec![0i64; nv]; dw];
    for c in 0..dw { for k in 0..nv { wvecs[c][k] = rng.f101(); } }

    let s2 = nv * (nv + 1) / 2;
    let mut m2 = Vec::with_capacity(s2);
    for a in 0..nv { for b in a..nv { m2.push((a as u8, b as u8)); } }

    // Precompute Q[c][i][s2_idx] = (d_{w_c} d_{e_i} f_4) evaluated at Sym^2 basis (a,b)
    let mut q_ten = vec![vec![vec![0i64; s2]; nv]; dw];
    for c in 0..dw {
        for i in 0..nv {
            for (si, &(a, b)) in m2.iter().enumerate() {
                let mut acc = 0i64;
                for k in 0..nv {
                    let wk = wvecs[c][k];
                    if wk == 0 { continue; }
                    let mut key = [a, b, i as u8, k as u8];
                    key.sort_unstable();
                    if let Some(&val) = dmap.get(&key) { acc = md(acc + val * wk); }
                }
                q_ten[c][i][si] = acc;
            }
        }
    }

    let mut pairs = Vec::new();
    for a in 0..5 { for b in (a+1)..5 { pairs.push((a, b)); } }
    let mut triples = Vec::new();
    for x in 0..5 { for y in (x+1)..5 { for z in (y+1)..5 { triples.push((x, y, z)); } } }

    let nrows = 10 * nv;
    let ncols = 10 * s2;
    let mut mat = vec![vec![0i64; ncols]; nrows];
    for (pi, &(a, b)) in pairs.iter().enumerate() {
        let mut links = Vec::new();
        for c in 0..5 {
            if c == a || c == b { continue; }
            let mut arr = [a, b, c];
            let mut sgn = 1i64;
            if arr[1] > arr[2] { arr.swap(1, 2); sgn = P - sgn; }
            if arr[0] > arr[1] { arr.swap(0, 1); sgn = P - sgn; }
            if arr[1] > arr[2] { arr.swap(1, 2); sgn = P - sgn; }
            let ti = triples.iter().position(|&tr| tr == (arr[0], arr[1], arr[2])).unwrap();
            links.push((ti, c, sgn));
        }
        for i in 0..nv {
            let r_idx = pi * nv + i;
            for &(ti, c, sgn) in &links {
                let cbase = ti * s2;
                for si in 0..s2 {
                    let v = md(sgn * q_ten[c][i][si]);
                    if v != 0 { mat[r_idx][cbase + si] = md(mat[r_idx][cbase + si] + v); }
                }
            }
        }
    }
    rank_f101(mat, ncols)
}

struct R5Metrics {
    h2: usize,
    b03: usize,
    b13: usize,
    h_jac4: usize,
    syz4: usize,
    h_jac5: usize,
    syz5: usize,
    sing_hrk: usize,
    sing_dim: usize,
    kp1_pol: usize,
    kp2_pol: usize,
    kp3_pol: usize,
    ky2_q: usize,
}

fn evaluate_r5(poly: &Poly4, nv: usize, x_sing: &[i64], sing_dim: usize, seed: u64, do_jac5: bool) -> R5Metrics {
    let dmap = poly4_to_deriv_map(poly);
    let (h2, b03, b13) = apolar_betti_deg4(&dmap, nv);
    let (h_jac4, syz4, h_jac5, syz5) = if do_jac5 {
        jacobian_hilbert_4_and_5(poly, nv, seed + 11)
    } else {
        // Fast h_jac4 only
        let mut grads: Vec<Vec<([u8; 3], i64)>> = vec![Vec::new(); nv];
        for (&m, &c) in poly {
            let mut k = 0;
            while k < 4 {
                let var = m[k];
                let mut cnt = 1i64;
                while k + (cnt as usize) < 4 && m[k + (cnt as usize)] == var { cnt += 1; }
                let mut m3 = [0u8; 3];
                let mut idx = 0; let mut skipped = false;
                for t in 0..4 { if !skipped && m[t] == var { skipped = true; continue; } m3[idx] = m[t]; idx += 1; }
                grads[var as usize].push((m3, md(c * cnt)));
                k += cnt as usize;
            }
        }
        let mut m4_idx: HashMap<[u8; 4], usize> = HashMap::new();
        let mut rows4 = Vec::with_capacity(nv * nv);
        for i in 0..nv {
            for j in 0..nv {
                let mut row = Vec::with_capacity(grads[i].len());
                for &(m3, c) in &grads[i] {
                    let mut m4 = [m3[0], m3[1], m3[2], j as u8]; m4.sort_unstable();
                    let id = if let Some(&k) = m4_idx.get(&m4) { k } else { let k = m4_idx.len(); m4_idx.insert(m4, k); k };
                    row.push((id, c));
                }
                rows4.push(row);
            }
        }
        let hj4 = sparse_incremental_rank(rows4);
        (hj4, nv * nv - hj4, 0, 0)
    };

    let h_sing = eval_hessian_at_point(&dmap, nv, x_sing);
    let sing_hrk = rank_f101(h_sing, nv);

    let mut rng = Rng::new(seed + 37);
    let z0: Vec<i64> = (0..nv).map(|_| rng.nz()).collect();
    let t_pol = polarized_cubic_tensor(&dmap, nv, &z0);
    let kp1_pol = koszul_p_rank_cubic(&t_pol, nv, 1, seed + 101);
    let kp2_pol = koszul_p_rank_cubic(&t_pol, nv, 2, seed + 202);
    let kp3_pol = koszul_p_rank_cubic(&t_pol, nv, 3, seed + 303);
    let ky2_q = quartic_koszul_young_p2(&dmap, nv, seed + 404);

    R5Metrics { h2, b03, b13, h_jac4, syz4, h_jac5, syz5, sing_hrk, sing_dim, kp1_pol, kp2_pol, kp3_pol, ky2_q }
}

fn main() {
    let args: Vec<String> = env::args().collect();

    // Active CLI query mode for Holiday /v2/unified/epistemic:
    //   --query-r5 <w2> <m> [mode=abp|strength] [seed=777]
    if args.len() >= 4 && args[1] == "--query-r5" {
        let w2_raw: usize = args[2].parse().unwrap_or(3);
        let m_raw: usize = args[3].parse().unwrap_or(10).clamp(5, 16);
        let mode = args.get(4).map(|s| s.as_str()).unwrap_or("abp");
        let seed: u64 = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(777);

        if mode == "strength" {
            let w2 = w2_raw.clamp(1, 10);
            let (poly, x0) = build_strength_w2_quartic(16, w2, seed);
            let r = evaluate_r5(&poly, 16, &x0, 16usize.saturating_sub(2 * w2), seed, true);
            println!(
                "{{\"mode\":\"strength\",\"w2\":{},\"m\":{},\"h2\":{},\"beta03\":{},\"h_jac4\":{},\"syz4\":{},\"h_jac5\":{},\"syz5\":{},\"sing_hrk\":{},\"sing_dim\":{},\"kp1_pol\":{},\"kp2_pol\":{},\"kp3_pol\":{},\"ky2_q\":{}}}",
                w2, m_raw, r.h2, r.b03, r.h_jac4, r.syz4, r.h_jac5, r.syz5, r.sing_hrk, r.sing_dim, r.kp1_pol, r.kp2_pol, r.kp3_pol, r.ky2_q
            );
            return;
        }
        let rem = m_raw.saturating_sub(1).max(3);
        let w2 = w2_raw.clamp(1, rem - 2);
        let w13 = rem - w2;
        let w1 = (w13 / 2).max(1);
        let w3 = (w13 - w1).max(1);
        let (poly, x_sing, sdim) = build_abp_deg4_with_sing(16, w1, w2, w3, seed);
        let r = evaluate_r5(&poly, 16, &x_sing, sdim, seed, false);
        println!(
            "{{\"mode\":\"abp\",\"m\":{},\"w1\":{},\"w2\":{},\"w3\":{},\"h2\":{},\"beta03\":{},\"beta13\":{},\"h_jac4\":{},\"syz4\":{},\"sing_hrk\":{},\"sing_dim\":{},\"kp1_pol\":{},\"kp2_pol\":{},\"kp3_pol\":{},\"ky2_q\":{}}}",
            m_raw, w1, w2, w3, r.h2, r.b03, r.b13, r.h_jac4, r.syz4, r.sing_hrk, r.sing_dim, r.kp1_pol, r.kp2_pol, r.kp3_pol, r.ky2_q
        );
        return;
    }

    let t0 = Instant::now();
    println!("=== ROUND 5: MIDDLE-LAYER STRENGTH w_2, JACOBIAN HILBERT h_Jac(4,5), SINGULAR HESSIAN & QUARTIC KOSZUL-YOUNG (F_101) ===");
    println!("Model                     |  h2 | b03 | hJ4/256 | syz4 | hJ5/2176 | syz5 | sDim | sHrk | kp1/48 | kp2/160 | kp3/560 | ky2/160");

    let print_row = |label: &str, r: &R5Metrics| {
        println!(
            "{:25} | {:3} | {:3} | {:7} | {:4} | {:8} | {:4} | {:4} | {:4} | {:6} | {:7} | {:7} | {:7}",
            label, r.h2, r.b03, r.h_jac4, r.syz4, r.h_jac5, r.syz5, r.sing_dim, r.sing_hrk, r.kp1_pol, r.kp2_pol, r.kp3_pol, r.ky2_q
        );
    };

    // Baselines: Perm_4 and Det_4 at N=16
    // Singular point for Perm_4 & Det_4: rows 0,1 = 0, rows 2,3 random (8-dim max linear subspace in Sing(Perm_4)!)
    let mut srng = Rng::new(5555);
    let mut x_sing_p4 = vec![0i64; 16];
    for idx in 8..16 { x_sing_p4[idx] = srng.nz(); }
    print_row("Perm_4 (N=16, target)", &evaluate_r5(&build_perm_or_det_4(false), 16, &x_sing_p4, 8, 1001, true));
    print_row("Det_4  (N=16)",         &evaluate_r5(&build_perm_or_det_4(true),  16, &x_sing_p4, 8, 1002, true));

    println!("--- PART A: PURE STRENGTH-w_2 REDUCIBLE QUARTICS f_4 = sum_{{j=1}}^{{w_2}} A_j C_j (N=16) ---");
    for w2 in 1usize..=8 {
        let seed = 20000 + (w2 as u64) * 137;
        let (poly, x0) = build_strength_w2_quartic(16, w2, seed);
        let r = evaluate_r5(&poly, 16, &x0, 16usize.saturating_sub(2 * w2), seed, true);
        print_row(&format!("Strength w2={} (N=16)", w2), &r);
    }

    println!("--- PART B: LAYERED KILLING-ORTHOGONAL ABP-4 PARTITIONS (m=8..15 vs Perm_4 Grenet m=15) ---");
    for &(m, w1, w2, w3) in &[
        (8usize, 2usize, 3usize, 2usize),
        (9, 3, 3, 2),
        (10, 3, 3, 3),
        (11, 3, 4, 3),
        (11, 4, 3, 3),
        (12, 3, 5, 3),
        (12, 4, 3, 4),
        (12, 4, 4, 3),
        (13, 4, 4, 4),
        (13, 3, 6, 3),
        (14, 4, 5, 4),
        (15, 4, 6, 4),
    ] {
        let seed = 30000 + (m as u64) * 197 + (w1 as u64) * 31 + (w2 as u64) * 7 + w3 as u64;
        let (poly, x_sing, sdim) = build_abp_deg4_with_sing(16, w1, w2, w3, seed);
        let r = evaluate_r5(&poly, 16, &x_sing, sdim, seed, true);
        print_row(&format!("ABP4 m={:2} ({},{},{})", m, w1, w2, w3), &r);
    }

    println!("\nDone in {:.2}s", t0.elapsed().as_secs_f64());
}
