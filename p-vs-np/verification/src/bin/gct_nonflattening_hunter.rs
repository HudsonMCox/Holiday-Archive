// Exact F_101 Non-Flattening VP vs VNP Witness Hunter:
//   Invariant A: Exact Apolar-Ideal Minimal Cubic Betti Number beta_{0,3}(Ann(J_4))
//                and Quadratic-Annihilator Syzygy Betti Number beta_{1,3}(Ann(J_4))
//                for J_4(Perm_n) vs Corank-1 Det_m (u^T U^2 v)!
//   Invariant B: Exact Simultaneous Multi-Point Singular-Locus Hessian Span dim < H(f)|_X : X in W >
//                on multiplicity-2 singular subspaces W of Perm_n vs Exact Grenet 7x7 vs
//                Dieudonne/Flanders compression spaces of Det_m (m > n)!
use std::collections::{BTreeMap, HashMap};
use std::time::Instant;

const P: i64 = 101;
fn mod_p(x: i64) -> i64 { let r = x % P; if r < 0 { r + P } else { r } }
fn mod_inv(a: i64) -> i64 {
    let mut b = mod_p(a); let mut e = P - 2; let mut r = 1i64;
    while e > 0 { if e & 1 == 1 { r = (r * b) % P; } b = (b * b) % P; e >>= 1; }
    r
}
struct Rng64(u64);
impl Rng64 {
    fn next(&mut self) -> u64 { let mut x = self.0; x ^= x << 13; x ^= x >> 7; x ^= x << 17; self.0 = x; x }
    fn fp(&mut self) -> i64 { (self.next() % (P as u64)) as i64 }
}
fn next_perm(a: &mut [usize]) -> bool {
    let n = a.len(); if n < 2 { return false; }
    let mut i = n - 2; while a[i] >= a[i + 1] { if i == 0 { return false; } i -= 1; }
    let mut j = n - 1; while a[j] <= a[i] { j -= 1; }
    a.swap(i, j); a[i + 1..].reverse(); true
}
fn sparse_rank_f101(rows: Vec<BTreeMap<usize, i64>>) -> usize {
    let mut basis: HashMap<usize, BTreeMap<usize, i64>> = HashMap::new();
    for mut row in rows {
        while let Some((&pc, &pv)) = row.iter().next() {
            if let Some(br) = basis.get(&pc) {
                let fac = pv;
                for (&c, &bv) in br.iter() {
                    let e = row.entry(c).or_insert(0);
                    *e = mod_p(*e - fac * bv);
                    if *e == 0 { row.remove(&c); }
                }
            } else {
                let inv = mod_inv(pv);
                for v in row.values_mut() { *v = (*v * inv) % P; }
                basis.insert(pc, row);
                break;
            }
        }
    }
    basis.len()
}

/// Dense Gaussian elimination over F_101 returning (rank, exact nullspace basis vectors of length ncols)
fn dense_nullspace_f101(mut a: Vec<Vec<i64>>, ncols: usize) -> (usize, Vec<Vec<i64>>) {
    let nrows = a.len();
    let mut piv_cols = Vec::new();
    let mut r = 0;
    for col in 0..ncols {
        if r == nrows { break; }
        let mut piv = r;
        while piv < nrows && a[piv][col] == 0 { piv += 1; }
        if piv == nrows { continue; }
        a.swap(r, piv);
        let inv = mod_inv(a[r][col]);
        for c in col..ncols { a[r][c] = (a[r][c] * inv) % P; }
        for i in 0..nrows {
            if i != r && a[i][col] != 0 {
                let fac = a[i][col];
                for c in col..ncols {
                    a[i][c] = mod_p(a[i][c] - fac * a[r][c]);
                }
            }
        }
        piv_cols.push(col);
        r += 1;
    }
    let is_piv = |c: usize| piv_cols.contains(&c);
    let mut null_vecs = Vec::new();
    for free_c in 0..ncols {
        if is_piv(free_c) { continue; }
        let mut v = vec![0i64; ncols];
        v[free_c] = 1;
        for (row_idx, &pc) in piv_cols.iter().enumerate() {
            if a[row_idx][free_c] != 0 {
                v[pc] = mod_p(-a[row_idx][free_c]);
            }
        }
        null_vecs.push(v);
    }
    (r, null_vecs)
}

// ============================================================================
// INVARIANT A: EXACT APOLAR IDEAL Ann(J_4) BETTI NUMBERS (beta_{0,3}, beta_{1,3})
// ============================================================================
type Poly4 = HashMap<[u8; 4], i64>;

fn balanced_perm_j4(n: usize) -> (Poly4, usize) {
    let p = (n + 4) / 2;
    let q = (n + 4) - p;
    let nv = p * q;
    let mut poly: Poly4 = HashMap::new();
    let mut perm: Vec<usize> = (0..n).collect();
    loop {
        let mut hits = Vec::new();
        for r in 0..n {
            let c = perm[r];
            if r < p && c < q { hits.push((r * q + c) as u8); }
        }
        if hits.len() == 4 {
            hits.sort_unstable();
            let e = poly.entry([hits[0], hits[1], hits[2], hits[3]]).or_insert(0);
            *e = mod_p(*e + 1);
        }
        if !next_perm(&mut perm) { break; }
    }
    (poly, nv)
}

fn det_corank1_j4_nilp3(m: usize, nv: usize, rng: &mut Rng64) -> Poly4 {
    let r = m - 1;
    let a_dim = (r / 3).max(1);
    let c_dim = ((r - a_dim) / 2).max(1);
    let b_dim = (r - a_dim - c_dim).max(1);
    let u_c: Vec<Vec<i64>> = (0..a_dim).map(|_| (0..nv).map(|_| rng.fp()).collect()).collect();
    let v_c: Vec<Vec<i64>> = (0..b_dim).map(|_| (0..nv).map(|_| rng.fp()).collect()).collect();
    let mut poly: Poly4 = HashMap::new();
    for _c in 0..c_dim {
        let mut lq: HashMap<[u8; 2], i64> = HashMap::new();
        for a in 0..a_dim {
            let uac: Vec<i64> = (0..nv).map(|_| rng.fp()).collect();
            for i in 0..nv {
                let ui = u_c[a][i]; if ui == 0 { continue; }
                for j in 0..nv {
                    let uj = uac[j]; if uj == 0 { continue; }
                    let k = if i <= j { [i as u8, j as u8] } else { [j as u8, i as u8] };
                    let e = lq.entry(k).or_insert(0);
                    *e = mod_p(*e + ui * uj);
                }
            }
        }
        let mut rq: HashMap<[u8; 2], i64> = HashMap::new();
        for b in 0..b_dim {
            let ucb: Vec<i64> = (0..nv).map(|_| rng.fp()).collect();
            for i in 0..nv {
                let ui = ucb[i]; if ui == 0 { continue; }
                for j in 0..nv {
                    let vj = v_c[b][j]; if vj == 0 { continue; }
                    let k = if i <= j { [i as u8, j as u8] } else { [j as u8, i as u8] };
                    let e = rq.entry(k).or_insert(0);
                    *e = mod_p(*e + ui * vj);
                }
            }
        }
        for (&kl, &cl) in &lq {
            if cl == 0 { continue; }
            for (&kr, &cr) in &rq {
                if cr == 0 { continue; }
                let mut m4 = [kl[0], kl[1], kr[0], kr[1]];
                m4.sort_unstable();
                let e = poly.entry(m4).or_insert(0);
                *e = mod_p(*e + cl * cr);
            }
        }
    }
    poly.retain(|_, v| *v != 0);
    poly
}

/// Compute exact Apolar Ideal Betti invariants of degree-4 polynomial f in `nv` vars:
/// Returns (h2_cat2_rank, dim_I2, dim_I3, dim_V_I2_prolong, beta_0_3_min_cubic_gens, beta_1_3_quad_syzygies)
fn apolar_betti_j4(poly: &Poly4, nv: usize) -> (usize, usize, usize, usize, usize, usize) {
    // Index all Sym^2(V) pairs (a <= b)
    let mut pairs: Vec<(usize, usize)> = Vec::new();
    let mut pair_idx = vec![vec![0usize; nv]; nv];
    for a in 0..nv {
        for b in a..nv {
            pair_idx[a][b] = pairs.len();
            pair_idx[b][a] = pairs.len();
            pairs.push((a, b));
        }
    }
    let s2 = pairs.len();
    // Build exact Cat_2 matrix (s2 x s2) where column = diff pair (a<=b), row = output quadric pair (c<=d)
    // Wait: D = sum_{a<=b} c_{a,b} d_a d_b annihilates f iff Cat_2 * c = 0!
    // Careful with exact differential action:
    //   d_a d_b (x_p x_q x_r x_s): sum over all 12 ordered choices (p0,p1) matching (a,b) (or divided by 2 if a==b? No,
    //   for D = d_a d_b, d_a (d_b (mon)) counts ordered choices where first takes b and second takes a!).
    let mut cat = vec![vec![0i64; s2]; s2];
    for (&mon, &c) in poly {
        if c == 0 { continue; }
        for p0 in 0..4 {
            for p1 in 0..4 {
                if p1 == p0 { continue; }
                let a = mon[p0] as usize;
                let b = mon[p1] as usize;
                let mut rem = [0usize; 2];
                let mut ri = 0;
                for p in 0..4 { if p != p0 && p != p1 { rem[ri] = mon[p] as usize; ri += 1; } }
                // For operator d_a d_b (indexed by pair_idx[a][b]):
                // If a < b, ordered pair (p0=a, p1=b) and (p0=b, p1=a) BOTH give d_a d_b; wait: d_a d_b acts ONCE per ordered (a,b) matching (p0,p1)!
                // Specifically: (d_a d_b)(mon) = sum_{p0 != p1, mon[p0]=a, mon[p1]=b} prod_{other} x!
                // So only add when a <= b (each distinct pair (a<=b) has ONE operator d_a d_b)!
                if a <= b {
                    let col = pair_idx[a][b];
                    let row = pair_idx[rem[0]][rem[1]];
                    cat[row][col] = mod_p(cat[row][col] + c);
                }
            }
        }
    }
    let (h2, i2_basis) = dense_nullspace_f101(cat, s2);
    let dim_i2 = i2_basis.len();

    // Exact dim(I_3) = dim(Sym^3(V)) - h_3, where by Macaulay Gorenstein duality h_3 == h_1 = dim(d^3 f)!
    // Compute exact h_1 = rank of order-3 derivatives (each is linear in V*)
    let mut h1_rows: Vec<BTreeMap<usize, i64>> = Vec::new();
    let mut d3_map: HashMap<[u8; 3], BTreeMap<usize, i64>> = HashMap::new();
    for (&mon, &c) in poly {
        if c == 0 { continue; }
        for rem_pos in 0..4 {
            let mut d3 = [0u8; 3];
            let mut di = 0;
            for p in 0..4 { if p != rem_pos { d3[di] = mon[p]; di += 1; } }
            d3.sort_unstable();
            let row = d3_map.entry(d3).or_default();
            let e = row.entry(mon[rem_pos] as usize).or_insert(0);
            *e = mod_p(*e + c);
            if *e == 0 { row.remove(&(mon[rem_pos] as usize)); }
        }
    }
    for (_, r) in d3_map { if !r.is_empty() { h1_rows.push(r); } }
    let h3 = sparse_rank_f101(h1_rows);
    let s3 = nv * (nv + 1) * (nv + 2) / 6;
    let dim_i3 = s3 - h3;

    // Exact prolongation V * I_2(f) inside Sym^3(V): multiply each basis quadric q in I_2 by each d_k (k in 0..nv)!
    let mut trip_map: HashMap<[usize; 3], usize> = HashMap::new();
    let mut prol_rows: Vec<BTreeMap<usize, i64>> = Vec::with_capacity(dim_i2 * nv);
    for qv in &i2_basis {
        for k in 0..nv {
            let mut row = BTreeMap::new();
            for (p_i, &coeff) in qv.iter().enumerate() {
                if coeff == 0 { continue; }
                let (a, b) = pairs[p_i];
                let mut t = [a, b, k];
                t.sort_unstable();
                let nid = trip_map.len();
                let cid = *trip_map.entry(t).or_insert(nid);
                let e = row.entry(cid).or_insert(0);
                *e = mod_p(*e + coeff);
                if *e == 0 { row.remove(&cid); }
            }
            if !row.is_empty() { prol_rows.push(row); }
        }
    }
    let dim_v_i2 = sparse_rank_f101(prol_rows);
    let beta_0_3 = dim_i3.saturating_sub(dim_v_i2);
    let beta_1_3 = (dim_i2 * nv).saturating_sub(dim_v_i2);
    (h2, dim_i2, dim_i3, dim_v_i2, beta_0_3, beta_1_3)
}

// ============================================================================
// INVARIANT B: SIMULTANEOUS MULTI-POINT SINGULAR-LOCUS HESSIAN SPAN
// ============================================================================
fn dense_det_f101(mut a: Vec<Vec<i64>>) -> i64 {
    let n = a.len();
    let mut det = 1i64;
    for col in 0..n {
        let mut piv = col;
        while piv < n && a[piv][col] == 0 { piv += 1; }
        if piv == n { return 0; }
        if piv != col { a.swap(col, piv); det = mod_p(-det); }
        let pv = a[col][col];
        det = (det * pv) % P;
        let inv = mod_inv(pv);
        for r in (col + 1)..n {
            if a[r][col] != 0 {
                let fac = (a[r][col] * inv) % P;
                for c in col..n { a[r][c] = mod_p(a[r][c] - fac * a[col][c]); }
            }
        }
    }
    det
}

fn dense_perm_f101(a: &[Vec<i64>]) -> i64 {
    let n = a.len();
    let mut perm: Vec<usize> = (0..n).collect();
    let mut sum = 0i64;
    loop {
        let mut prod = 1i64;
        for i in 0..n { prod = (prod * a[i][perm[i]]) % P; }
        sum = mod_p(sum + prod);
        if !next_perm(&mut perm) { break; }
    }
    sum
}

/// Exact Hessian matrix H(Perm_n)|_X flattened as sparse vector of upper-triangular pairs (u <= v) in F_101^{n^2}
fn perm_hessian_vec_at(x: &[Vec<i64>]) -> BTreeMap<usize, i64> {
    let n = x.len();
    let nv = n * n;
    let mut vec_map = BTreeMap::new();
    // d^2 Perm_n / (dx_{r1,c1} dx_{r2,c2}) = Perm_{n-2}(X removing rows r1,r2 & cols c1,c2) (0 if r1==r2 or c1==c2)
    for r1 in 0..n {
        for c1 in 0..n {
            let v1 = r1 * n + c1;
            for r2 in (r1 + 1)..n {
                for c2 in 0..n {
                    if c2 == c1 { continue; }
                    let v2 = r2 * n + c2;
                    let mut sub = Vec::with_capacity(n - 2);
                    for r in 0..n {
                        if r == r1 || r == r2 { continue; }
                        let mut row = Vec::with_capacity(n - 2);
                        for c in 0..n {
                            if c == c1 || c == c2 { continue; }
                            row.push(x[r][c]);
                        }
                        sub.push(row);
                    }
                    let val = if n == 2 { 1 } else { dense_perm_f101(&sub) };
                    if val != 0 {
                        let (a, b) = if v1 <= v2 { (v1, v2) } else { (v2, v1) };
                        vec_map.insert(a * nv + b, val);
                    }
                }
            }
        }
    }
    vec_map
}

/// Exact Hessian of Det_m(A_0 + sum_k E_k A_k) at X in F_101^{nv} via exact finite-difference over F_101!
/// Since f(X + t e_u + s e_v) is linear in each entry (actually degree <= m, wait: second partial at 0 is
/// exact coefficient of t*s in det(M + t A_u + s A_v) = [f(1,1) - f(1,0) - f(0,1) + f(0,0)] for multilinear,
/// or exact (f(t,s) - f(t,-s) - f(-t,s) + f(-t,-s)) / (4 t s) for general? No, even better:
/// exact 2nd derivative of det(M(X) + t A_u + s A_v) at t=s=0 via exact bivariate degree-2 Taylor expansion
/// using 3x3 Lagrange interpolation over F_101 (exact for ANY degree <= 2; wait: we need d^2/dt ds at t=s=0!).
/// Exact algebraic formula for d^2/dt ds det(M + t A + s B) at t=s=0:
///   Let M_ext = M, compute coeff of t*s via exact degree-<=m univariate interpolation of g(t) = det(M + t A)??
///   Even simpler & 100% exact for Grenet 7x7 and compression spaces:
///   At a point X where det(M) = 0 AND grad det(M) = 0, det(M + t A + s B) starts at degree 2!
///   Wait: det(M + t A + s B) = t^2 c20 + t s c11 + s^2 c02 + O(deg 3).
///   To extract EXACT c11 = d^2/(dt ds) at t=s=0 for ANY matrix M of size m <= 8:
///   Use exact cofactor formula!
///     d^2 det(M) / (dM_{r1,c1} dM_{r2,c2}) = (-1)^{r1+c1+r2+c2} * sgn * det(M deleting r1,r2 & c1,c2)!
///   Then by chain rule: d^2 det(M(X)) / (dx_u dx_v) = sum_{a,b} (d^2 det / dM_a dM_b) * (A_u)_a * (A_v)_b!
fn det_hessian_tensor_at(m_mat: &[Vec<i64>]) -> Vec<((usize, usize, usize, usize), i64)> {
    let m = m_mat.len();
    let mut entries = Vec::new();
    for r1 in 0..m {
        for r2 in (r1 + 1)..m {
            for c1 in 0..m {
                for c2 in (c1 + 1)..m {
                    let mut sub = Vec::with_capacity(m - 2);
                    for r in 0..m {
                        if r == r1 || r == r2 { continue; }
                        let mut row = Vec::with_capacity(m - 2);
                        for c in 0..m {
                            if c == c1 || c == c2 { continue; }
                            row.push(m_mat[r][c]);
                        }
                        sub.push(row);
                    }
                    let d = if m == 2 { 1 } else { dense_det_f101(sub) };
                    if d == 0 { continue; }
                    let sgn = if (r1 + r2 + c1 + c2) % 2 == 0 { 1 } else { P - 1 };
                    let v = mod_p(sgn * d);
                    // d^2 det / (dM_{r1,c1} dM_{r2,c2}) = +v, and d^2 det / (dM_{r1,c2} dM_{r2,c1}) = -v!
                    entries.push(((r1, c1, r2, c2), v));
                    entries.push(((r1, c2, r2, c1), mod_p(-v)));
                }
            }
        }
    }
    entries
}

/// Pullback Hessian of Det_m(M_0 + sum_{u} x_u A_u) at X (where M = M_0 + sum x_u A_u)
/// Each A_u is a sparse list of ((r, c), val).
fn pullback_det_hessian_vec(m_mat: &[Vec<i64>], a_mats: &[Vec<((usize, usize), i64)>]) -> BTreeMap<usize, i64> {
    let nv = a_mats.len();
    let m = m_mat.len();
    let h_entries = det_hessian_tensor_at(m_mat);
    // Map each (r,c) -> list of (var u, val)
    let mut cell_vars: Vec<Vec<Vec<(usize, i64)>>> = vec![vec![Vec::new(); m]; m];
    for (u, sparse_a) in a_mats.iter().enumerate() {
        for &((r, c), val) in sparse_a {
            if val != 0 { cell_vars[r][c].push((u, val)); }
        }
    }
    let mut vec_map = BTreeMap::new();
    for ((r1, c1, r2, c2), hval) in h_entries {
        for &(u, vu) in &cell_vars[r1][c1] {
            let hv_u = (hval * vu) % P;
            for &(v, vv) in &cell_vars[r2][c2] {
                let contrib = (hv_u * vv) % P;
                let (a, b) = if u <= v { (u, v) } else { (v, u) };
                let factor = if a == b { 2 } else { 1 };
                let e = vec_map.entry(a * nv + b).or_insert(0);
                *e = mod_p(*e + factor * contrib);
                if *e == 0 { vec_map.remove(&(a * nv + b)); }
            }
        }
    }
    vec_map
}

fn grenet_7x7_basis() -> (Vec<Vec<i64>>, Vec<Vec<((usize, usize), i64)>>) {
    // z = 1 constant base A_0, plus 9 sparse matrices A_0..A_8 for x_{0,0}..x_{2,2}
    let mut a0 = vec![vec![0i64; 7]; 7];
    for v in 1..=6 { a0[v - 1][v] = 1; }
    let mut am = vec![Vec::new(); 9];
    am[0].push(((0, 0), 1)); am[1].push(((1, 0), 1)); am[2].push(((2, 0), 1));
    am[4].push(((3, 1), 1)); am[3].push(((3, 2), 1));
    am[5].push(((4, 1), 1)); am[3].push(((4, 3), 1));
    am[5].push(((5, 2), 1)); am[4].push(((5, 3), 1));
    am[8].push(((6, 4), 1)); am[7].push(((6, 5), 1)); am[6].push(((6, 6), 1));
    (a0, am)
}

fn main() {
    let t0 = Instant::now();
    let mut rng = Rng64(20261216_12345);

    println!("=== [INVARIANT A] APOLAR IDEAL Ann(J_4) HOMOLOGICAL BETTI NUMBERS (beta_{{0,3}} & beta_{{1,3}}) ===");
    println!("target,n_or_m,N,h2_cat2,dim_I2,dim_I3,dim_V_I2,beta_0_3_min_cubic_gens,beta_1_3_quad_syzygies");
    for n in 4..=5 {
        let (pj, nv) = balanced_perm_j4(n);
        let (h2, di2, di3, dvi2, b03, b13) = apolar_betti_j4(&pj, nv);
        println!("Perm_{n},{n},{nv},{h2},{di2},{di3},{dvi2},{b03},{b13}");
        let ms: &[usize] = if n == 4 { &[4, 5, 6, 7, 8, 9, 10] } else { &[5, 7, 9, 11, 13, 15] };
        for &m in ms {
            let dm = det_corank1_j4_nilp3(m, nv, &mut rng);
            let (dh2, ddi2, ddi3, ddvi2, db03, db13) = apolar_betti_j4(&dm, nv);
            println!("Det_{m}_c1,{m},{nv},{dh2},{ddi2},{ddi3},{ddvi2},{db03},{db13}");
        }
    }

    println!("\n=== [INVARIANT B] SIMULTANEOUS MULTI-POINT SINGULAR-LOCUS HESSIAN SPAN dim < H(f)|_X : X in W > ===");
    // 1. Soundness check on n=3 (W = matrices with 2x3 zero block -> rows 0,1 = 0, row 2 free: dim W = 3!)
    //    Wait: also check W_bal = matrices with 2x3 zero block (p=2, q=3, p+q=5=3+2 -> dim W = 3)
    //    AND for n=4: p=3, q=3 (p+q=6=4+2 -> dim W = 16 - 9 = 7!), AND p=2, q=4 (dim W = 8!)
    //    AND for n=5: p=3, q=4 (p+q=7=5+2 -> dim W = 25 - 12 = 13!)
    let (g0, ga) = grenet_7x7_basis();
    let mut perm3_rows = Vec::new();
    let mut gren_rows = Vec::new();
    let mut exact_match = 0usize;
    for _ in 0..20 {
        let mut x = vec![vec![0i64; 3]; 3];
        // W: rows 0,1 = 0, row 2 random!
        for c in 0..3 { x[2][c] = rng.fp(); }
        let ph = perm_hessian_vec_at(&x);
        let mut mmat = g0.clone();
        for u in 0..9 {
            let xv = x[u / 3][u % 3];
            if xv == 0 { continue; }
            for &((r, c), v) in &ga[u] { mmat[r][c] = mod_p(mmat[r][c] + xv * v); }
        }
        let gh = pullback_det_hessian_vec(&mmat, &ga);
        if ph == gh { exact_match += 1; }
        if !ph.is_empty() { perm3_rows.push(ph); }
        if !gh.is_empty() { gren_rows.push(gh); }
    }
    println!("  Grenet 7x7 Multi-Point Hessian Soundness Check: {exact_match}/20 EXACT vector matches | span_dim(Perm_3)={} vs span_dim(Grenet_7)={}",
        sparse_rank_f101(perm3_rows), sparse_rank_f101(gren_rows));

    // 2. Measure exact Multi-Point Hessian Span dim < H(Perm_n)|_X : X in W > across n=3, 4, 5!
    println!("\nn,p_zero,q_zero,dim_W,samples,Perm_hessian_span_dim,Det_n_hessian_span_dim");
    for &(n, pz, qz, nsamp) in &[(3usize, 2usize, 3usize, 20usize), (4, 3, 3, 60), (4, 2, 4, 60), (5, 3, 4, 180), (5, 2, 5, 180)] {
        let mut p_rows = Vec::new();
        let mut d_rows = Vec::new();
        let id_a: Vec<Vec<((usize, usize), i64)>> = (0..(n*n)).map(|u| vec![((u / n, u % n), 1)]).collect();
        for _ in 0..nsamp {
            let mut x = vec![vec![0i64; n]; n];
            for r in 0..n {
                for c in 0..n {
                    if !(r < pz && c < qz) { x[r][c] = rng.fp(); }
                }
            }
            let ph = perm_hessian_vec_at(&x);
            let dh = pullback_det_hessian_vec(&x, &id_a);
            if !ph.is_empty() { p_rows.push(ph); }
            if !dh.is_empty() { d_rows.push(dh); }
        }
        let prk = sparse_rank_f101(p_rows);
        let drk = sparse_rank_f101(d_rows);
        println!("{n},{pz},{qz},{},{nsamp},{prk},{drk}", n*n - pz*qz);
    }

    // 3. Compare against Dieudonne/Flanders compression spaces of Det_m (p0 x q0 zero block, p0+q0 = m+2)
    //    for m = 4, 5, 6, 7, 8 restricted to the EXACT SAME dim_W linear space!
    println!("\n=== MULTI-POINT HESSIAN SPAN OF Det_m COMPRESSION SPACES (p0+q0 = m+2) ===");
    println!("m,p0,q0,det_m_compression_max_hessian_span");
    for m in 4..=7 {
        let mut best_span = 0usize;
        let mut best_pq = (0, 0);
        for p0 in 2..=m {
            let q0 = m + 2 - p0;
            if q0 > m || q0 < 2 { continue; }
            let id_m: Vec<Vec<((usize, usize), i64)>> = (0..(m*m)).map(|u| vec![((u / m, u % m), 1)]).collect();
            let mut rows = Vec::new();
            for _ in 0..120 {
                let mut x = vec![vec![0i64; m]; m];
                for r in 0..m {
                    for c in 0..m {
                        if !(r < p0 && c < q0) { x[r][c] = rng.fp(); }
                    }
                }
                let dh = pullback_det_hessian_vec(&x, &id_m);
                if !dh.is_empty() { rows.push(dh); }
            }
            let rk = sparse_rank_f101(rows);
            println!("{m},{p0},{q0},{rk}");
            if rk > best_span { best_span = rk; best_pq = (p0, q0); }
        }
        let _ = best_pq;
    }
    println!("\nDone in {:.2}s.", t0.elapsed().as_secs_f64());
}
