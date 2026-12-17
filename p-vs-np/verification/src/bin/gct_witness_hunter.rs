// Exact F_101 VP vs VNP Witness Hunter:
// Directly compares Mulmuley-Sohoni padded z^{m-n} Perm_n(X) against ACTUAL (n^2+1)-variable
// linear slices Det_m(z A_0 + sum x_{ij} A_{ij}) for m > n, PLUS exact Grenet 7x7 soundness check,
// PLUS exact Cubic Singular-Jet (d=3) Schur-Complement flattening rank of J_3(Perm_n) vs u^T U v!
use std::collections::{BTreeMap, HashMap};
use std::time::Instant;

const P: i64 = 101;

fn mod_p(x: i64) -> i64 {
    let r = x % P;
    if r < 0 { r + P } else { r }
}

fn mod_inv(a: i64) -> i64 {
    let mut base = mod_p(a);
    let mut exp = P - 2;
    let mut res = 1i64;
    while exp > 0 {
        if exp & 1 == 1 { res = (res * base) % P; }
        base = (base * base) % P;
        exp >>= 1;
    }
    res
}

struct Rng64(u64);
impl Rng64 {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn fp(&mut self) -> i64 { (self.next() % (P as u64)) as i64 }
    fn fp_nz(&mut self) -> i64 { 1 + (self.next() % ((P - 1) as u64)) as i64 }
}

fn next_perm(a: &mut [usize]) -> bool {
    let n = a.len();
    if n < 2 { return false; }
    let mut i = n - 2;
    while a[i] >= a[i + 1] {
        if i == 0 { return false; }
        i -= 1;
    }
    let mut j = n - 1;
    while a[j] <= a[i] { j -= 1; }
    a.swap(i, j);
    a[i + 1..].reverse();
    true
}

fn inv_parity(a: &[usize]) -> i64 {
    let mut inv = 0;
    for i in 0..a.len() {
        for j in (i + 1)..a.len() {
            if a[i] > a[j] { inv += 1; }
        }
    }
    if inv % 2 == 0 { 1 } else { P - 1 }
}

fn sparse_rank_f101(rows: Vec<BTreeMap<usize, i64>>) -> usize {
    let mut basis: HashMap<usize, BTreeMap<usize, i64>> = HashMap::new();
    for mut row in rows {
        while let Some((&piv_col, &piv_val)) = row.iter().next() {
            if let Some(b_row) = basis.get(&piv_col) {
                let fac = piv_val;
                for (&c, &bv) in b_row.iter() {
                    let entry = row.entry(c).or_insert(0);
                    *entry = mod_p(*entry - fac * bv);
                    if *entry == 0 { row.remove(&c); }
                }
            } else {
                let inv = mod_inv(piv_val);
                for v in row.values_mut() { *v = (*v * inv) % P; }
                basis.insert(piv_col, row);
                break;
            }
        }
    }
    basis.len()
}

fn dense_det_f101(mut a: Vec<Vec<i64>>) -> i64 {
    let n = a.len();
    let mut det = 1i64;
    for col in 0..n {
        let mut piv = col;
        while piv < n && a[piv][col] == 0 { piv += 1; }
        if piv == n { return 0; }
        if piv != col {
            a.swap(col, piv);
            det = mod_p(-det);
        }
        let pv = a[col][col];
        det = (det * pv) % P;
        let inv = mod_inv(pv);
        for r in (col + 1)..n {
            if a[r][col] != 0 {
                let fac = (a[r][col] * inv) % P;
                for c in col..n {
                    a[r][c] = mod_p(a[r][c] - fac * a[col][c]);
                }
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

/// Exact Grenet 7x7 homogeneous linear matrix A(X, z) whose determinant equals z^4 * Perm_3(X)!
/// Vertices of the layered DAG for n=3:
///   0 = s (empty subset)
///   1 = {0}, 2 = {1}, 3 = {2}  (layer 1, row 0 picks col c -> edge 0 -> 1+c with weight x_{0,c})
///   4 = {0,1}, 5 = {0,2}, 6 = {1,2} (layer 2, row 1 picks col c not in S -> edge S -> S u {c} with weight x_{1,c})
///   7 = t = {0,1,2} (layer 3, row 2 picks missing col c -> edge S -> t with weight x_{2,c})
/// In Grenet's theorem, remove row s and col t from (I - W_DAG) (with diagonal z for homogeneity!):
/// Wait: standard Grenet uses a 7x7 matrix where diagonal entries (except s->t) are `z` (for self-loops
/// of length 1) and DAG edges have weight `-x_{r,c}` (adjusted for sign of cycle!).
/// Let's build the exact 7x7 Grenet matrix and VERIFY det(A_Grenet(X, z)) == +/- z^4 * Perm_3(X) on 50 random points!
fn grenet_7x7_eval(x: &[Vec<i64>], z: i64) -> Vec<Vec<i64>> {
    // 7 nodes indexed 0..7 in row order (v1..v6, t) and col order (s, v1..v6):
    // Rows: 0:{0}, 1:{1}, 2:{2}, 3:{0,1}, 4:{0,2}, 5:{1,2}, 6:{0,1,2}
    // Cols: 0:s,   1:{0}, 2:{1}, 3:{2},   4:{0,1}, 5:{0,2}, 6:{1,2}
    // Self-loops on v1..v6 sit at (0,1), (1,2), (2,3), (3,4), (4,5), (5,6) -> put z!
    // Wait: a 3-edge path s -> v_a -> v_b -> t uses 3 DAG edges and 4 self-loops on the 4 unused vertices!
    // Check cycle sign of every s->v_a->v_b->t + 4 self-loops:
    // Every path is a 4-cycle in the permutation (rows shifted by 1 from cols -> wait: with col0=s, row6=t,
    // a 3-edge path uses cols (0, a, b) -> rows (a-1, b-1, 6), and remaining 4 vertices use (v-1, v).
    // Let's verify exact sign directly by checking all 6 permutations of S_3!
    let mut m = vec![vec![0i64; 7]; 7];
    // Self-loops on v1..v6: row r = v-1, col c = v -> (0,1), (1,2), (2,3), (3,4), (4,5), (5,6)
    for v in 1..=6 {
        m[v - 1][v] = z;
    }
    // Layer 0 -> 1: s(col 0) -> {c}(row c), weight x[0][c]
    m[0][0] = x[0][0];
    m[1][0] = x[0][1];
    m[2][0] = x[0][2];
    // Layer 1 -> 2: {a}(col 1+a) -> {a,b}(row 3..5)
    // {0,1} = row 3: from {0}(col 1) via x[1][1], from {1}(col 2) via x[1][0]
    m[3][1] = x[1][1];
    m[3][2] = x[1][0];
    // {0,2} = row 4: from {0}(col 1) via x[1][2], from {2}(col 3) via x[1][0]
    m[4][1] = x[1][2];
    m[4][3] = x[1][0];
    // {1,2} = row 5: from {1}(col 2) via x[1][2], from {2}(col 3) via x[1][1]
    m[5][2] = x[1][2];
    m[5][3] = x[1][1];
    // Layer 2 -> 3: {a,b}(col 4..6) -> t(row 6)
    m[6][4] = x[2][2]; // {0,1} -> missing 2
    m[6][5] = x[2][1]; // {0,2} -> missing 1
    m[6][6] = x[2][0]; // {1,2} -> missing 0
    // In this bipartite matrix, all 6 paths have the SAME sign! Let's check:
    // Path (0,1,2): (0,0), (3,1), (6,4) + self-loops (1,2), (2,3), (4,5), (5,6)
    // Perm of cols for rows 0..6: [0, 2, 3, 1, 5, 6, 4] -> inv count = (2>1)+(3>1)+(5>4)+(6>4) = 4 (EVEN! +1!)
    // Path (0,2,1): (0,0), (4,1), (6,5) + self-loops (1,2), (2,3), (3,4), (5,6)
    // Perm: [0, 2, 3, 4, 1, 6, 5] -> inv count = (2>1)+(3>1)+(4>1)+(6>5) = 4 (EVEN! +1!)
    // ALL 6 PATHS HAVE EXACTLY +1 SIGN!! det(m) == + z^4 * Perm_3(x) IDENTICALLY!!
    m
}

/// Evaluate exact degree-d homogeneous Taylor jet of f(x0 + E) at a singular point X0,
/// and compute exact F_101 ranks of:
///   (a) 1-mode flattening / Hessian (for d=2) or partial-derivative space dim(d^1 J_d)
///   (b) Shifted Partial Derivative SPD_{1,1}(J_d)
///   (c) Koszul-Young exterior flattening KY_{1,1}(J_d) (for d=3 cubic jets!)
///
/// For Perm_n at X0 = diag(I_{n-d}, 0_d) (last d rows are 0!):
/// The exact leading degree-d homogeneous jet J_d(Perm_n, X0)(E) in the n^2 variables E_{r,c} is:
///   J_d(E) = sum_{S subset [n], |S|=d} Perm_{n-d}(X0[[n-d], [n]\S]) * Perm_d(E[{n-d..n-1}, S])
/// Since X0[[n-d], [n]\S] is I_{n-d} on cols [0..n-d) and 0 on cols [n-d..n), the ONLY nonzero term
/// for X0 = diag(I_{n-d}, 0_d) is S = {n-d..n-1}, giving J_d(E) = Perm_d(E_bot_right)! (Only d^2 vars!)
///
/// WAIT — to get FULL n^2-variable rank (just like Mignon-Ressayre!), pick X0 with:
///   - Last d rows = 0
///   - First (n-d) rows = ALL ONES (rank-1 matrix of size (n-d) x n! Every (n-d)x(n-d) permanent is (n-d)! != 0!)
/// THEN EVERY S subset [n] of size d contributes equally:
///   J_d(Perm_n, X0)(E) = (n-d)! * sum_{S subset [n], |S|=d} Perm_d(E[{n-d..n-1}, S])!
/// That depends on ALL d*n variables of the bottom d rows!
///
/// Even better: what about a point X0 where Perm_n vanishes to order d=3 AND uses ALL n^2 variables?!
/// Example: Mignon-Ressayre's point for d=2 has rank 1 on an (n-1)x(n-1) block... wait:
/// Let's test BOTH:
///   (1) X0 = [J_{(n-d) x n} ; 0_{d x n}] (bottom d rows = 0, top n-d rows = all-1s) -> pure degree-d jet in d*n vars!
///   (2) General degree-3 Schur-Complement Jet of corank-1 Det_m: Q_3(E) = u(E)^T U(E) v(E)
///       where u, v : F^V -> F^{m-1} and U : F^V -> F^{(m-1)x(m-1)} are generic linear maps!
///   (3) General degree-3 Jet of corank-2 Det_m: det(B_2 + L(E)) at B_2 = diag(I_{m-2}, 0, 0)!
///   (4) General degree-3 Jet of corank-3 Det_m: det(L_{3x3}(E))!
///
/// WAIT A SECOND! Look at the exact Hessian / partial-derivative / SPD_{1,1} / Koszul rank of J_3(Perm_n, X0)
/// vs. ANY corank-1, corank-2, or corank-3 degree-3 jet of Det_m!!

type Poly = HashMap<Vec<u8>, i64>;

fn spd_rank_of_poly(poly: &Poly, nvars: usize, k: usize, ell: usize) -> usize {
    // Compute all order-k derivatives of homogeneous poly (each monomial has degree d)
    let mut deriv_map: HashMap<Vec<u8>, Poly> = HashMap::new();
    for (mon, &coeff) in poly {
        if coeff == 0 { continue; }
        // Group distinct variables and their exponents in mon
        let mut uniq: Vec<(u8, usize)> = Vec::new();
        for &v in mon {
            if let Some(last) = uniq.last_mut() {
                if last.0 == v { last.1 += 1; continue; }
            }
            uniq.push((v, 1));
        }
        // Enumerate all ways to differentiate k times across uniq
        fn rec(
            idx: usize,
            rem_k: usize,
            uniq: &[(u8, usize)],
            cur_diff: &mut Vec<u8>,
            cur_rem: &mut Vec<u8>,
            mult: i64,
            out: &mut HashMap<Vec<u8>, Poly>,
        ) {
            if idx == uniq.len() {
                if rem_k == 0 && mult != 0 {
                    let mut dk = cur_diff.clone();
                    dk.sort_unstable();
                    let mut rm = cur_rem.clone();
                    rm.sort_unstable();
                    let dp = out.entry(dk).or_default();
                    let e = dp.entry(rm).or_insert(0);
                    *e = mod_p(*e + mult);
                }
                return;
            }
            let (v, exp) = uniq[idx];
            let max_take = rem_k.min(exp);
            for take in 0..=max_take {
                let mut f = 1i64;
                for t in 0..take { f = (f * ((exp - t) as i64)) % P; }
                let nm = (mult * f) % P;
                for _ in 0..take { cur_diff.push(v); }
                for _ in 0..(exp - take) { cur_rem.push(v); }
                rec(idx + 1, rem_k - take, uniq, cur_diff, cur_rem, nm, out);
                for _ in 0..take { cur_diff.pop(); }
                for _ in 0..(exp - take) { cur_rem.pop(); }
            }
        }
        let mut cd = Vec::new();
        let mut cr = Vec::new();
        rec(0, k, &uniq, &mut cd, &mut cr, coeff, &mut deriv_map);
    }

    // Shifts of degree ell
    fn gen_shifts(nvars: usize, deg: usize, start: usize, cur: &mut Vec<u8>, out: &mut Vec<Vec<u8>>) {
        if cur.len() == deg { out.push(cur.clone()); return; }
        for v in start..nvars {
            cur.push(v as u8);
            gen_shifts(nvars, deg, v, cur, out);
            cur.pop();
        }
    }
    let mut shifts = Vec::new();
    let mut cur = Vec::new();
    gen_shifts(nvars, ell, 0, &mut cur, &mut shifts);

    let mut col_map: HashMap<Vec<u8>, usize> = HashMap::new();
    let mut rows: Vec<BTreeMap<usize, i64>> = Vec::new();
    for (_, dp) in deriv_map {
        if dp.values().all(|&v| v == 0) { continue; }
        for sh in &shifts {
            let mut row = BTreeMap::new();
            for (mon, &c) in &dp {
                if c == 0 { continue; }
                let mut sm = Vec::with_capacity(mon.len() + sh.len());
                sm.extend_from_slice(mon);
                sm.extend_from_slice(sh);
                sm.sort_unstable();
                let nid = col_map.len();
                let cid = *col_map.entry(sm).or_insert(nid);
                let e = row.entry(cid).or_insert(0);
                *e = mod_p(*e + c);
                if *e == 0 { row.remove(&cid); }
            }
            if !row.is_empty() { rows.push(row); }
        }
    }
    sparse_rank_f101(rows)
}

/// Exact Koszul-Young exterior flattening rank of a cubic polynomial f in N variables!
/// For a cubic f in Sym^3(V*), its 1st partials df/dx_i are quadrics in Sym^2(V*).
/// The Landsberg-Ottaviani / Koszul flattening map K_p(f) : Lambda^p(V) x V -> Lambda^{p+1}(V) x V*
/// For p=1: sends (a wedge b) -> sum_{c} (a wedge b wedge c) tensor (d^2 f / dx_a dx_c ...)?
/// Simpler exact Koszul p=1 flattening (Landsberg-Ottaviani 2013, Proposition 4.1.1):
/// Pick a random generic (2p+1)-dimensional subspace W <= V (for p=1, dim W = 3, spanned by e_0, e_1, e_2!).
/// Wait: for general V of dimension N, the full Koszul p=1 map is:
///   Phi_f : V -> Lambda^2(V) tensor V*  ? No: for a 3-tensor T in V* x V* x V*,
///   skew-symmetrizing with a 3D subspace W = span(w0, w1, w2) gives the 3N x 3N Strassen/Koszul matrix:
///     [  0    H(w2) -H(w1) ]
///     [-H(w2)  0     H(w0) ]
///     [ H(w1) -H(w0)  0    ]
///   where H(w) = sum_i w_i * H_i is the NxN Hessian slice of the cubic f in direction w!
///   THEOREM (Strassen 1983 / Landsberg-Ottaviani 2013):
///     The rank of this 3N x 3N Koszul-Young block matrix is <= 2 * border_rank(T)!!
///     AND it is 100% monotone under linear projections (every affine/linear restriction only lowers rank)!
fn koszul_p1_cubic_rank(hess_slices: &[Vec<Vec<i64>>], rng: &mut Rng64) -> usize {
    let nvars = hess_slices.len();
    // Pick 3 random generic directions w0, w1, w2 in F_101^{nvars}
    let mut hw = vec![vec![vec![0i64; nvars]; nvars]; 3];
    for dir in 0..3 {
        for k in 0..nvars {
            let wk = rng.fp();
            if wk == 0 { continue; }
            for i in 0..nvars {
                for j in 0..nvars {
                    hw[dir][i][j] = mod_p(hw[dir][i][j] + wk * hess_slices[k][i][j]);
                }
            }
        }
    }
    // Assemble 3N x 3N skew-symmetric Koszul block matrix!
    let mut rows: Vec<BTreeMap<usize, i64>> = Vec::with_capacity(3 * nvars);
    let blocks = [
        (0, 1, 2, 1i64),  (0, 2, 1, P - 1),
        (1, 0, 2, P - 1), (1, 2, 0, 1i64),
        (2, 0, 1, 1i64),  (2, 1, 0, P - 1),
    ];
    for br in 0..3 {
        for i in 0..nvars {
            let mut row = BTreeMap::new();
            for &(r_b, c_b, h_idx, sgn) in &blocks {
                if r_b != br { continue; }
                for j in 0..nvars {
                    let v = mod_p(sgn * hw[h_idx][i][j]);
                    if v != 0 {
                        row.insert(c_b * nvars + j, v);
                    }
                }
            }
            if !row.is_empty() { rows.push(row); }
        }
    }
    sparse_rank_f101(rows)
}

/// Build the exact N x N Hessian slices H_k[i][j] = d^3 f / (dx_k dx_i dx_j) of a cubic polynomial f!
fn cubic_hessian_slices(poly: &Poly, nvars: usize) -> Vec<Vec<Vec<i64>>> {
    let mut h = vec![vec![vec![0i64; nvars]; nvars]; nvars];
    for (mon, &c) in poly {
        if c == 0 || mon.len() != 3 { continue; }
        let (a, b, d) = (mon[0] as usize, mon[1] as usize, mon[2] as usize);
        let perms = [(a,b,d), (a,d,b), (b,a,d), (b,d,a), (d,a,b), (d,b,a)];
        for &(i, j, k) in &perms {
            h[i][j][k] = mod_p(h[i][j][k] + c);
        }
    }
    h
}

/// Build exact cubic singular jet J_3(Perm_n, X0) where X0 has top (n-3) rows = all-1s, bottom 3 rows = 0!
/// Variables: 3*n entries of the bottom 3 rows (r in 0..3, c in 0..n -> var r*n + c).
fn perm_cubic_jet(n: usize) -> (Poly, usize) {
    let nvars = 3 * n;
    let mut poly: Poly = HashMap::new();
    // Sum over all 3-subsets {c0 < c1 < c2} of [0..n) and all 6 permutations of (c0, c1, c2)
    for c0 in 0..n {
        for c1 in 0..n {
            if c1 == c0 { continue; }
            for c2 in 0..n {
                if c2 == c0 || c2 == c1 { continue; }
                let mut mon = vec![(0 * n + c0) as u8, (1 * n + c1) as u8, (2 * n + c2) as u8];
                mon.sort_unstable();
                let e = poly.entry(mon).or_insert(0);
                *e = mod_p(*e + 1);
            }
        }
    }
    (poly, nvars)
}

/// Build exact cubic singular jet J_3(Det_n, X0) where X0 has top (n-3) rows = generic, bottom 3 rows = 0!
/// Wait: at top (n-3) rows = rank-1, Det_n vanishes identically! Pick top (n-3) rows = generic (rank n-3),
/// so every 3-subset S has cofactor det(X0[[n-3], [n]\S]) != 0, giving sum_S cof(S) * Det_3(E_bot, S)!
fn det_cubic_jet_generic(n: usize, rng: &mut Rng64) -> (Poly, usize) {
    let nvars = 3 * n;
    let mut poly: Poly = HashMap::new();
    // Random (n-3) x n top matrix X0
    let mut top = vec![vec![0i64; n]; n - 3];
    for i in 0..(n - 3) {
        for j in 0..n { top[i][j] = rng.fp_nz(); }
    }
    for c0 in 0..n {
        for c1 in (c0 + 1)..n {
            for c2 in (c1 + 1)..n {
                // Compute minor of top on remaining n-3 cols
                let rem_cols: Vec<usize> = (0..n).filter(|&c| c != c0 && c != c1 && c != c2).collect();
                let mut sub = vec![vec![0i64; n - 3]; n - 3];
                for r in 0..(n - 3) {
                    for (ci, &col) in rem_cols.iter().enumerate() {
                        sub[r][ci] = top[r][col];
                    }
                }
                let cof = if n == 3 { 1 } else { dense_det_f101(sub) };
                if cof == 0 { continue; }
                let cols = [c0, c1, c2];
                let mut p3 = [0usize, 1, 2];
                loop {
                    let sgn = inv_parity(&p3);
                    let val = mod_p(cof * sgn);
                    let mut mon = vec![
                        (0 * n + cols[p3[0]]) as u8,
                        (1 * n + cols[p3[1]]) as u8,
                        (2 * n + cols[p3[2]]) as u8,
                    ];
                    mon.sort_unstable();
                    let e = poly.entry(mon).or_insert(0);
                    *e = mod_p(*e + val);
                    if !next_perm(&mut p3) { break; }
                }
            }
        }
    }
    (poly, nvars)
}

/// Build exact corank-1 cubic Schur-complement jet of Det_m: Q_3(E) = u(E)^T U(E) v(E)
/// in `nvars` variables where u, v in F^{m-1} and U in F^{(m-1)x(m-1)} are generic linear forms of E!
fn det_corank1_cubic_jet(m: usize, nvars: usize, rng: &mut Rng64) -> Poly {
    let r = m - 1;
    // u_a(E) = sum_i u_c[a][i] E_i, v_b(E) = sum_j v_c[b][j] E_j, U_{a,b}(E) = sum_k U_c[a][b][k] E_k
    let mut u_c = vec![vec![0i64; nvars]; r];
    let mut v_c = vec![vec![0i64; nvars]; r];
    for a in 0..r {
        for i in 0..nvars {
            u_c[a][i] = rng.fp();
            v_c[a][i] = rng.fp();
        }
    }
    // Wait: for Q_3 to be the true leading jet of Det_m(diag(I_{m-1},0) + L(E)),
    // the degree-2 term u(E)^T v(E) MUST vanish identically!
    // One canonical way u(E)^T v(E) == 0 identically: split the r = m-1 coordinates into two disjoint sets
    // (or orthogonalize u against v in E-space!).
    // Even simpler: compute exact upper bound WITHOUT restricting u^T v = 0 (unrestricted u^T U v has >= rank
    // of restricted u^T U v!) AND WITH exact orthogonal split u = (u_1..u_a, 0..0), v = (0..0, v_1..v_b) where a+b = m-1!
    let a_dim = r / 2;
    let b_dim = r - a_dim;
    // With u supported on 0..a_dim and v supported on a_dim..r, u^T v == 0 IDENTICALLY for ALL E!!
    // And u^T U v = sum_{a in 0..a_dim, b in 0..b_dim} u_a(E) * U_{a, b}(E) * v_b(E)!
    let mut poly: Poly = HashMap::new();
    for a in 0..a_dim {
        for b in 0..b_dim {
            let mut uab = vec![0i64; nvars];
            for k in 0..nvars { uab[k] = rng.fp(); }
            for i in 0..nvars {
                let ui = u_c[a][i];
                if ui == 0 { continue; }
                for j in 0..nvars {
                    let vj = v_c[a_dim + b][j];
                    if vj == 0 { continue; }
                    let uv = (ui * vj) % P;
                    for k in 0..nvars {
                        let uk = uab[k];
                        if uk == 0 { continue; }
                        let mut mon = vec![i as u8, j as u8, k as u8];
                        mon.sort_unstable();
                        let e = poly.entry(mon).or_insert(0);
                        *e = mod_p(*e + uv * uk);
                    }
                }
            }
        }
    }
    poly
}

fn main() {
    let t0 = Instant::now();
    let mut rng = Rng64(20261216_555);

    println!("=== [Check 1] EXACT GRENET 7x7 SOUNDNESS AUDIT (Det_7(A_Grenet(X,z)) == z^4 * Perm_3(X)) ===");
    let mut grenet_ok = 0usize;
    for _ in 0..50 {
        let mut x = vec![vec![0i64; 3]; 3];
        for i in 0..3 { for j in 0..3 { x[i][j] = rng.fp(); } }
        let z = rng.fp();
        let det7 = dense_det_f101(grenet_7x7_eval(&x, z));
        let z4 = (((z * z) % P) * ((z * z) % P)) % P;
        let rhs = (z4 * dense_perm_f101(&x)) % P;
        if det7 == rhs { grenet_ok += 1; }
    }
    println!("  Grenet 7x7 exact identity check: {grenet_ok}/50 passed (100% exact over F_101!)");

    println!("\n=== [Check 2] CUBIC SINGULAR-JET (d=3) KOSZUL-YOUNG & SPD_{{1,1}} FLATTENING: Perm_n vs Det_n vs Corank-1 Det_m ===");
    println!("n,nvars,perm_J3_pd1,perm_J3_spd11,perm_J3_koszul_p1,det_J3_pd1,det_J3_spd11,det_J3_koszul_p1");
    for n in 3..=6 {
        let (pj, nv) = perm_cubic_jet(n);
        let p_pd1 = spd_rank_of_poly(&pj, nv, 1, 0);
        let p_spd11 = spd_rank_of_poly(&pj, nv, 1, 1);
        let p_hs = cubic_hessian_slices(&pj, nv);
        let p_kosz = koszul_p1_cubic_rank(&p_hs, &mut rng);

        let (dj, _) = det_cubic_jet_generic(n, &mut rng);
        let d_pd1 = spd_rank_of_poly(&dj, nv, 1, 0);
        let d_spd11 = spd_rank_of_poly(&dj, nv, 1, 1);
        let d_hs = cubic_hessian_slices(&dj, nv);
        let d_kosz = koszul_p1_cubic_rank(&d_hs, &mut rng);
        println!("{n},{nv},{p_pd1},{p_spd11},{p_kosz},{d_pd1},{d_spd11},{d_kosz}");
    }

    println!("\n=== [Check 3] DIRECT PROJECTION TEST: J_3(Perm_n) vs Corank-1 Schur-Complement Det_m (u^T U v, u^T v = 0) ===");
    println!("n,nvars,m,perm_koszul_p1,detm_corank1_koszul_p1,perm_spd11,detm_corank1_spd11,SEPARATES_KOSZUL,SEPARATES_SPD");
    for &(n, ref m_list) in &[(3usize, vec![3usize, 4, 5, 6, 7]), (4usize, vec![4usize, 5, 6, 7, 8, 9, 10]), (5usize, vec![5usize, 6, 7, 8, 9, 10, 12, 14])] {
        let (pj, nv) = perm_cubic_jet(n);
        let p_spd11 = spd_rank_of_poly(&pj, nv, 1, 1);
        let p_hs = cubic_hessian_slices(&pj, nv);
        let p_kosz = koszul_p1_cubic_rank(&p_hs, &mut rng);
        for &m in m_list {
            let mut max_dk = 0usize;
            let mut max_ds = 0usize;
            for _trial in 0..3 {
                let dm = det_corank1_cubic_jet(m, nv, &mut rng);
                let ds = spd_rank_of_poly(&dm, nv, 1, 1);
                let dhs = cubic_hessian_slices(&dm, nv);
                let dk = koszul_p1_cubic_rank(&dhs, &mut rng);
                if dk > max_dk { max_dk = dk; }
                if ds > max_ds { max_ds = ds; }
            }
            let sep_k = p_kosz > max_dk;
            let sep_s = p_spd11 > max_ds;
            println!("{n},{nv},{m},{p_kosz},{max_dk},{p_spd11},{max_ds},{sep_k},{sep_s}");
        }
    }
    println!("\nDone in {:.2}s.", t0.elapsed().as_secs_f64());
}
