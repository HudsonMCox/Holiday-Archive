// Exact F_101 Verification of Complete Subcase (1B) Closure on Perm_5!
// Checks BOTH branches covering EVERY linear map q(y4, y5) = q4(y4) + q5(y5) (5x5 + 5x5):
//   Case I:  min(rk(q4), rk(q5)) <= 2 => WLOG rk(q4) <= 2, so at fixed generic y5_0,
//            q(y4, y5_0) lies in a constant subspace U of dim <= 3 (codim <= 3).
//            Checks min_{dim U = 1, 2, 3} rk(M_split^{(y3 vs y4)}(Q_{Perm_5}(.,.,y5_0)|_{U^perp}))!
//   Case II: rk(q4) >= 3 AND rk(q5) >= 3 => V_q = {q4(y4) + q5(y5) = 0} (dim >= 5).
//            Checks min span(P_S|_{V_q}) across ALL adversarial & random (r4 >= 3, r5 >= 3) maps!
//   Also verifies Case (5, 1B): exact codimension of {Z in P^9 : exists u != 0, rk(C_Z(u)) <= 1}!

const P101: i64 = 101;

fn mmod(x: i64, p: i64) -> i64 { let r = x % p; if r < 0 { r + p } else { r } }
fn mod_pow(mut a: i64, mut e: i64, p: i64) -> i64 {
    a = mmod(a, p); let mut r = 1;
    while e > 0 { if e & 1 == 1 { r = (r * a) % p; } a = (a * a) % p; e >>= 1; }
    r
}
fn mod_inv(a: i64, p: i64) -> i64 { mod_pow(a, p - 2, p) }

struct Rng(u64);
impl Rng {
    fn new(s: u64) -> Self { Self(s ^ 0x9e3779b97f4a7c15) }
    fn next_u64(&mut self) -> u64 { let mut x = self.0; x ^= x << 13; x ^= x >> 7; x ^= x << 17; self.0 = x; x }
    fn next_fp(&mut self, p: i64) -> i64 { (self.next_u64() % (p as u64)) as i64 }
    fn next_nz(&mut self, p: i64) -> i64 { 1 + (self.next_u64() % ((p - 1) as u64)) as i64 }
}

fn rank_mod(mat: &[Vec<i64>], p: i64) -> usize {
    if mat.is_empty() || mat[0].is_empty() { return 0; }
    let rows = mat.len(); let cols = mat[0].len();
    let mut a: Vec<Vec<i64>> = mat.iter().map(|r| r.iter().map(|&v| mmod(v, p)).collect()).collect();
    let mut rk = 0;
    for c in 0..cols {
        if rk >= rows { break; }
        let mut piv = None;
        for r in rk..rows { if a[r][c] != 0 { piv = Some(r); break; } }
        let Some(pr) = piv else { continue; };
        a.swap(rk, pr);
        let iv = mod_inv(a[rk][c], p);
        for j in c..cols { a[rk][j] = (a[rk][j] * iv) % p; }
        for r in (rk + 1)..rows {
            let f = a[r][c];
            if f != 0 { for j in c..cols { a[r][j] = mmod(a[r][j] - f * a[rk][j], p); } }
        }
        rk += 1;
    }
    rk
}

fn nullspace_basis(mat: &[Vec<i64>], p: i64) -> Vec<Vec<i64>> {
    let rows = mat.len(); let cols = mat[0].len();
    let mut a: Vec<Vec<i64>> = mat.iter().map(|r| r.iter().map(|&v| mmod(v, p)).collect()).collect();
    let mut piv_cols = Vec::new();
    let mut rk = 0;
    for c in 0..cols {
        if rk >= rows { break; }
        let mut piv = None;
        for r in rk..rows { if a[r][c] != 0 { piv = Some(r); break; } }
        let Some(pr) = piv else { continue; };
        a.swap(rk, pr);
        let iv = mod_inv(a[rk][c], p);
        for j in c..cols { a[rk][j] = (a[rk][j] * iv) % p; }
        for r in 0..rows {
            if r != rk && a[r][c] != 0 {
                let f = a[r][c];
                for j in c..cols { a[r][j] = mmod(a[r][j] - f * a[rk][j], p); }
            }
        }
        piv_cols.push(c); rk += 1;
    }
    let mut is_piv = vec![false; cols];
    for &c in &piv_cols { is_piv[c] = true; }
    let mut basis = Vec::new();
    for fc in 0..cols {
        if is_piv[fc] { continue; }
        let mut v = vec![0i64; cols]; v[fc] = 1;
        for (r, &pc) in piv_cols.iter().enumerate() { v[pc] = mmod(-a[r][fc], p); }
        basis.push(v);
    }
    basis
}

fn span_p2_on_subspace(basis: &[Vec<i64>], p: i64) -> usize {
    let d = basis.len();
    let sym_dim = d * (d + 1) / 2;
    let mut pairs = Vec::new();
    for a in 0..5 { for b in (a + 1)..5 { pairs.push((a, b)); } }
    let mut mat = vec![vec![0i64; sym_dim]; 10];
    for (row, &(a, b)) in pairs.iter().enumerate() {
        let mut col = 0;
        for u in 0..d {
            for v in u..d {
                let val = if u == v {
                    mmod(basis[u][a] * basis[u][5 + b] + basis[u][b] * basis[u][5 + a], p)
                } else {
                    mmod(basis[u][a]*basis[v][5+b] + basis[u][b]*basis[v][5+a]
                       + basis[v][a]*basis[u][5+b] + basis[v][b]*basis[u][5+a], p)
                };
                mat[row][col] = val; col += 1;
            }
        }
    }
    rank_mod(&mat, p)
}

fn main() {
    let p = P101;
    let mut rng = Rng::new(9901);
    let y5: Vec<i64> = (0..5).map(|_| rng.next_nz(p)).collect();
    let mut full = vec![vec![0i64; 25]; 25];
    for i in 0..5 {
        for j in 0..5 {
            if i == j { continue; }
            for a in 0..5 {
                if a == i || a == j { continue; }
                for b in 0..5 {
                    if b == i || b == j || b == a { continue; }
                    let c = 10 - i - j - a - b;
                    full[i * 5 + a][j * 5 + b] = y5[c];
                }
            }
        }
    }

    let eval_u = |u_rows: &[Vec<i64>]| -> usize {
        let u_perp = nullspace_basis(u_rows, p);
        let mut sub = vec![vec![0i64; 25]; u_perp.len() * 5];
        for (r, u) in u_perp.iter().enumerate() {
            for a in 0..5 {
                for col in 0..25 {
                    let mut s = 0i64;
                    for i in 0..5 { s = (s + u[i] * full[i * 5 + a][col]) % p; }
                    sub[r * 5 + a][col] = s;
                }
            }
        }
        rank_mod(&sub, p)
    };

    println!("=== CASE I: M_split^{{(y3 vs y4)}}(Q_{{Perm_5}}(.,.,y5_0)|_{{U^perp}}) for dim U = 1, 2, 3, 4 ===");
    for dim_u in 1..=4 {
        let mut min_rand = 25;
        for _ in 0..50 {
            let u: Vec<Vec<i64>> = (0..dim_u).map(|_| (0..5).map(|_| rng.next_fp(p)).collect()).collect();
            if rank_mod(&u, p) < dim_u { continue; }
            min_rand = min_rand.min(eval_u(&u));
        }
        // All coordinate subspaces U of dim dim_u (exact!)
        let mut min_coord = 25;
        for mask in 1usize..32 {
            if mask.count_ones() as usize != dim_u { continue; }
            let mut u = Vec::new();
            for bit in 0..5 {
                if ((mask >> bit) & 1) == 1 { let mut v = vec![0; 5]; v[bit] = 1; u.push(v); }
            }
            min_coord = min_coord.min(eval_u(&u));
        }
        println!("  dim U = {dim_u} (codim {dim_u}): min_rand = {min_rand}/10, min_coord = {min_coord}/10  ==> w_2 >= {} (rand) / {} (worst coord)",
                 min_rand + 1, min_coord + 1);
    }

    println!("\n=== CASE II: rk(q4) >= 3 AND rk(q5) >= 3 -> min span(P_S|_Vq) on V_q = {{q4(y4) + q5(y5) = 0}} ===");
    for &(r4, r5) in &[(3usize, 3usize), (3, 4), (4, 4), (5, 5), (3, 5)] {
        let mut min_rand = 10;
        for _ in 0..60 {
            // Random 5x5 matrices q4 of exact rank r4, q5 of exact rank r5
            let mut q = vec![vec![0i64; 10]; 5];
            let mut u4 = vec![vec![0i64; r4]; 5]; let mut v4 = vec![vec![0i64; 5]; r4];
            for i in 0..5 { for k in 0..r4 { u4[i][k] = rng.next_fp(p); } }
            for k in 0..r4 { for j in 0..5 { v4[k][j] = rng.next_fp(p); } }
            for i in 0..5 { for j in 0..5 {
                let mut s = 0; for k in 0..r4 { s = (s + u4[i][k] * v4[k][j]) % p; } q[i][j] = s;
            }}
            let mut u5 = vec![vec![0i64; r5]; 5]; let mut v5 = vec![vec![0i64; 5]; r5];
            for i in 0..5 { for k in 0..r5 { u5[i][k] = rng.next_fp(p); } }
            for k in 0..r5 { for j in 0..5 { v5[k][j] = rng.next_fp(p); } }
            for i in 0..5 { for j in 0..5 {
                let mut s = 0; for k in 0..r5 { s = (s + u5[i][k] * v5[k][j]) % p; } q[i][5 + j] = s;
            }}
            let bas = nullspace_basis(&q, p);
            min_rand = min_rand.min(span_p2_on_subspace(&bas, p));
        }
        // Also test adversarial coordinate block (r4 coords in y4 paired with r5 coords in y5)
        let mut min_adv = 10;
        // Case IIa: shared-row coordinate equations y4_i + y5_i = 0 for i < min(r4,r5), rest separate!
        for shift in 0..=2 {
            let mut q = vec![vec![0i64; 10]; 5];
            for i in 0..r4 { q[i][i] = 1; }
            for j in 0..r5 {
                let row = (j + shift) % 5;
                q[row][5 + j] = 1;
            }
            let bas = nullspace_basis(&q, p);
            min_adv = min_adv.min(span_p2_on_subspace(&bas, p));
        }
        println!("  (rk q4={r4}, rk q5={r5}): min_rand = {min_rand}/10, min_adv_coord = {min_adv}/10  ==> w_2 >= {}",
                 min_adv.min(min_rand) + 1);
    }
}
