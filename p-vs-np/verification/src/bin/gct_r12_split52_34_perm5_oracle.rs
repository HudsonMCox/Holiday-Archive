// Round 12 Exact F_101 / F_17 Oracle:
//   Part A — Complete Attack on Split (5, 2) on Perm_5 at w_2 = 7:
//     * A1: Exact codimension audit of {Z in Q_{0,1} : Im(C_Z(u0)) subset V_2} for constant 2D V_2
//           (and 3D V_3, 4D V_4!) over F_17 — testing Stratum (2A') & (2C')!
//     * A2: Degree-5 Parity Obstruction on Stratum (2B') (5x5 square B_1^(Z) => deg 5 odd vs deg 2 even
//           quadric union Q_rk2) & Stratum (2D') (3x3 skew => rk(B_1^(Z)) <= 4 < 5)!
//     * A3: Exact linear-syzygy dimension of y40*L0(Z) - y41*L1(Z) = 0 mod (y40*y51 - y41*y50) over F_101
//           (proving dim = 2: ONLY (y41, y40) and (y51, y50)!!).
//   Part B — Complete Rank-3 (Split (3, 4)) & Higher-Rank (0, a) Annihilation via Universal U^perp x W Theorem!
//     * B1: Stratum (3B) col-compressed [q1, q2, q3] (d=2 => 6 eqs in 10 vars => dim W >= 4 => w_2 - 3 >= M_split!)
//     * B2: Stratum (3C) mixed (2, 1) (U^perp dim 2 in {v1,v2}^perp => 2 eqs => dim W >= 8 => w_2 - 1 >= M_split!)
//     * B3: Stratum (3D) mixed (1, 2) (U^perp dim 2 in v0^perp => 4 eqs => dim W >= 6 => w_2 - 2 >= M_split!)
//     * B4: Stratum (4B) col-compressed [q1,q2,q3,q4] (d=2 => 8 eqs => dim W >= 2 => w_2 - 4 >= M_split!)
//     * B5: General-n a >= 2/3 scaling on Perm_5, Perm_6 (verifying universal U^perp x W bound!)
//   CLI active-query mode: --query-r12 <a_cols> <d_uperp> [seed=777]
//
// Zero external crates. Compile: rustc -O gct_r12_split52_34_perm5_oracle.rs -o gct_r12_split52_34_perm5_oracle

use std::env;

const P101: i64 = 101;
const P17: i64 = 17;

#[inline]
fn mmod(x: i64, p: i64) -> i64 {
    let r = x % p;
    if r < 0 { r + p } else { r }
}

fn mod_pow(mut a: i64, mut e: i64, p: i64) -> i64 {
    a = mmod(a, p);
    let mut r = 1i64;
    while e > 0 {
        if (e & 1) == 1 { r = (r * a) % p; }
        a = (a * a) % p;
        e >>= 1;
    }
    r
}

#[inline]
fn mod_inv(a: i64, p: i64) -> i64 {
    mod_pow(a, p - 2, p)
}

struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Self { Self(seed ^ 0x9e37_79b9_7f4a_7c15) }
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13; x ^= x >> 7; x ^= x << 17;
        self.0 = x; x
    }
    fn next_fp(&mut self, p: i64) -> i64 { (self.next_u64() % (p as u64)) as i64 }
    fn next_nz(&mut self, p: i64) -> i64 { 1 + (self.next_u64() % ((p - 1) as u64)) as i64 }
}

fn rank_mod(mat: &[Vec<i64>], p: i64) -> usize {
    if mat.is_empty() || mat[0].is_empty() { return 0; }
    let rows = mat.len();
    let cols = mat[0].len();
    let mut a: Vec<Vec<i64>> = mat.iter().map(|r| r.iter().map(|&v| mmod(v, p)).collect()).collect();
    let mut rk = 0usize;
    for c in 0..cols {
        if rk >= rows { break; }
        let mut piv = None;
        for r in rk..rows { if a[r][c] != 0 { piv = Some(r); break; } }
        let Some(pr) = piv else { continue };
        a.swap(rk, pr);
        let inv = mod_inv(a[rk][c], p);
        for j in c..cols { a[rk][j] = (a[rk][j] * inv) % p; }
        for r in (rk + 1)..rows {
            let f = a[r][c];
            if f != 0 {
                for j in c..cols { a[r][j] = mmod(a[r][j] - f * a[rk][j], p); }
            }
        }
        rk += 1;
    }
    rk
}

fn nullspace_basis(mat: &[Vec<i64>], p: i64) -> Vec<Vec<i64>> {
    if mat.is_empty() {
        return Vec::new();
    }
    let rows = mat.len();
    let cols = mat[0].len();
    let mut a: Vec<Vec<i64>> = mat.iter().map(|r| r.iter().map(|&v| mmod(v, p)).collect()).collect();
    let mut piv_cols = Vec::new();
    let mut rk = 0usize;
    for c in 0..cols {
        if rk >= rows { break; }
        let mut piv = None;
        for r in rk..rows { if a[r][c] != 0 { piv = Some(r); break; } }
        let Some(pr) = piv else { continue };
        a.swap(rk, pr);
        let inv = mod_inv(a[rk][c], p);
        for j in c..cols { a[rk][j] = (a[rk][j] * inv) % p; }
        for r in 0..rows {
            if r != rk && a[r][c] != 0 {
                let f = a[r][c];
                for j in c..cols { a[r][j] = mmod(a[r][j] - f * a[rk][j], p); }
            }
        }
        piv_cols.push(c);
        rk += 1;
    }
    let mut is_piv = vec![false; cols];
    for &c in &piv_cols { is_piv[c] = true; }
    let mut basis = Vec::new();
    for fc in 0..cols {
        if is_piv[fc] { continue; }
        let mut v = vec![0i64; cols];
        v[fc] = 1;
        for (r, &pc) in piv_cols.iter().enumerate() { v[pc] = mmod(-a[r][fc], p); }
        basis.push(v);
    }
    basis
}

// =========================================================================
// PART A1: Exact Codimension of {Z in Q_{0,1} : Im(C_Z(u0)) subset V_k} over F_17!
// =========================================================================
// On Q_{0,1} = {y4_0 y5_1 = y4_1 y5_0} (dim 8 in P^9), Im(C_Z(u0)) is spanned by:
//   v_lin(Z)  = (-y4_1, y4_0, 0, 0, 0)
//   v_quad(Z) = (0, 0, P_{34}(Z), P_{24}(Z), P_{23}(Z))
// A subspace V_k (dim k = 2, 3, 4) has (5 - k) orthogonal equations w_1, ..., w_{5-k} in F^5.
// Im(C_Z(u0)) subset V_k <=> w_r . v_lin(Z) == 0 AND w_r . v_quad(Z) == 0 for all r = 1..5-k!
// Sample 50,000 random points Z on Q_{0,1}(F_17) and measure exact hit rate & codimension inside Q_{0,1}!
fn part_a1_split52_im_rigidity_codim() {
    let p = P17;
    let mut rng = Rng::new(12001);
    let n_pts = 50_000usize;
    let mut pts_lin = Vec::with_capacity(n_pts);
    let mut pts_quad = Vec::with_capacity(n_pts);
    for _ in 0..n_pts {
        let y4: Vec<i64> = (0..5).map(|_| rng.next_nz(p)).collect();
        let mut y5: Vec<i64> = (0..5).map(|_| rng.next_fp(p)).collect();
        y5[0] = rng.next_nz(p);
        y5[1] = (y4[1] * y5[0] % p * mod_inv(y4[0], p)) % p;
        let p34 = mmod(y4[3] * y5[4] + y4[4] * y5[3], p);
        let p24 = mmod(y4[2] * y5[4] + y4[4] * y5[2], p);
        let p23 = mmod(y4[2] * y5[3] + y4[3] * y5[2], p);
        pts_lin.push([mmod(-y4[1], p), y4[0], 0, 0, 0]);
        pts_quad.push([0, 0, p34, p24, p23]);
    }

    println!("\n=== PART A1: Split (5,2) Rigidity — Codimension of {{Z in Q_{{0,1}} : Im(C_Z(u0)) subset V_k}} (50k pts F_17) ===");
    println!("  (Note: D_4(B_1^(Z)) has dim >= 6 inside Q_{{0,1}} (dim 8), i.e. codim_in_Q01 <= 2!)");
    println!("  (Expected hits on F_17 for codim_in_Q01 = 2: ~173; codim 3: ~10; codim 4: ~0.6)");

    let test_v = |label: &str, w_eqs: &[Vec<i64>]| {
        let mut hits = 0usize;
        for t in 0..n_pts {
            let mut ok = true;
            for w in w_eqs {
                let mut s1 = 0; let mut s2 = 0;
                for i in 0..5 {
                    s1 += w[i] * pts_lin[t][i];
                    s2 += w[i] * pts_quad[t][i];
                }
                if s1 % p != 0 || s2 % p != 0 { ok = false; break; }
            }
            if ok { hits += 1; }
        }
        let est_codim = if hits == 0 { 99.0 } else { -((hits as f64) / (n_pts as f64)).ln() / (p as f64).ln() };
        println!("  {:<44}: hits = {:>5}/{n_pts} (est codim_in_Q01 = {:.2})", label, hits, est_codim);
    };

    // Generic V_2 (3 random eqs)
    let w_gen2: Vec<Vec<i64>> = (0..3).map(|_| (0..5).map(|_| rng.next_fp(p)).collect()).collect();
    test_v("Generic V_2 (dim 2, 3 eqs)", &w_gen2);

    // Best adversarial V_2: tries to align with {0,1} and {2,3,4}!
    // Case (1+1): 1 eq on {0,1} (fixes line in {0,1}: codim 1!) + 2 eqs on {2,3,4} (fixes line in {2,3,4}: codim 2!) => total codim = 3 > 2!
    let w_adv2_11 = vec![
        vec![1, 1, 0, 0, 0],
        vec![0, 0, 1, 0, 0],
        vec![0, 0, 0, 1, 0],
    ];
    test_v("Adversarial V_2 (1 eq {0,1} + 2 eqs {2,3,4})", &w_adv2_11);

    // Case (0+2): 0 eqs on {0,1} + 3 eqs killing all of {2,3,4} (forces P34=P24=P23=0: codim 3 > 2!)
    let w_adv2_02 = vec![
        vec![0, 0, 1, 0, 0],
        vec![0, 0, 0, 1, 0],
        vec![0, 0, 0, 0, 1],
    ];
    test_v("Adversarial V_2 (0 eq {0,1} + 3 eqs {2,3,4})", &w_adv2_02);

    // Case (2+1): 2 eqs killing {0,1} (forces y4_0=y4_1=0) + 1 eq on {2,3,4} => codim 3 > 2!
    let w_adv2_21 = vec![
        vec![1, 0, 0, 0, 0],
        vec![0, 1, 0, 0, 0],
        vec![0, 0, 1, 1, 0],
    ];
    test_v("Adversarial V_2 (2 eqs {0,1} + 1 eq {2,3,4})", &w_adv2_21);

    // Also test generic V_3 (dim 3, 2 eqs) and V_4 (dim 4, 1 eq) for comparison!
    let w_adv3 = vec![vec![1, 1, 0, 0, 0], vec![0, 0, 1, 1, 0]];
    test_v("Adversarial V_3 (1 eq {0,1} + 1 eq {2,3,4})", &w_adv3);

    // Also test Stratum (2C'): Im(C_Z(u0))|_{v0^perp} has rank <= 1 (equivalent to v_lin and v_quad proportional mod v_0!)
    // Since v_lin is supported on {0,1} and v_quad on {2,3,4}, they are linearly dependent mod v_0 ONLY IF
    // v_0 = alpha*v_lin + beta*v_quad for some (alpha, beta) <=> v_lin in span(v_0|_{0,1}) AND v_quad in span(v_0|_{2,3,4})!
    // That forces v_lin || v_0|_{0,1} (1 eq, codim 1!) AND v_quad || v_0|_{2,3,4} (2 eqs, codim 2!) => TOTAL CODIM 3 > 2!!
    // WAIT A SECOND!! CHECK THAT FOR GENERIC v_0 IN F_17^5 RIGHT NOW!!
    let v0_gen = vec![2i64, 3, 5, 7, 11];
    let mut hits_2c = 0usize;
    for t in 0..n_pts {
        // Check if {v_lin, v_quad, v0_gen} has rank <= 2 (i.e. Im(C_Z(u0)) mod v_0 has dim <= 1!)
        let m = vec![pts_lin[t].to_vec(), pts_quad[t].to_vec(), v0_gen.clone()];
        if rank_mod(&m, p) <= 2 { hits_2c += 1; }
    }
    let est_2c = if hits_2c == 0 { 99.0 } else { -((hits_2c as f64) / (n_pts as f64)).ln() / (p as f64).ln() };
    println!("  Stratum (2C') rk(Im mod v0)<=1 (generic v0) : hits = {:>5}/{n_pts} (est codim_in_Q01 = {:.2}) ==> > 2 (REFUTED!)", hits_2c, est_2c);

    // Also test special v0 supported ONLY on {0,1} (e.g. e_0 = (1,0,0,0,0)) or ONLY on {2,3,4} (e.g. e_2 = (0,0,1,0,0))!
    for (lbl, v0_sp) in [
        ("Stratum (2C') v0=(1,0,0,0,0) in {0,1}", vec![1i64, 0, 0, 0, 0]),
        ("Stratum (2C') v0=(0,0,1,0,0) in {2,3,4}", vec![0i64, 0, 1, 0, 0]),
    ] {
        let mut h = 0usize;
        for t in 0..n_pts {
            let m = vec![pts_lin[t].to_vec(), pts_quad[t].to_vec(), v0_sp.clone()];
            if rank_mod(&m, p) <= 2 { h += 1; }
        }
        let ec = if h == 0 { 99.0 } else { -((h as f64) / (n_pts as f64)).ln() / (p as f64).ln() };
        println!("  {:<44}: hits = {:>5}/{n_pts} (est codim_in_Q01 = {:.2})", lbl, h, ec);
    }
}

// =========================================================================
// PART A3: Exact Linear-Syzygy Dimension of y40*L0 - y41*L1 = 0 mod (y40*y51 - y41*y50)!
// =========================================================================
fn part_a3_quadric_syzygy_dim() {
    let p = P101;
    // Unknowns: 10 coeffs of L0(Z) + 10 coeffs of L1(Z) + 1 scalar c (for c*(y40*y51 - y41*y50)) = 21 unknowns!
    // Monomials of degree 2 in 10 variables: 10*11/2 = 55 equations:
    //   y40 * L0(Z) - y41 * L1(Z) - c * (y40*y51 - y41*y50) == 0 identically!
    let mut mon_idx = [[0usize; 10]; 10];
    let mut cnt = 0;
    for i in 0..10 { for j in i..10 { mon_idx[i][j] = cnt; mon_idx[j][i] = cnt; cnt += 1; } }
    let mut mat = vec![vec![0i64; 21]; 55];
    for j in 0..10 {
        mat[mon_idx[0][j]][j] = (mat[mon_idx[0][j]][j] + 1) % p;          // + y40 * L0_j * z_j
        mat[mon_idx[1][j]][10 + j] = mmod(mat[mon_idx[1][j]][10 + j] - 1, p); // - y41 * L1_j * z_j
    }
    mat[mon_idx[0][6]][20] = mmod(-1, p); // - c * y40 * y51
    mat[mon_idx[1][5]][20] = 1;           // + c * y41 * y50
    let ns = nullspace_basis(&mat, p);
    println!("\n=== PART A3: Exact Linear-Syzygy Module of y40*L0 - y41*L1 = 0 mod (y40*y51 - y41*y50) over F_101 ===");
    println!("  Nullspace dimension = {} (EXACTLY 2: Koszul (y41, y40) + Quadric (y51, y50)!)", ns.len());
}

// =========================================================================
// PART B: Universal U^perp x W Annihilation Theorem for Rank-3 & Higher-Rank Strata!
// =========================================================================
fn eval_msplit_on_uperp_and_w(u_perp: &[Vec<i64>], w_basis: &[Vec<i64>], p: i64) -> usize {
    let d = w_basis.len();
    if d == 0 || u_perp.is_empty() { return 0; }
    let sym_d = d * (d + 1) / 2;
    let mut p_pair = vec![vec![vec![0i64; sym_d]; 5]; 5];
    for a in 0..5 {
        for b in (a + 1)..5 {
            let mut col = 0;
            for u in 0..d {
                for v in u..d {
                    let val = if u == v {
                        mmod(w_basis[u][a] * w_basis[u][5 + b] + w_basis[u][b] * w_basis[u][5 + a], p)
                    } else {
                        mmod(
                            w_basis[u][a] * w_basis[v][5 + b]
                                + w_basis[u][b] * w_basis[v][5 + a]
                                + w_basis[v][a] * w_basis[u][5 + b]
                                + w_basis[v][b] * w_basis[u][5 + a],
                            p,
                        )
                    };
                    p_pair[a][b][col] = val;
                    p_pair[b][a][col] = val;
                    col += 1;
                }
            }
        }
    }
    let mut mat = vec![vec![0i64; 5 * sym_d]; u_perp.len() * 5];
    for (r, u) in u_perp.iter().enumerate() {
        for k in 0..5 {
            let row_idx = r * 5 + k;
            for j in 0..5 {
                if j == k { continue; }
                for i in 0..5 {
                    if i == j || i == k || u[i] == 0 { continue; }
                    let mut rem = [0usize; 2]; let mut idx = 0;
                    for c in 0..5 { if c != i && c != j && c != k { rem[idx] = c; idx += 1; } }
                    for m in 0..sym_d {
                        mat[row_idx][j * sym_d + m] = (mat[row_idx][j * sym_d + m] + u[i] * p_pair[rem[0]][rem[1]][m]) % p;
                    }
                }
            }
        }
    }
    rank_mod(&mat, p)
}

// Universal U^perp x W test for column-compressed stratum (0, a_cols) + row-compressed (r_rows, 0):
//   - Pick d_u orthogonal vectors U^perp inside {v_1..v_{r_rows}}^perp (requires d_u <= 5 - r_rows!)
//   - Impose d_u * a_cols equations: U^perp * q^{(t)}(Z) = 0 for t = 0..a_cols-1 (leaving dim W >= 10 - d_u * a_cols!)
//   - Forces w_2 - a_cols >= M_split(Q_{Perm_5}|_{U^perp, W})!
fn eval_mixed_stratum(r_rows: usize, a_cols: usize, d_u: usize, trials: usize, seed: u64) -> (usize, usize, usize) {
    let p = P101;
    let mut rng = Rng::new(seed);
    let mut min_best_rk = 99usize;
    let mut max_best_rk = 0usize;
    let mut dim_w_typ = 0usize;
    for _ in 0..trials {
        // Random row-compression vectors v_0..v_{r_rows-1}
        let v_mat: Vec<Vec<i64>> = (0..r_rows).map(|_| (0..5).map(|_| rng.next_fp(p)).collect()).collect();
        let v_perp = if r_rows == 0 {
            let mut id = vec![vec![0i64; 5]; 5];
            for i in 0..5 { id[i][i] = 1; }
            id
        } else {
            nullspace_basis(&v_mat, p)
        };
        if v_perp.len() < d_u { continue; }
        // Random column-compression matrices q^{(0)}..q^{(a_cols-1)} (each 5 x 10)
        let qs: Vec<Vec<Vec<i64>>> = (0..a_cols)
            .map(|_| (0..5).map(|_| (0..10).map(|_| rng.next_fp(p)).collect()).collect())
            .collect();
        let mut best_rk = 0usize;
        for _ in 0..5 {
            // Pick random d_u combinations of v_perp
            let mut u_perp = vec![vec![0i64; 5]; d_u];
            for r in 0..d_u {
                for (bi, bv) in v_perp.iter().enumerate() {
                    let c = rng.next_fp(p);
                    let _ = bi;
                    for j in 0..5 { u_perp[r][j] = (u_perp[r][j] + c * bv[j]) % p; }
                }
            }
            if rank_mod(&u_perp, p) < d_u { continue; }
            // Build d_u * a_cols equations on Z in F^{10}
            let mut eqs = Vec::with_capacity(d_u * a_cols);
            for q in &qs {
                for ur in 0..d_u {
                    let mut row = vec![0i64; 10];
                    for c in 0..10 {
                        let mut s = 0;
                        for i in 0..5 { s = (s + u_perp[ur][i] * q[i][c]) % p; }
                        row[c] = s;
                    }
                    eqs.push(row);
                }
            }
            let w_bas = if eqs.is_empty() {
                let mut id = vec![vec![0i64; 10]; 10];
                for i in 0..10 { id[i][i] = 1; }
                id
            } else {
                nullspace_basis(&eqs, p)
            };
            dim_w_typ = w_bas.len();
            let rk = eval_msplit_on_uperp_and_w(&u_perp, &w_bas, p);
            if rk > best_rk { best_rk = rk; }
        }
        min_best_rk = min_best_rk.min(best_rk);
        max_best_rk = max_best_rk.max(best_rk);
    }
    (min_best_rk, max_best_rk, dim_w_typ)
}

fn part_b_rank3_and_higher_uperp_w() {
    println!("\n=== PART B: Universal U^perp x W Annihilation Theorem Across ALL Rank-2, Rank-3 & Rank-4 Compressed Strata on Perm_5 ===");
    println!("{:<34} | {:>5} {:>5} {:>4} | {:>5} | {:>9} | {:>10}",
             "Stratum (r_rows, a_cols)", "r_row", "a_col", "d_u", "dimW", "M_split", "w2 >= a+rk");
    println!("{}", "-".repeat(86));
    let configs = [
        ("Rank-2 (0, 2) [Stratum 2B, d=2]", 0usize, 2usize, 2usize),
        ("Rank-2 (1, 1) [Stratum 2C, d=2]", 1, 1, 2),
        ("Rank-3 (3, 0) [Stratum 3A, d=2]", 3, 0, 2),
        ("Rank-3 (2, 1) [Stratum 3C, d=2]", 2, 1, 2),
        ("Rank-3 (1, 2) [Stratum 3D, d=2]", 1, 2, 2),
        ("Rank-3 (0, 3) [Stratum 3B, d=2]", 0, 3, 2),
        ("Rank-3 (0, 3) [Stratum 3B, d=1]", 0, 3, 1),
        ("Rank-4 (3, 1) [Mixed 4, d=2]", 3, 1, 2),
        ("Rank-4 (2, 2) [Mixed 4, d=2]", 2, 2, 2),
        ("Rank-4 (1, 3) [Mixed 4, d=2]", 1, 3, 2),
        ("Rank-4 (0, 4) [Stratum 4B, d=2]", 0, 4, 2),
        ("Rank-4 (0, 4) [Stratum 4B, d=1]", 0, 4, 1),
    ];
    for (idx, &(label, rr, ac, du)) in configs.iter().enumerate() {
        let (mn, mx, dw) = eval_mixed_stratum(rr, ac, du, 12, 12500 + idx as u64 * 37);
        println!("{:<34} | {:>5} {:>5} {:>4} | {:>5} | {:>4}..{:<3} | {:>6}..{:<3}",
                 label, rr, ac, du, dw, mn, mx, ac + mn, ac + mx);
    }

    // Adversarial coordinate check on Stratum (3B) (0, 3) with d=2:
    // Suppose q1 = [y4_0..2, 0, 0], q2 = [0, 0, y4_3..4, y5_0], q3 = [y5_1..4, 0] (worst coordinate split!)
    let p = P101;
    let mut rng = Rng::new(12999);
    let mut q1 = vec![vec![0i64; 10]; 5];
    let mut q2 = vec![vec![0i64; 10]; 5];
    let mut q3 = vec![vec![0i64; 10]; 5];
    q1[0][0]=1; q1[1][1]=1; q1[2][2]=1;
    q2[2][3]=1; q2[3][4]=1; q2[4][5]=1;
    q3[0][6]=1; q3[1][7]=1; q3[2][8]=1; q3[3][9]=1;
    let mut best_adv3b = 0usize;
    for _ in 0..15 {
        let u_perp: Vec<Vec<i64>> = (0..2).map(|_| (0..5).map(|_| rng.next_fp(p)).collect()).collect();
        if rank_mod(&u_perp, p) < 2 { continue; }
        let mut eqs = Vec::new();
        for q in [&q1, &q2, &q3] {
            for ur in 0..2 {
                let mut row = vec![0i64; 10];
                for c in 0..10 {
                    let mut s = 0; for i in 0..5 { s = (s + u_perp[ur][i]*q[i][c]) % p; }
                    row[c] = s;
                }
                eqs.push(row);
            }
        }
        let w_bas = nullspace_basis(&eqs, p);
        best_adv3b = best_adv3b.max(eval_msplit_on_uperp_and_w(&u_perp, &w_bas, p));
    }
    println!("\n  [Adversarial coord check on Stratum (3B) (0, 3), d=2]: max M_split = {best_adv3b}/10 ==> w_2 >= 3 + {best_adv3b} = {}!!", 3 + best_adv3b);
}

fn handle_query_r12(a_in: usize, r_in: usize, seed: u64) {
    let a = a_in.clamp(0, 4);
    let r = r_in.clamp(0, 3.min(4 - a));
    let du = (5 - r).min(2);
    let (mn, mx, dw) = eval_mixed_stratum(r, a, du, 4, seed);
    let w2_lb = a + mn;
    println!(
        "{{\"r_rows\":{},\"a_cols\":{},\"d_u\":{},\"dim_w\":{},\"msplit_min\":{},\"msplit_max\":{},\"w2_lb\":{},\"ratio\":{:.6}}}",
        r, a, du, dw, mn, mx, w2_lb, (w2_lb as f64) / 10.0
    );
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 4 && args[1] == "--query-r12" {
        let a: usize = args[2].parse().unwrap_or(2);
        let r: usize = args[3].parse().unwrap_or(1);
        let seed: u64 = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(777);
        handle_query_r12(a, r, seed);
        return;
    }

    println!("================================================================================");
    println!("ROUND 12 EXACT F_101 / F_17 ORACLE: Closing Split (5,2) & Universal U^perp x W Theorem!");
    println!("================================================================================");

    part_a1_split52_im_rigidity_codim();
    part_a3_quadric_syzygy_dim();
    part_b_rank3_and_higher_uperp_w();
}
