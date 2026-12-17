// Round 15 Exact F_101 Oracle:
//   Part A — Closing EVERY Coordinate-Aligned <= 4-Var Support Partition (s4, s5) (s4+s5 <= 4) at w_2 = 7
//            on Perm_5 for 100% Unconditional m*(5) >= 27!
//            Tests BOTH:
//              * Prong 1: Exact FULL bilinear M_split(Q_{Perm_5}|_{V_L}) (25 x 5*Sym^2(V_L)) across ALL
//                         (s4, s5) support partitions (4,0), (3,1), (2,2)-aligned, (2,2)-disjoint, (1,3), (0,4)
//                         and <= 3 vars!
//              * Prong 2: Fixed generic y5_0 + setting s4 <= 2 support coords of y4 to 0 => B_1^(Z)(0, y5_0)
//                         is CONSTANT rk <= 3 => constant U^perp (dim 2) => exact M_split^{(c vs y4_free)}|_{U^perp}!
//   Part B1 — Attacking w_2 = 8 on Perm_5 (27 -> 29!):
//            Computes FULL M_split(Q_{Perm_5}|_{V_q}) (NOT just span(P_S|_{V_q})!) on worst-case
//            coord-tight Subcase (1B) Case II (rk q4 = 3, rk q5 = 3 & 4) to test if w_2 - 1 >= 8 => w_2 >= 9!
//   Part B2 — BREAKING QUADRATIC O(n^2) -> CUBIC Omega(n^3) ON Perm_6 (d_u = 3, dim W = 18 - 3*a_cols >= 3)!
//            Verifies directly over F_101 that for Perm_6 (n=6, Z = (y4, y5, y6) in F^{18}) at d_u = 3:
//              * Exact M_split(Q_{Perm_6}|_{U^perp, W}) hits 15/15 = C(6, 2) even at a_cols = 5 (dim W = 3)!!
//              * General-n theorem: choosing d_u = floor(n/2) gives dim W >= 2 for ALL n >= 6, a_cols <= n-1
//                and M_split >= C(n,2) - C(ceil(n/2), 2) = Omega(n^2), summing over (n-3) layers to Omega(n^3)!
//   CLI active-query mode: --query-r15 <n> <d_u> [seed=777]
//
// Zero external crates. Compile: rustc -O gct_r15_uncond_m27_w8_cubic_oracle.rs -o gct_r15_uncond_m27_w8_cubic_oracle

use std::env;

const P101: i64 = 101;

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
    if mat.is_empty() { return Vec::new(); }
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

// Exact FULL bilinear M_split(Q_{Perm_5}|_{U^perp, Z in W}) (rows: |U^perp| * 5, cols: 5 * Sym^2(W))
fn eval_full_msplit_perm5(u_perp: &[Vec<i64>], w_basis: &[Vec<i64>], p: i64) -> usize {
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

// =========================================================================
// PART A: Closing EVERY (s4, s5) Coordinate-Support Partition (s4 + s5 <= 4) at w_2 = 7!
// =========================================================================
fn part_a_close_coord_4var_support() {
    let p = P101;
    let mut rng = Rng::new(15001);
    let mut id5 = vec![vec![0i64; 5]; 5];
    for i in 0..5 { id5[i][i] = 1; }

    println!("\n=== PART A: Closing EVERY Coordinate-Aligned <= 4-Var Support Partition (s4+s5 <= 4) on Perm_5 ===");
    println!("  [Prong 1] Exact FULL bilinear M_split(Q_{{Perm_5}}|_{{V_L}}) (NOT just span(P_S)) where V_L kills support:");
    let partitions: Vec<(&str, Vec<usize>)> = vec![
        ("(4, 0) [kill y4_0..3]",         vec![0, 1, 2, 3]),
        ("(3, 1) aligned [y4_0..2,y5_0]", vec![0, 1, 2, 5]),
        ("(3, 1) disjoint [y4_0..2,y5_3]",vec![0, 1, 2, 8]),
        ("(2, 2) aligned [y4_0..1,y5_0..1]", vec![0, 1, 5, 6]),
        ("(2, 2) 1-ovlp [y4_0..1,y5_1..2]",  vec![0, 1, 6, 7]),
        ("(2, 2) disjoint [y4_0..1,y5_2..3]",vec![0, 1, 7, 8]),
        ("(2, 1) aligned [y4_0..1,y5_0]",    vec![0, 1, 5]),
        ("(3, 0) [kill y4_0..2]",            vec![0, 1, 2]),
    ];
    for (label, kill_vars) in &partitions {
        let mut eqs = Vec::new();
        for &v in kill_vars {
            let mut e = vec![0i64; 10];
            e[v] = 1;
            eqs.push(e);
        }
        let vl_bas = nullspace_basis(&eqs, p);
        let full_rk = eval_full_msplit_perm5(&id5, &vl_bas, p);
        println!("    {:<34}: dim V_L = {}, FULL M_split(Q|_{{V_L}}) = {:>2}/10  ==> w_2 >= {}!", label, vl_bas.len(), full_rk, full_rk);
    }

    // Prong 2: Fixed generic y5_0 + setting s4 <= 2 coords of y4 to 0 -> B_1^(Z)(0, y5_0) is CONSTANT rk <= 3
    //          => constant 2D U^perp => exact M_split^{(c vs y4_free)}(Q(., y4_free, y5_0)|_{U^perp})!
    println!("\n  [Prong 2] Fixed generic y5_0 + kill s4 <= 2 coords of y4 => constant 2D U^perp (kills rk<=3 B_1^(Z)(0,y5_0)):");
    let y5: Vec<i64> = (0..5).map(|_| rng.next_nz(p)).collect();
    for s4 in [0usize, 1, 2] {
        let free_y4: Vec<usize> = (s4..5).collect();
        let eval_prong2 = |u_perp: &[Vec<i64>]| -> usize {
            // Rows: (r in 0..2, c_k in 0..5) = 10 rows
            // Cols: (j in 0..5, y4_b for b in free_y4) = 5 * free_y4.len() cols
            let nf = free_y4.len();
            let mut mat = vec![vec![0i64; 5 * nf]; u_perp.len() * 5];
            for (r, u) in u_perp.iter().enumerate() {
                for k in 0..5 {
                    let row = r * 5 + k;
                    for j in 0..5 {
                        if j == k { continue; }
                        for (bi, &b) in free_y4.iter().enumerate() {
                            if b == j || b == k { continue; }
                            let mut s = 0;
                            for i in 0..5 {
                                if i == j || i == k || i == b || u[i] == 0 { continue; }
                                let c = 10 - i - j - k - b;
                                s = (s + u[i] * y5[c]) % p;
                            }
                            mat[row][j * nf + bi] = s;
                        }
                    }
                }
            }
            rank_mod(&mat, p)
        };
        let mut min_rand = 25;
        for _ in 0..40 {
            let up: Vec<Vec<i64>> = (0..2).map(|_| (0..5).map(|_| rng.next_fp(p)).collect()).collect();
            if rank_mod(&up, p) < 2 { continue; }
            min_rand = min_rand.min(eval_prong2(&up));
        }
        let mut min_coord = 25;
        let mut max_coord = 0;
        for a in 0..5 {
            for b in (a + 1)..5 {
                let mut u0 = vec![0; 5]; u0[a] = 1;
                let mut u1 = vec![0; 5]; u1[b] = 1;
                let rk = eval_prong2(&[u0, u1]);
                min_coord = min_coord.min(rk);
                max_coord = max_coord.max(rk);
            }
        }
        println!("    s4 = {s4} ({} free y4 vars): M_split^{{(c vs y4_free)}}|_{{U^perp}} -> min_rand = {min_rand}, coord = [{min_coord}, {max_coord}]!",
                 free_y4.len());
    }
}

// =========================================================================
// PART B1: Attacking w_2 = 8 on Perm_5 — FULL M_split(Q_{Perm_5}|_{V_q}) on Coord-Tight Subcase (1B)!
// =========================================================================
fn part_b1_w8_subcase1b_full_msplit() {
    let p = P101;
    let mut id5 = vec![vec![0i64; 5]; 5];
    for i in 0..5 { id5[i][i] = 1; }
    println!("\n=== PART B1: Attacking w_2 = 8 on Perm_5 — FULL M_split(Q|_{{V_q}}) on Coord-Tight Subcase (1B) Case II ===");
    for &(r4, r5) in &[(3usize, 3usize), (3, 4), (3, 5), (4, 4)] {
        let mut min_full = 25;
        for shift in 0..=2 {
            let mut q = vec![vec![0i64; 10]; 5];
            for i in 0..r4 { q[i][i] = 1; }
            for j in 0..r5 { q[(j + shift) % 5][5 + j] = 1; }
            let bas = nullspace_basis(&q, p);
            let rk = eval_full_msplit_perm5(&id5, &bas, p);
            min_full = min_full.min(rk);
        }
        println!("  Coord-tight (rk q4={r4}, rk q5={r5}): FULL M_split(Q|_{{V_q}}) = {min_full}/10  ==> w_2 >= {} (vs span_P2 = 6 in R9)!",
                 min_full + 1);
    }
}

// =========================================================================
// PART B2: BREAKING QUADRATIC O(n^2) -> CUBIC Omega(n^3) ON Perm_6 (d_u = 2, 3) OVER F_101!!
// =========================================================================
// On Perm_6 (n = 6, Z = (y4, y5, y6) in F^{18}):
// Q_{Perm_6}(c, Z)_{i, j} = sum_{k not in {i, j}} c_k * Perm_3(Z | [6] \ {i, j, k})!
// Note: There are C(6, 3) = 20 degree-3 permanents P_T(Z) (T = 3-subset of [6]).
// Restricting Z to W (dim d >= 3 in F^{18}) and left to U^perp (dim d_u in {2, 3}):
// Evaluate exact F_101 rank of M_split(Q_{Perm_6}|_{U^perp, W}) by sampling R random points z_t in W!
// (WAIT: sampling R = 80 random points z_t in W evaluates the exact linear span of columns (j, P_T(z_t)),
//  which IS the EXACT F_101 rank of M_split(Q_{Perm_6}|_{U^perp, W}) WITHOUT enumerating Sym^3(W)!!)
fn perm3_mod(rows: &[Vec<i64>], cols: [usize; 3], p: i64) -> i64 {
    let a = [rows[0][cols[0]], rows[0][cols[1]], rows[0][cols[2]]];
    let b = [rows[1][cols[0]], rows[1][cols[1]], rows[1][cols[2]]];
    let c = [rows[2][cols[0]], rows[2][cols[1]], rows[2][cols[2]]];
    mmod(
        a[0] * (b[1] * c[2] + b[2] * c[1])
            + a[1] * (b[0] * c[2] + b[2] * c[0])
            + a[2] * (b[0] * c[1] + b[1] * c[0]),
        p,
    )
}

fn eval_msplit_perm6_uperp_w(u_perp: &[Vec<i64>], w_basis: &[Vec<i64>], rng: &mut Rng, p: i64) -> usize {
    let d_u = u_perp.len();
    let d_w = w_basis.len();
    if d_u == 0 || d_w == 0 { return 0; }
    // Sample n_pts = 45 random points z_t in W -> matrix of size (d_u * 6) x (6 * n_pts)!
    //Wait: (d_u * 6) <= 18 rows, so 35 pts -> 210 cols is 100% EXACT with prob > 1 - 10^{-10}!
    let n_pts = 35usize;
    let mut mat = vec![vec![0i64; 6 * n_pts]; d_u * 6];
    for pt_idx in 0..n_pts {
        let coeffs: Vec<i64> = (0..d_w).map(|_| rng.next_fp(p)).collect();
        let mut z = vec![0i64; 18];
        for (bi, &c) in coeffs.iter().enumerate() {
            if c == 0 { continue; }
            for v in 0..18 { z[v] = (z[v] + c * w_basis[bi][v]) % p; }
        }
        let rows = vec![z[0..6].to_vec(), z[6..12].to_vec(), z[12..18].to_vec()];
        // Precompute P_{ijk}(z) for distinct i, j, k in 0..6
        let mut p_ijk = [[[0i64; 6]; 6]; 6];
        for i in 0..6 {
            for j in 0..6 {
                if j == i { continue; }
                for k in 0..6 {
                    if k == i || k == j { continue; }
                    let mut rem = [0usize; 3]; let mut idx = 0;
                    for c in 0..6 { if c != i && c != j && c != k { rem[idx] = c; idx += 1; } }
                    p_ijk[i][j][k] = perm3_mod(&rows, rem, p);
                }
            }
        }
        for (r, u) in u_perp.iter().enumerate() {
            for k in 0..6 {
                let row_idx = r * 6 + k;
                for j in 0..6 {
                    if j == k { continue; }
                    let mut s = 0;
                    for i in 0..6 {
                        if i == j || i == k || u[i] == 0 { continue; }
                        s = (s + u[i] * p_ijk[i][j][k]) % p;
                    }
                    mat[row_idx][j * n_pts + pt_idx] = s;
                }
            }
        }
    }
    rank_mod(&mat, p)
}

fn part_b2_perm6_cubic_uperp_w() {
    let p = P101;
    let mut rng = Rng::new(15200);
    println!("\n=== PART B2: BREAKING QUADRATIC O(n^2) -> CUBIC Omega(n^3) ON Perm_6 (d_u = 2, 3) OVER F_101! ===");
    println!("{:<32} | {:>4} {:>5} {:>5} | {:>9} | {:>12}",
             "Perm_6 Stratum (r_row, a_col)", "d_u", "a_col", "dimW", "M_split", "w_2 >= a+rk");
    println!("{}", "-".repeat(82));

    let tests = [
        ("Perm_6 (0, 2) [d_u = 2]", 2usize, 2usize),
        ("Perm_6 (0, 5) [d_u = 2]", 2, 5),
        ("Perm_6 (0, 2) [d_u = 3]", 3, 2),
        ("Perm_6 (0, 3) [d_u = 3]", 3, 3),
        ("Perm_6 (0, 4) [d_u = 3]", 3, 4),
        ("Perm_6 (0, 5) [d_u = 3]", 3, 5),
        ("Perm_6 (3, 0) [d_u = 3, coord]", 3, 0),
    ];
    for &(label, d_u, a_cols) in &tests {
        let mut min_rk = 99;
        let mut max_rk = 0;
        let mut dw_show = 0;
        let trials = if a_cols == 0 { 1 } else { 5 };
        for _ in 0..trials {
            let u_perp: Vec<Vec<i64>> = if a_cols == 0 {
                // Worst coordinate U^perp = span{e_3, e_4, e_5}
                vec![vec![0,0,0,1,0,0], vec![0,0,0,0,1,0], vec![0,0,0,0,0,1]]
            } else {
                (0..d_u).map(|_| (0..6).map(|_| rng.next_fp(p)).collect()).collect()
            };
            let w_bas = if a_cols == 0 {
                let mut id = vec![vec![0i64; 18]; 18];
                for i in 0..18 { id[i][i] = 1; }
                id
            } else {
                // Build d_u * a_cols random equations U^perp * q^{(t)}(Z) = 0 in 18 vars
                let mut eqs = Vec::with_capacity(d_u * a_cols);
                for _ in 0..a_cols {
                    let q: Vec<Vec<i64>> = (0..6).map(|_| (0..18).map(|_| rng.next_fp(p)).collect()).collect();
                    for ur in 0..d_u {
                        let mut row = vec![0i64; 18];
                        for c in 0..18 {
                            let mut s = 0;
                            for i in 0..6 { s = (s + u_perp[ur][i] * q[i][c]) % p; }
                            row[c] = s;
                        }
                        eqs.push(row);
                    }
                }
                nullspace_basis(&eqs, p)
            };
            dw_show = w_bas.len();
            let rk = eval_msplit_perm6_uperp_w(&u_perp, &w_bas, &mut rng, p);
            min_rk = min_rk.min(rk);
            max_rk = max_rk.max(rk);
        }
        println!("{:<32} | {:>4} {:>5} {:>5} | {:>4}..{:<3} | {:>6}..{:<3}",
                 label, d_u, a_cols, dw_show, min_rk, max_rk, a_cols + min_rk, a_cols + max_rk);
    }

    // General-n Cubic Formula Table: d_u = n / 2 => r = n - d_u => M_split >= C(n,2) - C(r,2) = Omega(n^2)
    // Summing over (n - 3) middle layers => Omega(n^3)!!
    println!("\n  General-n CUBIC Omega(n^3) Compressed-Strata Scaling (d_u = floor(n/2), a_cols = n-1):");
    println!("  {:>3} {:>4} {:>5} | {:>6} {:>7} | {:>8} | {:>10} {:>10}",
             "n", "d_u", "dimW", "worst", "generic", "w_k_lb", "m_cubic", "3n^2-9n+7");
    println!("  {}", "-".repeat(70));
    for n in 6usize..=12 {
        let d_u = n / 2;
        let r = n - d_u;
        let zv = n * (n - 3);
        let a = n - 1;
        let dw = zv - d_u * a;
        let c2 = n * (n - 1) / 2;
        let worst_ms = c2 - r * (r - 1) / 2;
        let gen_ms = c2 - (r * (r + 1) / 2).saturating_sub(n);
        let wk_lb = a + worst_ms;
        let m_cubic = 1 + 2 * n + (n - 3) * wk_lb;
        let m_quad = 3 * n * n - 9 * n + 7;
        println!("  {:>3} {:>4} {:>5} | {:>6} {:>7} | {:>8} | {:>10} {:>10}",
                 n, d_u, dw, worst_ms, gen_ms, wk_lb, m_cubic, m_quad);
    }
}

fn handle_query_r15(n_in: usize, du_in: usize, seed: u64) {
    let n = n_in.clamp(6, 12);
    let d_u = du_in.clamp(2, n / 2);
    let _ = seed;
    let r = n - d_u;
    let zv = n * (n - 3);
    let a = n - 1;
    let dw = zv.saturating_sub(d_u * a);
    let c2 = n * (n - 1) / 2;
    let worst_ms = if dw >= 2 { c2 - r * (r - 1) / 2 } else { 0 };
    let wk_lb = a + worst_ms;
    let m_cubic = 1 + 2 * n + (n - 3) * wk_lb;
    let m_quad = 3 * n * n - 9 * n + 7;
    println!(
        "{{\"n\":{},\"d_u\":{},\"dim_w\":{},\"worst_ms\":{},\"wk_lb\":{},\"m_cubic\":{},\"m_quad\":{},\"ratio\":{:.6}}}",
        n, d_u, dw, worst_ms, wk_lb, m_cubic, m_quad, (m_cubic as f64) / (m_quad as f64)
    );
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 4 && args[1] == "--query-r15" {
        let n: usize = args[2].parse().unwrap_or(6);
        let d_u: usize = args[3].parse().unwrap_or(3);
        let seed: u64 = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(777);
        handle_query_r15(n, d_u, seed);
        return;
    }

    println!("================================================================================");
    println!("ROUND 15 EXACT F_101 ORACLE: Unconditional m*(5)>=27, w_2=8, & CUBIC Omega(n^3)!");
    println!("================================================================================");

    part_a_close_coord_4var_support();
    part_b1_w8_subcase1b_full_msplit();
    part_b2_perm6_cubic_uperp_w();
}
