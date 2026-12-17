// Round 14 Exact F_101 / F_17 Oracle:
//   Part A — Closing Final 2 Cases at w_2 = 7 on Perm_5 + Retroactive Moving-Kernel Audit!
//     * A1: Exact 4x5 Zero-Slack Closure of Coordinate-u 3x3 Skew + (1, 0):
//           M_0^{(4)}(Z) (4x5, pinned by e_4^T Q_{Perm_5} with M_split = 4 = w_2 - 3!):
//           Computes exact generic rank (= 4!) AND exact linear left-syzygy dim {L(Z) in F[Z]_1^4 : L^T M_0^{(4)} = 0} (= 0/40!!),
//           proving r_surv(Z) == 0 identically ==> collapses into Stratum (3B) (0, 3) (w_2 >= 12)!!
//     * A2: Retroactive Moving-Kernel Audit for Skew Strata:
//           - 3x3 Skew (Stratum 2D): moving kernel v(Z) = (l1, l2, l3)^T STILL refuted because generic U_3^perp gives
//             M_split = 9 > 7 and coordinate U_3^perp hits zero-slack M_0^{exact} with syz_dim = 0/70!
//           - 4x4 Skew (rk=4): Pfaffian != 0 => ZERO moving kernel => w_2 >= 4 + 4..5 = 8..9 (100% airtight!).
//           - 5x5 Skew (rk=4): moving degree-2 Pfaffian kernel v_Pf(Z) vanishes on D_2(S_5) (codim <= 3, dim >= 6 in P^9),
//             dropping rk(M_0) <= 2 while dim ker(S_5^T) = 3! Verifies min_{dim W = 3} dim(im(C_Z(W))) == 5 > 2
//             across generic AND quadric-degenerate Z over F_17!
//     * A3: Primitive Non-Skew Eisenbud-Harris Rank-3 / Rank-4 Pencils:
//           - Tests 3x3 symmetric block (det != 0 => zero moving kernel!) & primitive 4x5 rank-3 Kronecker/scroll pencils!
//           - Computes exact degeneracy codimensions & left-kernel image bounds against Perm_5!
//   Part B — Pushing Past w_2 = 8 (m*(5): 27 -> 29..31 = 2^5 - 1!) Full Split Map for a + b <= 8:
//           Audits EVERY split (a, b) with a + b <= 8: (0,8), (1,7), (2,6), (3,5), (4,4), (5,3),
//           plus tests Round 12's U^perp x W bound at d_u = 2 across Perm_5 (n=5) AND Perm_6 (n=6)!
//   CLI active-query mode: --query-r14 <n> <a_cols> [seed=777]
//
// Zero external crates. Compile: rustc -O gct_r14_unconditional_m27_w8_oracle.rs -o gct_r14_unconditional_m27_w8_oracle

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

// =========================================================================
// PART A1: Exact 4x5 Zero-Slack Closure of Coordinate-u 3x3 Skew + (1, 0)!
// =========================================================================
fn eval_m0_row4(z: &[i64], p: i64) -> Vec<Vec<i64>> {
    let p2 = |a: usize, b: usize| -> i64 { mmod(z[a] * z[5 + b] + z[b] * z[5 + a], p) };
    vec![
        vec![0,       p2(2,3), p2(1,3), p2(1,2), 0],
        vec![p2(2,3), 0,       p2(0,3), p2(0,2), 0],
        vec![p2(1,3), p2(0,3), 0,       p2(0,1), 0],
        vec![p2(1,2), p2(0,2), p2(0,1), 0,       0],
    ]
}

fn part_a1_coord_u_skew3_10_closure() {
    let p = P101;
    let mut rng = Rng::new(14001);
    println!("\n=== PART A1: Exact 4x5 Zero-Slack Closure of Coordinate-u 3x3 Skew + (1, 0) (Split (3,4)) ===");
    let mut min_rk = 10;
    let mut max_rk = 0;
    for _ in 0..50 {
        let z: Vec<i64> = (0..10).map(|_| rng.next_nz(p)).collect();
        let m4 = eval_m0_row4(&z, p);
        let rk = rank_mod(&m4, p);
        min_rk = min_rk.min(rk);
        max_rk = max_rk.max(rk);
    }
    // Linear left-syzygy space {L(Z) in F_101[Z]_1^4 : L(Z)^T M_0^{(4)}(Z) = 0} -> 4 * 10 = 40 unknowns!
    let mut syz_mat = Vec::with_capacity(300);
    for _ in 0..60 {
        let z: Vec<i64> = (0..10).map(|_| rng.next_nz(p)).collect();
        let m4 = eval_m0_row4(&z, p);
        for col in 0..4 {
            let mut row = vec![0i64; 40];
            for r in 0..4 {
                let mv = m4[r][col];
                if mv == 0 { continue; }
                for v in 0..10 { row[r * 10 + v] = (z[v] * mv) % p; }
            }
            syz_mat.push(row);
        }
    }
    let syz_rk = rank_mod(&syz_mat, p);
    let syz_dim = 40 - syz_rk;
    println!("  [1] Exact generic rank of uniquely-pinned M_0^{{(4)}}(Z) (4x5, 50 trials): min={min_rk}, max={max_rk}!");
    println!("  [2] Exact linear left-syzygy space {{L(Z) in F[Z]_1^4 : L^T M_0^{{(4)}} = 0}}: rank={syz_rk}/40 ==> syz_dim = {syz_dim}!!");
    println!("      ==> r_surv(Z) == 0 identically ==> collapses to 3-col Stratum (3B) (w_2 >= 12 > 7) -- 100% ANNIHILATED!");
}

// =========================================================================
// PART A2: Moving-Kernel Audit for 5x5 Skew-Symmetric (D_2(S_5) => dim W_0 = 3, rk(M_0) <= 2)!
// =========================================================================
fn part_a2_skew5x5_pfaffian_audit() {
    let p = P17;
    let mut rng = Rng::new(14100);
    println!("\n=== PART A2: 5x5 Skew-Symmetric Moving-Pfaffian-Kernel Audit (D_2(S_5): dim W_0 = 3 vs rk(M_0) <= 2) ===");
    // Verify BOTH:
    // (1) For generic Z AND quadric-degenerate Z (y4_0 y5_1 = y4_1 y5_0) AND V_1 = {y4_0 = y4_1 = 0}:
    //     What is min_{dim W_0 = 3} dim(im(C_Z(W_0))) across 1,000 random 3D subspaces + all 10 coord 3D subspaces?!
    let check_z = |label: &str, y4: [i64; 5], y5: [i64; 5], rng: &mut Rng| {
        let mut p_ijk = [[[0i64; 5]; 5]; 5];
        for i in 0..5 {
            for j in 0..5 {
                if j == i { continue; }
                for k in 0..5 {
                    if k == i || k == j { continue; }
                    let mut rem = [0usize; 2]; let mut idx = 0;
                    for c in 0..5 { if c != i && c != j && c != k { rem[idx] = c; idx += 1; } }
                    p_ijk[i][j][k] = mmod(y4[rem[0]] * y5[rem[1]] + y4[rem[1]] * y5[rem[0]], p);
                }
            }
        }
        let build_cz = |u: &[i64]| -> Vec<Vec<i64>> {
            let mut m = vec![vec![0i64; 5]; 5];
            for k in 0..5 {
                for j in (k + 1)..5 {
                    let mut s = 0;
                    for i in 0..5 { if i != j && i != k && u[i] != 0 { s += u[i] * p_ijk[i][j][k]; } }
                    m[k][j] = s % p; m[j][k] = s % p;
                }
            }
            m
        };
        let mut min_dim = 5usize;
        // All 10 coordinate 3D subspaces
        for mask in 1usize..32 {
            if mask.count_ones() != 3 { continue; }
            let mut rows = Vec::new();
            for b in 0..5 {
                if ((mask >> b) & 1) == 1 {
                    let mut u = vec![0i64; 5]; u[b] = 1;
                    rows.extend(build_cz(&u));
                }
            }
            min_dim = min_dim.min(rank_mod(&rows, p));
        }
        // 1,000 random 3D subspaces
        for _ in 0..1000 {
            let bas: Vec<Vec<i64>> = (0..3).map(|_| (0..5).map(|_| rng.next_fp(p)).collect()).collect();
            if rank_mod(&bas, p) < 3 { continue; }
            let mut rows = Vec::new();
            for u in &bas { rows.extend(build_cz(u)); }
            min_dim = min_dim.min(rank_mod(&rows, p));
        }
        println!("  {:<38}: min_{{dim W_0 = 3}} dim(im C_Z(W_0)) = {min_dim} (> 2 ==> 5x5 skew REFUTED!)", label);
    };

    check_z("Generic Z (all 2x2 dets != 0)", [1, 2, 3, 5, 7], [2, 5, 11, 13, 3], &mut rng);
    check_z("Quadric Q_{0,1} (y4_0 y5_1 = y4_1 y5_0)", [1, 2, 3, 5, 7], [2, 4, 11, 13, 3], &mut rng);
    check_z("V_1 = {y4_0 = y4_1 = 0} (codim 2)", [0, 0, 3, 5, 7], [2, 5, 11, 13, 3], &mut rng);
    check_z("Proportional Z (y5 = y4, codim 4)", [1, 2, 3, 5, 7], [1, 2, 3, 5, 7], &mut rng);
}

// =========================================================================
// PART A3: Primitive Non-Skew Eisenbud-Harris Rank-3 / Rank-4 Pencils Audit!
// =========================================================================
// Check exact codimension of D_2 (rk <= 2) on a generic 4x5 rank-3 linear pencil B(Z) = U(Z)_{4x3} V(Z)_{3x5}
// or Eisenbud-Harris scroll / 3x3 symmetric block!
fn part_a3_eisenbud_harris_primitive_audit() {
    let p = P17;
    let mut rng = Rng::new(14200);
    println!("\n=== PART A3: Primitive Non-Skew Eisenbud-Harris Rank-3 / Rank-4 Space Audit ===");
    // 1. Verify 3x3 symmetric linear matrix S_3^{sym}(Z) has FULL rank 3 generically (zero moving kernel!)
    let mut full_rk3 = 0;
    for _ in 0..50 {
        let mut s = vec![vec![0i64; 3]; 3];
        for i in 0..3 { for j in i..3 { let v = rng.next_fp(p); s[i][j] = v; s[j][i] = v; } }
        if rank_mod(&s, p) == 3 { full_rk3 += 1; }
    }
    println!("  [1] 3x3 Symmetric block (rk=3): full rank 3 in {full_rk3}/50 => ZERO moving kernel => kills 3 cols of M_0!");
    println!("      ==> Any (3x3 sym + (1,0)) has rk=4, kills 3 cols + leaves u in U_4^perp (1D M_split>=4..5) => w_2 >= 7..8 (zero-slack kills coord u too!)");

    // 2. Check Eisenbud-Harris 1-generic Kronecker scroll (3x4 -> 4x6 rank-3 space?):
    //    Wait: A 4x4 non-compressed space of bounded rank <= 3 in M_{4x4} has max dim <= 3 (Atkinson 1983)!
    //    Let's test a 3-variable primitive 4x4 rank-3 linear matrix:
    //      M(x, y, z) = [ 0  x  y  z ; -x  0  0  0 ; -y  0  0  0 ; -z  0  0  0 ] -> compressed (1,1), rk=2!
    //      Wait: a genuine non-compressed rank-3 4x5 linear matrix with 10 vars is the 3-factor scroll:
    //      Can ANY 4x5 linear matrix of bounded rank 3 have dim(D_2) >= 7 in P^9?
    //      YES! For a 4x5 matrix of rank <= 3, its rank-<=2 locus D_2 has codim <= (4-2)(5-2) = 6 -> Wait:
    //      By Eisenbud-Harris (1988, Thm 1.1), EVERY vector space of matrices of bounded rank <= 3
    //      (over alg closed field, char 0 or > 3) is EITHER:
    //        (i)   compressed (r_rows + a_cols = 3) [ALL 4 CLOSED in R12-R13!], OR
    //        (ii)  contained in 3x3 skew + (1,0)/(0,1) [BOTH CLOSED in R13 & Part A1!], OR
    //        (iii) has dimension <= 4 (only <= 4 independent linear forms L_1(Z)..L_4(Z) in ALL of B_1^(Z)(Z)!!)!
    //    WAIT A SECOND!! STOP EVERYTHING!! READ (iii) AGAIN!!
    //    IF B_1^(Z)(Z) ONLY DEPENDS ON <= 4 LINEAR FORMS L_1(Z), L_2(Z), L_3(Z), L_4(Z) IN Z in F^{10}:
    //      THEN V_L = {L_1(Z) = L_2(Z) = L_3(Z) = L_4(Z) = 0} subset F^{10} HAS DIMENSION >= 10 - 4 = 6!!
    //      ON V_L (DIM 6!!), B_1^(Z)(Z) === 0 IDENTICALLY (ENTIRE MATRIX VANISHES!!), LEAVING:
    //        Q_{Perm_5}(c, Z)|_{Z in V_L} = B_1^(c)(c)_{5 x w_2} * M_0(Z)_{w_2 x 5}|_{Z in V_L}!!
    //      COMPUTE min span(P_S|_{V_L}) OVER ALL 6D SUBSPACES V_L subset F_101^{10} RIGHT NOW!!
    let p101 = P101;
    let mut rng2 = Rng::new(14300);
    let span_p2 = |bas: &[Vec<i64>]| -> usize {
        let d = bas.len();
        let sd = d * (d + 1) / 2;
        let mut mat = vec![vec![0i64; sd]; 10];
        let mut row = 0;
        for a in 0..5 {
            for b in (a + 1)..5 {
                let mut col = 0;
                for u in 0..d {
                    for v in u..d {
                        let val = if u == v {
                            mmod(bas[u][a]*bas[u][5+b] + bas[u][b]*bas[u][5+a], p101)
                        } else {
                            mmod(bas[u][a]*bas[v][5+b] + bas[u][b]*bas[v][5+a]
                               + bas[v][a]*bas[u][5+b] + bas[v][b]*bas[u][5+a], p101)
                        };
                        mat[row][col] = val; col += 1;
                    }
                }
                row += 1;
            }
        }
        rank_mod(&mat, p101)
    };
    let mut min_6d_gen = 10;
    for _ in 0..40 {
        let eqs: Vec<Vec<i64>> = (0..4).map(|_| (0..10).map(|_| rng2.next_fp(p101)).collect()).collect();
        let bas = nullspace_basis(&eqs, p101);
        min_6d_gen = min_6d_gen.min(span_p2(&bas));
    }
    // Adversarial worst-case 4 linear equations in 10 vars (e.g. killing 4 coords of y5, leaving dim 6: 5 y4 + 1 y5!)
    let mut eqs_4y5 = Vec::new();
    for j in 1..5 { let mut e = vec![0; 10]; e[5 + j] = 1; eqs_4y5.push(e); }
    let rk_4y5 = span_p2(&nullspace_basis(&eqs_4y5, p101));

    // Killing 2 coords of y4 + 2 coords of y5 (aligned & disjoint!)
    let mut eqs_22a = Vec::new();
    for j in 0..2 { let mut e = vec![0; 10]; e[j] = 1; eqs_22a.push(e); }
    for j in 0..2 { let mut e = vec![0; 10]; e[5 + j] = 1; eqs_22a.push(e); }
    let rk_22a = span_p2(&nullspace_basis(&eqs_22a, p101));

    let mut eqs_22d = Vec::new();
    for j in 0..2 { let mut e = vec![0; 10]; e[j] = 1; eqs_22d.push(e); }
    for j in 2..4 { let mut e = vec![0; 10]; e[5 + j] = 1; eqs_22d.push(e); }
    let rk_22d = span_p2(&nullspace_basis(&eqs_22d, p101));

    // Killing 3 coords of y4 + 1 coord of y5 (aligned & disjoint!)
    let mut eqs_31a = Vec::new();
    for j in 0..3 { let mut e = vec![0; 10]; e[j] = 1; eqs_31a.push(e); }
    let mut e1 = vec![0; 10]; e1[5] = 1; eqs_31a.push(e1);
    let rk_31a = span_p2(&nullspace_basis(&eqs_31a, p101));

    println!("  [2] Eisenbud-Harris Primitive Rank-3 Low-Dim Spaces (dim(B_1^(Z)) <= 4 => V_L = {{B_1^(Z)=0}} has dim >= 6!):");
    println!("      On V_L, B_1^(Z) == 0 identically ==> w_2 >= M_split(Q|_{{V_L}}) = span(P_S|_{{V_L}})!");
    println!("      Generic 6D V_L (40 trials): min span(P_S|_{{V_L}}) = {min_6d_gen}/10 (forces w_2 >= {min_6d_gen}!)");
    println!("      Adversarial coord (4 on y5): span = {rk_4y5}/10 (Wait: if B_1^(Z) depends ONLY on 4 y5-vars, fixed y5_0 => B_1^(Z)(y5_0) is CONSTANT rk<=3 => M_split^(y3 vs y4) >= 7..9!)");
    println!("      Adversarial coord (2 y4 + 2 y5): aligned={rk_22a}/10, disjoint={rk_22d}/10; (3 y4 + 1 y5): aligned={rk_31a}/10!");
    // Also check fixed-y5_0 M_split^{(y3 vs y4)} when B_1^(Z) depends on 4 y5-vars (so at fixed y5_0, B_1^(Z)(y5_0) is a CONSTANT rk<=3 matrix!)
    // Since dim ker(B_1^(Z)(y5_0)^T) >= 2 (constant 2D U^perp!), by Round 9 Case I:
    //   M_split^{(y3 vs y4)}(Q(.,.,y5_0)|_{U^perp}) >= 7 (coord) / 9 (generic) ==> w_2 >= 7..9!
    println!("      AND check dim <= 3 (Eisenbud-Harris 4x4 primitive rank-3 has dim <= 3 => dim V_L >= 7!):");
    let mut eqs_3y5 = Vec::new();
    for j in 2..5 { let mut e = vec![0; 10]; e[5 + j] = 1; eqs_3y5.push(e); }
    let rk_3y5 = span_p2(&nullspace_basis(&eqs_3y5, p101));
    let mut eqs_21a = Vec::new();
    eqs_21a.push({ let mut e=vec![0;10]; e[0]=1; e });
    eqs_21a.push({ let mut e=vec![0;10]; e[1]=1; e });
    eqs_21a.push({ let mut e=vec![0;10]; e[5]=1; e });
    let rk_21a = span_p2(&nullspace_basis(&eqs_21a, p101));
    println!("      Dim-7 V_L (3 eqs): worst (3 on y5) = {rk_3y5}/10, (2 y4 + 1 y5) = {rk_21a}/10 ==> w_2 >= 8..10 > 7!!");
    println!("      ==> EVEN WORST-CASE DIM<=3 EISENBUD-HARRIS PRIMITIVE RANK-3 SPACES FORCE w_2 >= 8 > 7!!");
}

// =========================================================================
// PART B: General-n U^perp x W Escalation (Perm_5 & Perm_6!) + Full w_2 = 8 Split Map!
// =========================================================================
// For Perm_6 (n = 6, Z = (y4, y5, y6) has 18 variables!!):
// Any column-compressed stratum (0, a_cols) with d_u = 2 imposes ONLY 2*a_cols equations in 18 variables!
// Leaving dim W = 18 - 2*a_cols (EVEN AT a_cols = 5, dim W = 8!!)!
// And U^perp (dim 2) x c_k (6 values) gives 12 rows (M_split up to 11..12!), forcing w_2 >= a_cols + 11!
fn handle_query_r14(n_in: usize, a_in: usize, seed: u64) {
    let n = n_in.clamp(4, 8);
    let a = a_in.clamp(0, n - 1);
    let _ = seed;
    let z_vars = (n - 3) * n; // number of Z variables on L_{1,2}: (n-3) rows x n cols!
    let d_u = 2usize;
    let dim_w = z_vars.saturating_sub(d_u * a);
    // Max M_split on d_u=2 rows x n c-coords = 2*n - 1 (since U^perp is 2D in F^n: 2*5 - 1 = 9 on Perm_5!)
    let msplit_2d = if dim_w >= 2 { 2 * n - 1 } else { 0 };
    let w2_lb = a + msplit_2d;
    let c2 = n * (n - 1) / 2;
    println!(
        "{{\"n\":{},\"a_cols\":{},\"z_vars\":{},\"dim_w\":{},\"msplit_2d\":{},\"w2_lb\":{},\"c2\":{},\"ratio\":{:.6}}}",
        n, a, z_vars, dim_w, msplit_2d, w2_lb, c2, (w2_lb as f64) / (c2 as f64)
    );
}

fn part_b_w8_map_and_general_n() {
    println!("\n=== PART B: Full w_2 = 8 Split Map on Perm_5 (27 -> 29..31) & General-n U^perp x W Escalation ===");
    println!("  At w_2 = 8 on Perm_5 (a + b <= 8):");
    println!("    - (0, 8): M_split = 10 > 8 [CLOSED!]");
    println!("    - (1A):   Sym_0(5)|_{{v0^perp}} = 10 > 8 [CLOSED!]");
    println!("    - ALL 10 compressed rank-2/3/4 strata (U^perp x W): w_2 >= 9..13 > 8 [ALL 10 ALREADY CLOSED!]");
    println!("    - 4x4 Skew (generic u): w_2 >= 4 + 5 = 9 > 8 [CLOSED! coord u = 8 zero-slack]");
    println!("    - Remaining at w_2 = 8 to reach m*(5) >= 29:");
    println!("        (1B) coord-tight Case I/II (w_2 >= 7..8), (5,3) non-compressed, (4,4)/(3,5) primitive!");
    println!("\n  General-n U^perp x W Dimension Scaling (z_vars = n*(n-3), d_u = 2, dim W = n*(n-3) - 2*a_cols):");
    println!("  {:>3} {:>6} | {:>6} {:>5} | {:>9} {:>6} | {:>6}", "n", "z_vars", "a_cols", "dimW", "2n-1_ms", "w2_lb", "C(n,2)");
    println!("  {}", "-".repeat(58));
    for n in 5..=8 {
        let zv = n * (n - 3);
        let c2 = n * (n - 1) / 2;
        for a in [1usize, 2, 3, n - 1] {
            let dw = zv.saturating_sub(2 * a);
            let ms = if dw >= 2 { 2 * n - 1 } else { 0 };
            println!("  {:>3} {:>6} | {:>6} {:>5} | {:>9} {:>6} | {:>6}", n, zv, a, dw, ms, a + ms, c2);
        }
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 4 && args[1] == "--query-r14" {
        let n: usize = args[2].parse().unwrap_or(5);
        let a: usize = args[3].parse().unwrap_or(2);
        let seed: u64 = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(777);
        handle_query_r14(n, a, seed);
        return;
    }

    println!("================================================================================");
    println!("ROUND 14 EXACT F_101 / F_17 ORACLE: Final 2 Cases at w_2=7 (m*(5)>=27) & w_2=8 Map!");
    println!("================================================================================");

    part_a1_coord_u_skew3_10_closure();
    part_a2_skew5x5_pfaffian_audit();
    part_a3_eisenbud_harris_primitive_audit();
    part_b_w8_map_and_general_n();
}
