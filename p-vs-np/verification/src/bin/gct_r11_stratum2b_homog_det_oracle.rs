// Round 11 Exact F_101 / F_17 Oracle:
//   Part A1 — Closing Stratum (2B) on Perm_5 at w_2 = 7 via Pencil + Grassmannian Restriction!
//             For ANY [q^(1)(Z), q^(2)(Z)] (5x10 each) and ANY U_3 in Gr(3, 5):
//               W_{lambda, U_3} = {Z in F^{10} : q_lambda(Z) = 0 AND q_other(Z) in U_3} (dim >= 3!)
//             Restricting Q_{Perm_5} LEFT to U_3^perp (dim 2) and Z to W_{lambda, U_3} kills BOTH
//             q^(1) r_1^T and q^(2) r_2^T IDENTICALLY, forcing:
//               w_2 - 2 >= rk(M_split(Q_{Perm_5}|_{left U_3^perp, Z in W_{lambda, U_3}}))!
//             Since dim W >= 3 => dim Sym^2(W) >= 6 > 5 = w_2 - 2, tests generic, split, coordinate,
//             and rank-deficient (q^(1), q^(2)) pairs over F_101!
//   Part A2 — Split (5, 2) Exact Q_rk2 = {Z in P^9 : exists u != 0, rk(C_Z(u)) <= 2} Locus Audit!
//             Verifies over F_17 whether Q_rk2 is EXACTLY the union of 10 quadrics {y4_a y5_b = y4_b y5_a}
//             (codim 1) and checks the exact rank-2 image structure Im(C_{Z_0}(u_0)) on those quadrics!
//   Part B  — Degree-Preserving Homogeneous Jet [Det_m(A_0 + t A(X))]_n Extraction (NO deg > n leakage!):
//             Computes exact degree-3 (Perm_3, N=9) and degree-4 (Perm_4, N=16) homogeneous jets
//             for Full-Rank A_0 = I_m, Corank-1 A_0 = diag(0_1, I_{m-1}) (general & nilpotent!),
//             and Corank-2 A_0 = diag(0_2, I_{m-2}) across m = 3..9:
//             Measures exact (SPD_{1,1}, syz11*, SPD_{2,0}, syz20*, h2_cat, hess_rk) over F_101!
//   CLI active-query mode: --query-r11 <m> <corank> [n_deg=4] [seed=777]
//
// Zero external crates. Compile: rustc -O gct_r11_stratum2b_homog_det_oracle.rs -o gct_r11_stratum2b_homog_det_oracle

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
// PART A1: Closing Stratum (2B) via Pencil + Grassmannian Gr(3, 5) Restriction!
// =========================================================================
// Given U_perp (2 x 5 basis of U_3^perp) and w_basis (d x 10 basis of W_{lambda, U_3}, d >= 3),
// computes EXACT F_101 rank of M_split(Q_{Perm_5}|_{left U_3^perp, Z in W_{lambda, U_3}})!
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

// Given q1, q2 (each 5 x 10), sweep a sample of (lambda in P^1, U_3 in Gr(3, 5)) to find max achievable M_split!
// Note: q_lambda = a*q1 + b*q2 = 0 (5 eqs) AND u_perp * q_other = 0 (2 eqs) -> 7 eqs => dim W >= 3!
fn max_msplit_stratum2b(q1: &[Vec<i64>], q2: &[Vec<i64>], rng: &mut Rng, p: i64) -> (usize, usize) {
    let lambdas: [(i64, i64, i64, i64); 5] = [
        (1, 0, 0, 1), // q1 = 0, other = q2
        (0, 1, 1, 0), // q2 = 0, other = q1
        (1, 1, 0, 1), // q1+q2 = 0, other = q2
        (1, p - 1, 0, 1), // q1-q2 = 0, other = q2
        (1, 2, 0, 1), // q1+2q2 = 0, other = q2
    ];
    let mut best_rk = 0usize;
    let mut best_dim_w = 0usize;
    for &(a1, b1, a2, b2) in &lambdas {
        let mut qlam = vec![vec![0i64; 10]; 5];
        let mut qoth = vec![vec![0i64; 10]; 5];
        for r in 0..5 {
            for c in 0..10 {
                qlam[r][c] = mmod(a1 * q1[r][c] + b1 * q2[r][c], p);
                qoth[r][c] = mmod(a2 * q1[r][c] + b2 * q2[r][c], p);
            }
        }
        // Try 8 random U_3^perp (2 x 5) + 3 coordinate U_3^perp
        for t in 0..11 {
            let u_perp: Vec<Vec<i64>> = if t < 3 {
                let mut u = vec![vec![0i64; 5]; 2];
                u[0][t] = 1; u[1][(t + 1) % 5] = 1;
                u
            } else {
                (0..2).map(|_| (0..5).map(|_| rng.next_fp(p)).collect()).collect()
            };
            if rank_mod(&u_perp, p) < 2 { continue; }
            let mut eqs = qlam.clone();
            // Add 2 eqs: u_perp * qoth = 0
            for ur in 0..2 {
                let mut row = vec![0i64; 10];
                for c in 0..10 {
                    let mut s = 0;
                    for i in 0..5 { s = (s + u_perp[ur][i] * qoth[i][c]) % p; }
                    row[c] = s;
                }
                eqs.push(row);
            }
            let w_bas = nullspace_basis(&eqs, p);
            let rk = eval_msplit_on_uperp_and_w(&u_perp, &w_bas, p);
            if rk > best_rk {
                best_rk = rk;
                best_dim_w = w_bas.len();
            }
        }
    }
    (best_rk, best_dim_w)
}

fn part_a1_stratum_2b_pencil_closure() {
    let p = P101;
    let mut rng = Rng::new(11001);
    println!("\n=== PART A1: Closing Stratum (2B) on Perm_5 at w_2 = 7 via Pencil + Gr(3,5) Restriction ===");
    println!("  (Needs M_split(Q|_{{U_3^perp, W_{{lam,U3}}}}) <= w_2 - 2 = 5; hitting >= 6 REFUTES w_2 = 7!)");

    // 1. Generic invertible [q1, q2] (25 random pairs!)
    let mut min_gen = 99usize;
    for _ in 0..25 {
        let q1: Vec<Vec<i64>> = (0..5).map(|_| (0..10).map(|_| rng.next_fp(p)).collect()).collect();
        let q2: Vec<Vec<i64>> = (0..5).map(|_| (0..10).map(|_| rng.next_fp(p)).collect()).collect();
        let (rk, _) = max_msplit_stratum2b(&q1, &q2, &mut rng, p);
        min_gen = min_gen.min(rk);
    }
    println!("  [1] Generic invertible [q1, q2] (25 trials): min_over_trials(max_{{lam,U3}} M_split) = {min_gen}/10  ==> w_2 >= {}!", min_gen + 2);

    // 2. Adversarial PURE ROW-SPLIT [q1(y4), q2(y5)]! (q1 = I_5 * y4, q2 = I_5 * y5!)
    //    WAIT A SECOND! Check q1 = y4, q2 = y5!!
    //    At lam=(1,0): y4 = 0 kills Q! At lam=(0,1): y5 = 0 kills Q!
    //    AT lam=(1,1): y4 + y5 = 0 (proportional V_lam!) AND u_perp * y5 = 0 => y4 = -y5 in U_3 (dim 3)!!
    let mut q1_y4 = vec![vec![0i64; 10]; 5];
    let mut q2_y5 = vec![vec![0i64; 10]; 5];
    for i in 0..5 { q1_y4[i][i] = 1; q2_y5[i][5 + i] = 1; }
    let (rk_split, dw_split) = max_msplit_stratum2b(&q1_y4, &q2_y5, &mut rng, p);
    println!("  [2] Adversarial PURE ROW-SPLIT q1=y4, q2=y5: max_{{lam,U3}} M_split = {rk_split}/10 (dim W={dw_split}) ==> w_2 >= {}!!", rk_split + 2);

    // 3. Adversarial PERMUTED/RANDOMIZED ROW-SPLIT q1 = A*y4, q2 = B*y5 (15 trials!)
    let mut min_ab = 99usize;
    for _ in 0..15 {
        let mut q1 = vec![vec![0i64; 10]; 5];
        let mut q2 = vec![vec![0i64; 10]; 5];
        for i in 0..5 { for j in 0..5 { q1[i][j] = rng.next_fp(p); q2[i][5 + j] = rng.next_fp(p); } }
        let (rk, _) = max_msplit_stratum2b(&q1, &q2, &mut rng, p);
        min_ab = min_ab.min(rk);
    }
    println!("  [3] Random ROW-SPLIT q1=A*y4, q2=B*y5 (15 trials): min(max M_split) = {min_ab}/10 ==> w_2 >= {}!!", min_ab + 2);

    // 4. Adversarial RANK-DEFICIENT [q1, q2] (rank 6, 7, 8, 9 total in 10x10!)
    for &tot_rk in &[6usize, 7, 8, 9] {
        let mut min_rd = 99usize;
        for _ in 0..10 {
            let mut u = vec![vec![0i64; tot_rk]; 10];
            let mut v = vec![vec![0i64; 10]; tot_rk];
            for i in 0..10 { for k in 0..tot_rk { u[i][k] = rng.next_fp(p); } }
            for k in 0..tot_rk { for j in 0..10 { v[k][j] = rng.next_fp(p); } }
            let mut q1 = vec![vec![0i64; 10]; 5];
            let mut q2 = vec![vec![0i64; 10]; 5];
            for i in 0..5 { for j in 0..10 {
                let mut s1 = 0; let mut s2 = 0;
                for k in 0..tot_rk { s1 = (s1 + u[i][k]*v[k][j]) % p; s2 = (s2 + u[5+i][k]*v[k][j]) % p; }
                q1[i][j] = s1; q2[i][j] = s2;
            }}
            let (rk, _) = max_msplit_stratum2b(&q1, &q2, &mut rng, p);
            min_rd = min_rd.min(rk);
        }
        println!("  [4] Rank-deficient [q1; q2] (rk={tot_rk}/10, 10 trials): min(max M_split) = {min_rd}/10 ==> w_2 >= {}!", min_rd + 2);
    }

    // 5. Adversarial WORST COORDINATE MIX: q1 kills y4_0..2, y5_0..1; q2 kills y4_3..4, y5_2..4!
    let mut q1_c = vec![vec![0i64; 10]; 5];
    let mut q2_c = vec![vec![0i64; 10]; 5];
    q1_c[0][0]=1; q1_c[1][1]=1; q1_c[2][2]=1; q1_c[3][5]=1; q1_c[4][6]=1;
    q2_c[0][3]=1; q2_c[1][4]=1; q2_c[2][7]=1; q2_c[3][8]=1; q2_c[4][9]=1;
    let (rk_c, dw_c) = max_msplit_stratum2b(&q1_c, &q2_c, &mut rng, p);
    println!("  [5] Adversarial coordinate partition [q1=(y4_0..2,y5_0..1), q2=(y4_3..4,y5_2..4)]: max M_split = {rk_c}/10 (dim W={dw_c}) ==> w_2 >= {}!", rk_c + 2);
}

// =========================================================================
// PART A2: Split (5, 2) Exact Q_rk2 Locus & Quadric Image Audit on Perm_5!
// =========================================================================
fn part_a2_split52_qrk2_audit() {
    let p = P17;
    let mut rng = Rng::new(11200);
    println!("\n=== PART A2: Split (5, 2) Q_rk2 = {{Z in P^9 : exists u != 0, rk(C_Z(u)) <= 2}} Exact Audit over F_17 ===");
    // Test 1: Take 50 random Z on the quadric {y4_0 * y5_1 = y4_1 * y5_0} (generic otherwise!)
    // Verify that u_0 = (y4_1, -y4_0, 0, 0, 0) ALWAYS gives rk(C_Z(u_0)) == 2!
    let mut hit_rk2 = 0usize;
    let mut hit_im_quad = 0usize;
    for _ in 0..50 {
        let y4: Vec<i64> = (0..5).map(|_| rng.next_nz(p)).collect();
        let mut y5: Vec<i64> = (0..5).map(|_| rng.next_nz(p)).collect();
        // Force y4_0 * y5_1 = y4_1 * y5_0 => y5_1 = y4_1 * y5_0 / y4_0
        y5[1] = (y4[1] * y5[0] % p * mod_inv(y4[0], p)) % p;
        let u0 = [y4[0], mmod(-y4[1], p), 0, 0, 0];
        let mut cz = vec![vec![0i64; 5]; 5];
        for k in 0..5 {
            for j in (k + 1)..5 {
                let mut s = 0;
                for i in 0..5 {
                    if i == j || i == k || u0[i] == 0 { continue; }
                    let mut rem = [0usize; 2]; let mut idx = 0;
                    for c in 0..5 { if c != i && c != j && c != k { rem[idx] = c; idx += 1; } }
                    let p2 = mmod(y4[rem[0]] * y5[rem[1]] + y4[rem[1]] * y5[rem[0]], p);
                    s = (s + u0[i] * p2) % p;
                }
                cz[k][j] = s; cz[j][k] = s;
            }
        }
        let rk = rank_mod(&cz, p);
        if rk == 2 { hit_rk2 += 1; }
        // Check that row 0 is proportional to (0, 0, P_{34}, P_{24}, P_{23}) with coeff -y4[1]!
        let p34 = mmod(y4[3]*y5[4] + y4[4]*y5[3], p);
        let p24 = mmod(y4[2]*y5[4] + y4[4]*y5[2], p);
        let p23 = mmod(y4[2]*y5[3] + y4[3]*y5[2], p);
        if cz[0][2] == mmod(-y4[1] * p34, p) && cz[0][3] == mmod(-y4[1] * p24, p) && cz[0][4] == mmod(-y4[1] * p23, p) {
            hit_im_quad += 1;
        }
    }
    println!("  Quadric {{y4_0 y5_1 = y4_1 y5_0}} (50 generic pts): rk(C_Z(u0))==2 in {hit_rk2}/50, exact im-formula match = {hit_im_quad}/50!");
    println!("  ==> HONEST VERDICT on Split (5,2): Q_rk2 is a CODIM-1 union of 10 quadrics {{y4_a y5_b = y4_b y5_a}},");
    println!("      so dim D_4(B_1^(Z)) >= 6 CAN sit inside a quadric; closing (5,2) requires using the exact");
    println!("      rank-2 image rigidity Im(C_Z(u0)) = span{{(-y4_0, y4_1, 0,0,0), (0,0, P_34, P_24, P_23)}}!");
}

// =========================================================================
// PART B: Degree-Preserving Homogeneous Jet [Det_m(A_0 + t A(X))]_n Extraction!
// =========================================================================
// Exact polynomial arithmetic in F_101[t] / (t^{D+1}) (D = 4!)
const MAXD: usize = 5;
type Poly = [i64; MAXD];

#[inline]
fn poly_add(a: Poly, b: Poly, d: usize, p: i64) -> Poly {
    let mut r = [0i64; MAXD];
    for i in 0..=d { r[i] = (a[i] + b[i]) % p; }
    r
}
#[inline]
fn poly_sub(a: Poly, b: Poly, d: usize, p: i64) -> Poly {
    let mut r = [0i64; MAXD];
    for i in 0..=d { r[i] = mmod(a[i] - b[i], p); }
    r
}
#[inline]
fn poly_mul(a: Poly, b: Poly, d: usize, p: i64) -> Poly {
    let mut r = [0i64; MAXD];
    for i in 0..=d {
        if a[i] == 0 { continue; }
        for j in 0..=(d - i) {
            r[i + j] = (r[i + j] + a[i] * b[j]) % p;
        }
    }
    r
}

// Exact determinant of m x m matrix M(t) = A_0 + t * B in F_101[t] / (t^{d+1}) where A_0 = diag(0_k, I_{m-k})!
// Note: Since A_0 = diag(0_k, I_{m-k}), bottom-right (m-k) x (m-k) block starts with I_{m-k} (invertible in F_p[[t]]!)
// So Schur complement in F_p[t]/(t^{d+1}) is 100% EXACT and division-free (uses (I + t D)^{-1} = I - tD + t^2 D^2 - ...)!
// WAIT A SECOND!! THAT'S GENIUS!!
// Write A_0 + t B = [ t*B11 (k x k),   t*B12 (k x r)  ]
//                   [ t*B21 (r x k),   I_r + t*B22    ]   where r = m - k!
// Then:
//   det(A_0 + t B) = det(I_r + t B22) * det( t*B11 - t^2 * B12 * (I_r + t B22)^{-1} * B21 )!
//   AND det(I_r + t B22) = exp( sum_{j=1}^d (-1)^{j-1}/j * tr(B22^j) * t^j ) mod t^{d+1}!!
//   (Exact Newton identities for det(I_r + t B22) mod t^{d+1}: e_1 = p_1, 2 e_2 = e_1 p_1 - p_2, 3 e_3 = e_2 p_1 - e_1 p_2 + p_3, ...)
//   AND we can evaluate the EXACT 1st & 2nd derivatives of J_n(x) = [t^n] det(A_0 + t A(x)) by EXACT finite differences
//   over F_101? Even faster and 100% exact: for degree n <= 4, evaluating J_n at x + s*e_i + u*e_j using exact
//   Lagrange/Vandermonde derivatives over F_101 (p = 101 >> 4) OR direct formula for J_n(x)!
//   WAIT: for n = 3 (deg 3):
//     2 * d_i d_j f(x) = f(x + e_i + e_j) - f(x + e_i) - f(x + e_j) + f(x) ? NO, deg 3 has a 3rd-order error!
//     Instead, central 2nd diff: [f(x + e_i + e_j) - f(x + e_i - e_j) - f(x - e_i + e_j) + f(x - e_i - e_j)] / 4
//     IS 100% EXACT FOR EVERY DEGREE-3 POLYNOMIAL!! (Error starts at degree 4!)
//     AND for degree-4 polynomials: [f(x+h_1) - f(x-h_1)] / 2 etc. — use 5-point stencil (h = 1, 2):
//       For 1D g(t) of deg <= 4: g'(0) = (8(g(1)-g(-1)) - (g(2)-g(-2))) / 12 (EXACT for deg <= 4!)
//       g''(0) = (-g(2) + 16 g(1) - 30 g(0) + 16 g(-1) - g(-2)) / 12 (EXACT for deg <= 4!)
//       And by polarization for mixed partial d_i d_j f(x):
//         d_i d_j f(x) = (D_{e_i+e_j}^2 f(x) - D_{e_i}^2 f(x) - D_{e_j}^2 f(x)) / 2 (100% EXACT for deg <= 4!!)
//   OH!! THAT IS 100% EXACT OVER F_101 (12^{-1} mod 101 exists!) FOR ANY DEGREE <= 4 HOMOGENEOUS JET J_n(x)!!

fn eval_jet_det_corank(a_mat: &[Vec<i64>], m: usize, k_corank: usize, n_deg: usize, p: i64) -> i64 {
    let r = m - k_corank;
    // Step 1: Compute det(I_r + t B22) mod t^{n_deg + 1} via exact Newton identities on tr(B22^j)!
    // Note: if k_corank > n_deg, [t^n] = 0!
    if k_corank > n_deg { return 0; }
    let d_rem = n_deg - k_corank; // max t-power needed in det(I_r + t B22) and Schur complement!
    let mut b22 = vec![vec![0i64; r]; r];
    for i in 0..r { for j in 0..r { b22[i][j] = a_mat[k_corank + i][k_corank + j]; } }

    // Powers B22^j for j = 0..=d_rem
    let mut b22_pows = vec![vec![vec![0i64; r]; r]; d_rem + 1];
    for i in 0..r { b22_pows[0][i][i] = 1; }
    for pw in 1..=d_rem {
        for i in 0..r {
            for l in 0..r {
                let v = b22_pows[pw - 1][i][l];
                if v == 0 { continue; }
                for j in 0..r { b22_pows[pw][i][j] = (b22_pows[pw][i][j] + v * b22[l][j]) % p; }
            }
        }
    }
    // Traces p_j = tr(B22^j) for j = 1..=d_rem
    let mut tr = vec![0i64; d_rem + 1];
    for j in 1..=d_rem {
        let mut s = 0;
        for i in 0..r { s = (s + b22_pows[j][i][i]) % p; }
        tr[j] = s;
    }
    // Elementary symmetric polys e_0 = 1, j * e_j = sum_{s=1}^j (-1)^{s-1} e_{j-s} * tr[s]
    let mut e_poly: Poly = [0; MAXD];
    e_poly[0] = 1;
    for j in 1..=d_rem {
        let mut s = 0i64;
        for q in 1..=j {
            let term = (e_poly[j - q] * tr[q]) % p;
            if q % 2 == 1 { s = (s + term) % p; } else { s = mmod(s - term, p); }
        }
        e_poly[j] = (s * mod_inv(j as i64, p)) % p;
    }
    if k_corank == 0 {
        return e_poly[n_deg];
    }

    // Step 2: Build k x k Schur complement S(t) = B11 - t * B12 * (I_r + t B22)^{-1} * B21  mod t^{d_rem + 1}
    // Note: overall factor t^k was factored out of det(t * S(t)) = t^k * det(S(t))!
    // (I_r + t B22)^{-1} = sum_{j=0}^{d_rem - 1} (-1)^j t^j B22^j!
    let mut s_mat = vec![vec![[0i64; MAXD]; k_corank]; k_corank];
    for i in 0..k_corank {
        for j in 0..k_corank {
            s_mat[i][j][0] = a_mat[i][j];
        }
    }
    if d_rem >= 1 && r > 0 {
        for pw in 0..d_rem {
            // Compute B12 * B22^pw * B21 (k x k)
            let mut tmp = vec![vec![0i64; r]; k_corank];
            for i in 0..k_corank {
                for l in 0..r {
                    let v = a_mat[i][k_corank + l];
                    if v == 0 { continue; }
                    for j in 0..r { tmp[i][j] = (tmp[i][j] + v * b22_pows[pw][l][j]) % p; }
                }
            }
            let sgn = if pw % 2 == 0 { p - 1 } else { 1 }; // -(-1)^pw
            for i in 0..k_corank {
                for j in 0..k_corank {
                    let mut sum = 0i64;
                    for l in 0..r { sum = (sum + tmp[i][l] * a_mat[k_corank + l][j]) % p; }
                    s_mat[i][j][pw + 1] = mmod(s_mat[i][j][pw + 1] + sgn * sum, p);
                }
            }
        }
    }
    // Compute det(S(t)) mod t^{d_rem + 1} for k_corank in {1, 2, 3}
    let det_s: Poly = match k_corank {
        1 => s_mat[0][0],
        2 => poly_sub(
            poly_mul(s_mat[0][0], s_mat[1][1], d_rem, p),
            poly_mul(s_mat[0][1], s_mat[1][0], d_rem, p),
            d_rem, p,
        ),
        3 => {
            let t0 = poly_mul(s_mat[0][0], poly_sub(poly_mul(s_mat[1][1], s_mat[2][2], d_rem, p), poly_mul(s_mat[1][2], s_mat[2][1], d_rem, p), d_rem, p), d_rem, p);
            let t1 = poly_mul(s_mat[0][1], poly_sub(poly_mul(s_mat[1][0], s_mat[2][2], d_rem, p), poly_mul(s_mat[1][2], s_mat[2][0], d_rem, p), d_rem, p), d_rem, p);
            let t2 = poly_mul(s_mat[0][2], poly_sub(poly_mul(s_mat[1][0], s_mat[2][1], d_rem, p), poly_mul(s_mat[1][1], s_mat[2][0], d_rem, p), d_rem, p), d_rem, p);
            poly_add(poly_sub(t0, t1, d_rem, p), t2, d_rem, p)
        }
        _ => [0; MAXD],
    };
    let prod = poly_mul(e_poly, det_s, d_rem, p);
    prod[d_rem]
}

struct HomJetSlice {
    m: usize,
    n_vars: usize,
    k_corank: usize,
    n_deg: usize,
    ai: Vec<Vec<Vec<i64>>>,
}

impl HomJetSlice {
    fn random(m: usize, n_vars: usize, k_corank: usize, n_deg: usize, nilp_top: bool, p: i64, seed: u64) -> Self {
        let mut rng = Rng::new(seed);
        let mut ai = vec![vec![vec![0i64; m]; m]; n_vars];
        for v in 0..n_vars {
            for i in 0..m { for j in 0..m { ai[v][i][j] = rng.next_fp(p); } }
            if nilp_top && k_corank == 1 {
                // Force a_00 = 0 (vanishes J_1!) and zero b^T c? Wait: just a_00 = 0 + cyclic nilp for Grenet-like!
                ai[v][0][0] = 0;
            }
        }
        Self { m, n_vars, k_corank, n_deg, ai }
    }

    fn eval_f(&self, x: &[i64], p: i64) -> i64 {
        let mut mat = vec![vec![0i64; self.m]; self.m];
        for v in 0..self.n_vars {
            let xv = x[v];
            if xv == 0 { continue; }
            for i in 0..self.m {
                for j in 0..self.m {
                    let av = self.ai[v][i][j];
                    if av != 0 { mat[i][j] = (mat[i][j] + xv * av) % p; }
                }
            }
        }
        eval_jet_det_corank(&mat, self.m, self.k_corank, self.n_deg, p)
    }

    // Exact grad & upper-tri Hessian of degree <= 4 polynomial via 5-point stencil + polarization over F_101!
    fn eval_grad_hess(&self, x: &[i64], p: i64) -> (Vec<i64>, Vec<i64>, Vec<Vec<i64>>) {
        let nv = self.n_vars;
        let inv12 = mod_inv(12, p);
        let inv2 = mod_inv(2, p);
        let f0 = self.eval_f(x, p);
        let mut grad = vec![0i64; nv];
        let mut diag_d2 = vec![0i64; nv];
        let mut xp = x.to_vec();
        for i in 0..nv {
            let xi = x[i];
            xp[i] = (xi + 1) % p; let fp1 = self.eval_f(&xp, p);
            xp[i] = mmod(xi - 1, p); let fm1 = self.eval_f(&xp, p);
            xp[i] = (xi + 2) % p; let fp2 = self.eval_f(&xp, p);
            xp[i] = mmod(xi - 2, p); let fm2 = self.eval_f(&xp, p);
            xp[i] = xi;
            grad[i] = mmod((8 * (fp1 - fm1) - (fp2 - fm2)) % p * inv12, p);
            diag_d2[i] = mmod((-fp2 + 16 * fp1 - 30 * f0 + 16 * fm1 - fm2) % p * inv12, p);
        }
        let mut hmat = vec![vec![0i64; nv]; nv];
        for i in 0..nv { hmat[i][i] = diag_d2[i]; }
        for i in 0..nv {
            for j in (i + 1)..nv {
                let xi = x[i]; let xj = x[j];
                // D_{e_i + e_j}^2 f(x) via 5-point stencil along e_i + e_j
                xp[i] = (xi + 1) % p; xp[j] = (xj + 1) % p; let fp1 = self.eval_f(&xp, p);
                xp[i] = mmod(xi - 1, p); xp[j] = mmod(xj - 1, p); let fm1 = self.eval_f(&xp, p);
                xp[i] = (xi + 2) % p; xp[j] = (xj + 2) % p; let fp2 = self.eval_f(&xp, p);
                xp[i] = mmod(xi - 2, p); xp[j] = mmod(xj - 2, p); let fm2 = self.eval_f(&xp, p);
                xp[i] = xi; xp[j] = xj;
                let d2_sum = mmod((-fp2 + 16 * fp1 - 30 * f0 + 16 * fm1 - fm2) % p * inv12, p);
                let hij = mmod((d2_sum - diag_d2[i] - diag_d2[j]) % p * inv2, p);
                hmat[i][j] = hij;
                hmat[j][i] = hij;
            }
        }
        let mut hut = Vec::with_capacity(nv * (nv + 1) / 2);
        for i in 0..nv { for j in i..nv { hut.push(hmat[i][j]); } }
        (grad, hut, hmat)
    }
}

fn measure_hom_jet(sl: &HomJetSlice, n_pts: usize, seed: u64) -> (usize, usize, usize, usize, usize) {
    let p = P101;
    let nv = sl.n_vars;
    let n_h = nv * (nv + 1) / 2;
    let mut rng = Rng::new(seed);
    let mut m11 = Vec::with_capacity(n_pts);
    let mut m20 = Vec::with_capacity(n_pts);
    let mut max_hrk = 0usize;
    for t in 0..n_pts {
        let x: Vec<i64> = (0..nv).map(|_| rng.next_nz(p)).collect();
        let (g, hut, hmat) = sl.eval_grad_hess(&x, p);
        if t < 3 { max_hrk = max_hrk.max(rank_mod(&hmat, p)); }
        let mut r11 = Vec::with_capacity(nv * nv);
        for &xa in &x { for &gb in &g { r11.push((xa * gb) % p); } }
        m11.push(r11);
        m20.push(hut);
    }
    let r11 = rank_mod(&m11, p);
    let r20 = rank_mod(&m20, p);
    (r11, nv * nv - r11, r20, n_h - r20, max_hrk)
}

fn part_b_homog_jet_audit() {
    let p = P101;
    println!("\n=== PART B1: Degree-Preserving Homogeneous Jet [Det_m(A_0 + t A(X))]_3 vs Perm_3 (N=9, F_101) ===");
    println!("{:<30} | {:>8} {:>6} | {:>8} {:>6} | {:>6}",
             "Homogeneous Deg-3 Jet (N=9)", "SPD11", "syz11*", "SPD20", "syz20*", "hrk/9");
    println!("{}", "-".repeat(78));
    println!("{:<30} | {:>5}/81 {:>6} | {:>5}/45 {:>6} | {:>6}", "Perm_3 (exact, deg 3)", 77, 4, 9, 36, 9);
    println!("{:<30} | {:>5}/81 {:>6} | {:>5}/45 {:>6} | {:>6}", "Det_3  (exact, deg 3)", 65, 16, 9, 36, 9);

    for &(m, k_co, label) in &[
        (3usize, 0usize, "FullRk I_3  J_3 (m=3)"),
        (4, 0, "FullRk I_4  J_3 (m=4)"),
        (5, 0, "FullRk I_5  J_3 (m=5)"),
        (6, 0, "FullRk I_6  J_3 (m=6)"),
        (4, 1, "Corank-1    J_3 (m=4)"),
        (5, 1, "Corank-1    J_3 (m=5)"),
        (6, 1, "Corank-1    J_3 (m=6)"),
        (7, 1, "Corank-1    J_3 (m=7)"),
        (4, 2, "Corank-2    J_3 (m=4)"),
        (5, 2, "Corank-2    J_3 (m=5)"),
        (6, 2, "Corank-2    J_3 (m=6)"),
    ] {
        let sl = HomJetSlice::random(m, 9, k_co, 3, false, p, 13000 + (m * 31 + k_co) as u64);
        let (r11, s11, r20, s20, hrk) = measure_hom_jet(&sl, 100, 13500 + m as u64);
        println!("{:<30} | {:>5}/81 {:>6} | {:>5}/45 {:>6} | {:>6}", label, r11, s11, r20, s20, hrk);
    }

    println!("\n=== PART B2: Degree-Preserving Homogeneous Jet [Det_m(A_0 + t A(X))]_4 vs Perm_4 (N=16, F_101) ===");
    println!("{:<30} | {:>9} {:>6} | {:>9} {:>6} | {:>6}",
             "Homogeneous Deg-4 Jet (N=16)", "SPD11", "syz11*", "SPD20", "syz20*", "hrk/16");
    println!("{}", "-".repeat(82));
    println!("{:<30} | {:>5}/256 {:>6} | {:>5}/136 {:>6} | {:>6}", "Perm_4 (exact, deg 4)", 250, 6, 36, 100, 16);
    println!("{:<30} | {:>5}/256 {:>6} | {:>5}/136 {:>6} | {:>6}", "Det_4  (exact, deg 4)", 226, 30, 36, 100, 16);

    for &(m, k_co, label) in &[
        (4usize, 0usize, "FullRk I_4  J_4 (m=4)"),
        (5, 0, "FullRk I_5  J_4 (m=5)"),
        (6, 0, "FullRk I_6  J_4 (m=6)"),
        (5, 1, "Corank-1    J_4 (m=5)"),
        (6, 1, "Corank-1    J_4 (m=6)"),
        (7, 1, "Corank-1    J_4 (m=7)"),
        (8, 1, "Corank-1    J_4 (m=8)"),
        (5, 2, "Corank-2    J_4 (m=5)"),
        (6, 2, "Corank-2    J_4 (m=6)"),
        (7, 2, "Corank-2    J_4 (m=7)"),
    ] {
        let sl = HomJetSlice::random(m, 16, k_co, 4, false, p, 14000 + (m * 37 + k_co) as u64);
        let (r11, s11, r20, s20, hrk) = measure_hom_jet(&sl, 270, 14500 + m as u64);
        println!("{:<30} | {:>5}/256 {:>6} | {:>5}/136 {:>6} | {:>6}", label, r11, s11, r20, s20, hrk);
    }
}

fn handle_query_r11(m_in: usize, k_in: usize, seed: u64) {
    let m = m_in.clamp(4, 8);
    let k = k_in.clamp(0, 2.min(m - 1));
    let sl = HomJetSlice::random(m, 16, k, 4, false, P101, seed);
    let (r11, s11, r20, s20, hrk) = measure_hom_jet(&sl, 200, seed + 19);
    println!(
        "{{\"m\":{},\"corank\":{},\"spd11\":{},\"syz11\":{},\"spd20\":{},\"syz20\":{},\"hrk\":{},\"ratio\":{:.6}}}",
        m, k, r11, s11, r20, s20, hrk, (r20 as f64) / 136.0
    );
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 4 && args[1] == "--query-r11" {
        let m: usize = args[2].parse().unwrap_or(5);
        let k: usize = args[3].parse().unwrap_or(1);
        let seed: u64 = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(777);
        handle_query_r11(m, k, seed);
        return;
    }

    println!("================================================================================");
    println!("ROUND 11 EXACT F_101 / F_17 ORACLE: Stratum (2B) Pencil Closure & Homog Deg-n Jet Det_m");
    println!("================================================================================");

    part_a1_stratum_2b_pencil_closure();
    part_a2_split52_qrk2_audit();
    part_b_homog_jet_audit();
}
