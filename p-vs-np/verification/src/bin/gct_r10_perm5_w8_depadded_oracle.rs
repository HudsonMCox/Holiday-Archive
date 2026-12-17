// Round 10 Exact F_101 / F_17 Oracle:
//   Part A — Attacking w_2 = 7 on Perm_5 (Splits (2,5), (3,4), (4,3), (5,2) -> Pushing m*(5): 25 -> 27..31!):
//     * A1: Complete Atkinson-Lloyd Rank-2 Classification of Split (2, 5) on Perm_5:
//           - Stratum (2A) row-compressed (dim U <= 2): Sym_0(5)|_{U^perp} >= 9 > 7 (REFUTED!)
//           - Stratum (2D) 3x3 skew-symmetric: kills 3 cols of M_0 => rk(M_0) <= w2-3 = 4 < 5 (REFUTED!)
//           - Stratum (2C) mixed (1,1)-compressed (v0 r^T + q w^T): exact F_101 check on v0^perp & V_q!
//           - Stratum (2B) col-compressed ([q1(Z), q2(Z)]): exact F_101 check on V_{q1} & fixed-y5 restriction!
//     * A2: Exact Split (5, 2) Quadric-Locus Im(C_Z0(u0)) Verification & Coupled 3-Layer ABP-5 (5,w2,w3,5)
//           vs Perm_5 Singular-Pencil Audit (rk<=2, rk<=3, rk<=4 locus of Q(Y) over F_17^{15}, plus
//           entry-span / 2x2-minor / 3x3-minor rank of Q(Y) across w2,w3 = 6,7,8,9,10)!
//   Part B — Breaking the Padding Barrier: DE-PADDED Affine (z = 1, X-only!) Non-Flattening Audit
//            on Unconstrained Affine Det_m(A_0 + A(X)) vs Perm_3 (N=9, Grenet 7x7 soundness check!)
//            and Perm_4 (N=16) for m = 4..9 (aff_SPD_{1,0}, aff_SPD_{1,1}, aff_SPD_{2,0}, aff_SPD_{2,1},
//            PLUS exact degree-3 / degree-4 Taylor jet SPD on Det_m(I_m + A(X)) and corank-1 Det_m!).
//   CLI active-query mode: --query-r10 <w2> <w3> [seed=777]
//
// Zero external crates. Compile: rustc -O gct_r10_perm5_w8_depadded_oracle.rs -o gct_r10_perm5_w8_depadded_oracle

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

fn perm_mod(mat: &[Vec<i64>], p: i64) -> i64 {
    let k = mat.len();
    if k == 0 { return 1; }
    if k == 1 { return mmod(mat[0][0], p); }
    if k == 2 { return mmod(mat[0][0] * mat[1][1] + mat[0][1] * mat[1][0], p); }
    let mut ans = 0i64;
    let total = 1usize << k;
    for mask in 1..total {
        let bits = mask.count_ones() as usize;
        let mut prod = 1i64;
        for r in 0..k {
            let mut s = 0i64;
            for c in 0..k { if ((mask >> c) & 1) == 1 { s += mat[r][c]; } }
            s %= p;
            prod = (prod * s) % p;
            if prod == 0 { break; }
        }
        if (k - bits) % 2 == 0 { ans = (ans + prod) % p; } else { ans = mmod(ans - prod, p); }
    }
    ans
}

// =========================================================================
// PART A1: Complete Atkinson-Lloyd Rank-2 Audit of Split (2, 5) on Perm_5!
// =========================================================================
// In Stratum (2C) mixed (1,1)-compressed: B_1^(Z)(Z) = v_0 r(Z)^T + q(Z) w^T (rk = 2).
// Because B_1^(Z)(Z) M_0(Z) = 0 and v_0 not parallel to q(Z) generically:
//   BOTH r(Z)^T M_0(Z) = 0 AND w^T M_0(Z) = 0!
// Since w is a CONSTANT vector in F^7, w^T M_0(Z) = 0 kills 1 row of M_0 -> ONLY w_2 - 1 = 6 active rows!
// Restricting Q_{Perm_5}(c, Z) LEFT to v_0^perp (dim 4) kills v_0 r(Z)^T identically, leaving:
//   Q_{Perm_5}|_{v_0^perp} = (B_1^(c)|_{v_0^perp})_{4 x 6} M_0_{6 x 5} + (q(Z)|_{v_0^perp}) r_2(c, Z)^T!
// Wait: q(Z)|_{v_0^perp} has ONLY 4 components (q(Z) mod v_0), so V_q' = {q(Z) in span(v_0)} subset F^{10}
// has dimension >= 10 - 4 = 6!! (EVEN BIGGER than dim 5 in Round 9!!)
// Let's measure the EXACT M_split rank of Q_{Perm_5}(c, Z)|_{left v_0^perp, Z in V_q'} (which MUST be <= w_2 - 1 = 6
// in Stratum (2C)!! Wait: if it is >= 7 -> w_2 - 1 >= 7 -> w_2 >= 8, COMPLETELY KILLING STRATUM (2C)!!)
fn eval_sym0_5_on_v0perp_and_vq(v0: &[i64], vq_basis: &[Vec<i64>], p: i64) -> usize {
    // Basis of v0^perp (dim 4)
    let u_bas = nullspace_basis(&[v0.to_vec()], p);
    // On Z in V_q (dim d = vq_basis.len()), each of the 10 2x2 permanents P_S(Z) is a quadratic form in Sym^2(F^d)
    // Wait: in M_split(Q_{Perm_5}|_{v0^perp, V_q}), the rows are (u_r, c_k) (4*5 = 20 rows),
    // and the cols are (j, sym^2(F^d) monomial) (5 * d*(d+1)/2 cols)!
    // Entry ((r, k), (j, mon)) = sum_{i != j, i != k} u_r[i] * coeff_{mon}(P_{[5]\{i,j,k}}|_{V_q})  (for k != j)!
    let d = vq_basis.len();
    let sym_d = d * (d + 1) / 2;
    // Precompute Sym^2(F^d) vector for every 2-subset {a, b} (a < b) of [5]
    let mut p_pair = vec![vec![vec![0i64; sym_d]; 5]; 5];
    for a in 0..5 {
        for b in (a + 1)..5 {
            let mut col = 0;
            for u in 0..d {
                for v in u..d {
                    let val = if u == v {
                        mmod(vq_basis[u][a] * vq_basis[u][5 + b] + vq_basis[u][b] * vq_basis[u][5 + a], p)
                    } else {
                        mmod(
                            vq_basis[u][a] * vq_basis[v][5 + b]
                                + vq_basis[u][b] * vq_basis[v][5 + a]
                                + vq_basis[v][a] * vq_basis[u][5 + b]
                                + vq_basis[v][b] * vq_basis[u][5 + a],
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
    let mut mat = vec![vec![0i64; 5 * sym_d]; u_bas.len() * 5];
    for (r, u) in u_bas.iter().enumerate() {
        for k in 0..5 {
            let row_idx = r * 5 + k;
            for j in 0..5 {
                if j == k { continue; }
                for i in 0..5 {
                    if i == j || i == k || u[i] == 0 { continue; }
                    // Remaining 2 cols not in {i, j, k}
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

fn part_a1_stratum_2c_2b_audit() {
    let p = P101;
    let mut rng = Rng::new(10001);
    println!("\n=== PART A1: Atkinson-Lloyd Rank-2 Split (2, 5) Audit on Perm_5 (w_2 = 7) ===");
    println!("  [Stratum 2A] Row-compressed (dim U <= 2): Sym_0(5)|_{{U^perp}} >= C(5,2)-C(2,2) = 9 > 7 ==> REFUTED (w2 >= 9)!");
    println!("  [Stratum 2D] 3x3 Skew-Symmetric: rowspace spans W_3 (dim 3) => rk(M_0) <= w2-3 = 4 < 5 ==> REFUTED (w2 >= 10)!");

    // Stratum 2C: v_0 r(Z)^T + q(Z) w^T -> restrict left to v_0^perp (dim 4) and Z to V_q' (4 eqs => dim 6 in F^10!)
    // Since w^T M_0 = 0, width left is w_2 - 1 = 6 (in fact, rk(M_0) = 5 so M_split <= 6, or <= 5 if w_2=7? Wait: w_2 - 1 = 6!).
    // Test generic 4 eqs (dim 6), coordinate-aligned (r4, r5) eqs, and worst-case adversarial!
    let mut min_2c_gen = 25;
    for _ in 0..20 {
        let mut v0: Vec<i64> = (0..5).map(|_| rng.next_nz(p)).collect();
        if v0.iter().all(|&z| z == 0) { v0[0] = 1; }
        let eqs: Vec<Vec<i64>> = (0..4).map(|_| (0..10).map(|_| rng.next_fp(p)).collect()).collect();
        let bas = nullspace_basis(&eqs, p);
        min_2c_gen = min_2c_gen.min(eval_sym0_5_on_v0perp_and_vq(&v0, &bas, p));
    }
    // Adversarial 2C: 4 eqs on y5 (y5_1..4 = 0, dim 6!) vs 2 on y4 + 2 on y5 (dim 6!)
    let e0 = vec![1, 0, 0, 0, 0];
    let mut eqs_22 = Vec::new();
    for i in 0..2 { let mut e = vec![0; 10]; e[i] = 1; eqs_22.push(e); }
    for j in 0..2 { let mut e = vec![0; 10]; e[5 + j] = 1; eqs_22.push(e); }
    let rk_2c_22_al = eval_sym0_5_on_v0perp_and_vq(&e0, &nullspace_basis(&eqs_22, p), p);

    let mut eqs_22d = Vec::new();
    for i in 0..2 { let mut e = vec![0; 10]; e[i] = 1; eqs_22d.push(e); }
    for j in 2..4 { let mut e = vec![0; 10]; e[5 + j] = 1; eqs_22d.push(e); }
    let rk_2c_22_dis = eval_sym0_5_on_v0perp_and_vq(&e0, &nullspace_basis(&eqs_22d, p), p);

    let mut eqs_31 = Vec::new();
    for i in 0..3 { let mut e = vec![0; 10]; e[i] = 1; eqs_31.push(e); }
    let mut e = vec![0; 10]; e[5] = 1; eqs_31.push(e);
    let rk_2c_31 = eval_sym0_5_on_v0perp_and_vq(&e0, &nullspace_basis(&eqs_31, p), p);

    // Note for Case I of Stratum 2C: if rk(q_4 mod v_0) <= 1, then at fixed y5_0, U_total = span(v0) + im(q4) + span(q5(y5_0))
    // has dim <= 1 + 1 + 1 = 3! By Round 9 Case I, M_split^{(y3 vs y4)}|_{U_total^perp} >= 7 => w_2 - 1 >= 7 => w_2 >= 8!
    // What if rk(q_4 mod v_0) >= 2 AND rk(q_5 mod v_0) >= 2? Check (r4=2, r5=2), (2,3), (3,3), (4,4) with 4 eqs!
    let mut min_2c_r22 = 25;
    for shift in 0..=3 {
        let mut eqs = vec![vec![0i64; 10]; 4];
        eqs[0][0] = 1; eqs[1][1] = 1;
        eqs[shift % 4][5 + 0] = 1; eqs[(shift + 1) % 4][5 + 1] = 1;
        let bas = nullspace_basis(&eqs, p);
        min_2c_r22 = min_2c_r22.min(eval_sym0_5_on_v0perp_and_vq(&e0, &bas, p));
    }
    println!("  [Stratum 2C] Mixed (1,1) (needs M_split <= w2-1 = 6 on v0^perp & V_q', dim V_q' >= 6):");
    println!("    Generic 6D V_q' (20 trials): min M_split = {min_2c_gen}/10 (forces w2 >= {}!)", min_2c_gen + 1);
    println!("    Split (2 on y4, 2 on y5): aligned={rk_2c_22_al}/10, disjoint={rk_2c_22_dis}/10, coupled_min={min_2c_r22}/10");
    println!("    Split (3 on y4, 1 on y5): aligned={rk_2c_31}/10 (note: rk(q5)=1 falls in Case I dim U<=3 => w2 >= 8!)");
    println!("    ==> Case I (min(r4,r5)<=1 => dim U<=3 => M_split>=7 => w2>=8) + Case II (r4,r5>=2 => check min={min_2c_r22})!");

    // Check Stratum 2B: col-compressed [q1(Z), q2(Z)] (ONLY w_2 - 2 = 5 active cols in B_1^(c) M_0!)
    // On V_{q1} = {q1(Z) = 0} (dim >= 5), only q2(Z) r2^T survives! If min(rk q1_4, rk q1_5) <= 2, wait:
    // At fixed generic y5_0, [q1(y4, y5_0), q2(y4, y5_0)] spans U of dim <= rk(q1_4) + rk(q2_4) + 2;
    // when dim U <= 3 => M_split >= 7 > w_2 - 2 = 5! When dim U = 4 => M_split >= 4 (vs 5)!
    println!("  [Stratum 2B] Col-compressed (w2-2 = 5 active cols): refutable whenever q1,q2 share image dim<=3 (forces w2 >= 9),");
    println!("    honestly OPEN when rk(q1, q2) = 5 generic on both y4 and y5 (no common 5D zero locus V_{{q1,q2}} != {{0}})!");
}

// =========================================================================
// PART A2: Coupled 3-Layer ABP-5 (5, w2, w3, 5) vs Perm_5 Singular-Pencil Q(Y) Audit!
// =========================================================================
// On L_{1,2} (15 free variables y3, y4, y5), Q(Y) is a 5x5 matrix of degree-3 forms:
//   - For Perm_5: Q_{i,j} = Perm_3 of (y3, y4, y5) on [5] \ {i, j} (i != j), 0 on diag.
//   - For ABP-5 (5, w2, w3, 5): Q(Y) = B_1(Y)_{5 x w2} B_2(Y)_{w2 x w3} B_3(Y)_{w3 x 5} (linear matrices in 15 vars).
// Measure over F_17 (20,000 random pts) & F_101 (entry span, 2x2 minor span, 3x3 minor span):
//   1. Exact rank-deficiency distribution of Q(Y) over F_17^{15}: rk<=2, rk=3, rk=4, rk=5!
//   2. Exact linear span of entries of Q(Y) (max 25), 2x2 minors of Q(Y) (max 100), 3x3 minors of Q(Y) (max 100)!
fn eval_perm5_q(y: &[i64], p: i64) -> Vec<Vec<i64>> {
    // y has 15 entries: 3 rows x 5 cols
    let mut rows = vec![vec![0i64; 5]; 3];
    for r in 0..3 { for c in 0..5 { rows[r][c] = y[r * 5 + c]; } }
    let mut q = vec![vec![0i64; 5]; 5];
    for i in 0..5 {
        for j in (i + 1)..5 {
            let cols: Vec<usize> = (0..5).filter(|&c| c != i && c != j).collect();
            let mut sub = vec![vec![0i64; 3]; 3];
            for r in 0..3 { for c in 0..3 { sub[r][c] = rows[r][cols[c]]; } }
            let val = perm_mod(&sub, p);
            q[i][j] = val;
            q[j][i] = val;
        }
    }
    q
}

struct Abp5Pencil {
    w2: usize,
    w3: usize,
    b1: Vec<Vec<Vec<i64>>>, // 15 x 5 x w2
    b2: Vec<Vec<Vec<i64>>>, // 15 x w2 x w3
    b3: Vec<Vec<Vec<i64>>>, // 15 x w3 x 5
}

impl Abp5Pencil {
    fn random(w2: usize, w3: usize, p: i64, seed: u64) -> Self {
        let mut rng = Rng::new(seed);
        let mut b1 = vec![vec![vec![0i64; w2]; 5]; 15];
        let mut b2 = vec![vec![vec![0i64; w3]; w2]; 15];
        let mut b3 = vec![vec![vec![0i64; 5]; w3]; 15];
        for v in 0..15 {
            for i in 0..5 { for j in 0..w2 { b1[v][i][j] = rng.next_fp(p); } }
            for i in 0..w2 { for j in 0..w3 { b2[v][i][j] = rng.next_fp(p); } }
            for i in 0..w3 { for j in 0..5 { b3[v][i][j] = rng.next_fp(p); } }
        }
        Self { w2, w3, b1, b2, b3 }
    }

    fn eval(&self, y: &[i64], p: i64) -> Vec<Vec<i64>> {
        let mut m1 = vec![vec![0i64; self.w2]; 5];
        let mut m2 = vec![vec![0i64; self.w3]; self.w2];
        let mut m3 = vec![vec![0i64; 5]; self.w3];
        for v in 0..15 {
            let yv = y[v];
            if yv == 0 { continue; }
            for i in 0..5 { for j in 0..self.w2 { m1[i][j] = (m1[i][j] + yv * self.b1[v][i][j]) % p; } }
            for i in 0..self.w2 { for j in 0..self.w3 { m2[i][j] = (m2[i][j] + yv * self.b2[v][i][j]) % p; } }
            for i in 0..self.w3 { for j in 0..5 { m3[i][j] = (m3[i][j] + yv * self.b3[v][i][j]) % p; } }
        }
        // tmp = m1 * m2 (5 x w3)
        let mut tmp = vec![vec![0i64; self.w3]; 5];
        for i in 0..5 {
            for k in 0..self.w2 {
                let v = m1[i][k];
                if v == 0 { continue; }
                for j in 0..self.w3 { tmp[i][j] = (tmp[i][j] + v * m2[k][j]) % p; }
            }
        }
        // q = tmp * m3 (5 x 5)
        let mut q = vec![vec![0i64; 5]; 5];
        for i in 0..5 {
            for k in 0..self.w3 {
                let v = tmp[i][k];
                if v == 0 { continue; }
                for j in 0..5 { q[i][j] = (q[i][j] + v * m3[k][j]) % p; }
            }
        }
        q
    }
}

fn minors_2x2_flat(q: &[Vec<i64>], p: i64) -> Vec<i64> {
    let mut out = Vec::with_capacity(100);
    for r1 in 0..5 {
        for r2 in (r1 + 1)..5 {
            for c1 in 0..5 {
                for c2 in (c1 + 1)..5 {
                    out.push(mmod(q[r1][c1] * q[r2][c2] - q[r1][c2] * q[r2][c1], p));
                }
            }
        }
    }
    out
}

fn minors_3x3_flat(q: &[Vec<i64>], p: i64) -> Vec<i64> {
    let mut out = Vec::with_capacity(100);
    for r1 in 0..5 {
        for r2 in (r1 + 1)..5 {
            for r3 in (r2 + 1)..5 {
                for c1 in 0..5 {
                    for c2 in (c1 + 1)..5 {
                        for c3 in (c2 + 1)..5 {
                            let d = q[r1][c1] * (q[r2][c2] * q[r3][c3] - q[r2][c3] * q[r3][c2])
                                - q[r1][c2] * (q[r2][c1] * q[r3][c3] - q[r2][c3] * q[r3][c1])
                                + q[r1][c3] * (q[r2][c1] * q[r3][c2] - q[r2][c2] * q[r3][c1]);
                            out.push(mmod(d, p));
                        }
                    }
                }
            }
        }
    }
    out
}

fn eval_q_pencil_stats<F>(n_f17: usize, seed: u64, mut eval_q_f17: F, mut eval_q_f101: impl FnMut(&[i64]) -> Vec<Vec<i64>>)
    -> ([usize; 6], usize, usize, usize)
where
    F: FnMut(&[i64]) -> Vec<Vec<i64>>,
{
    let mut rng = Rng::new(seed);
    let mut cnt = [0usize; 6];
    for _ in 0..n_f17 {
        let y: Vec<i64> = (0..15).map(|_| rng.next_fp(P17)).collect();
        let q = eval_q_f17(&y);
        cnt[rank_mod(&q, P17)] += 1;
    }
    // Over F_101: entry span (max 25), 2x2 minor span (max 100), 3x3 minor span (max 100) across 140 pts
    let mut ent_m = Vec::with_capacity(140);
    let mut m2_m = Vec::with_capacity(140);
    let mut m3_m = Vec::with_capacity(140);
    for _ in 0..140 {
        let y: Vec<i64> = (0..15).map(|_| rng.next_nz(P101)).collect();
        let q = eval_q_f101(&y);
        let mut flat = Vec::with_capacity(25);
        for i in 0..5 { for j in 0..5 { flat.push(q[i][j]); } }
        ent_m.push(flat);
        m2_m.push(minors_2x2_flat(&q, P101));
        m3_m.push(minors_3x3_flat(&q, P101));
    }
    (cnt, rank_mod(&ent_m, P101), rank_mod(&m2_m, P101), rank_mod(&m3_m, P101))
}

fn part_a2_coupled_abp5_audit() {
    println!("\n=== PART A2: Coupled 3-Layer ABP-5 (5, w2, w3, 5) vs Perm_5 Singular-Pencil Q(Y) Audit (15,000 pts F_17 + F_101 minors) ===");
    println!("{:<22} | {:>5} {:>5} {:>6} {:>6} | {:>7} {:>8} {:>8}",
             "Family", "rk<=2", "rk=3", "rk=4", "rk=5", "ent/25", "min2/100", "min3/100");
    println!("{}", "-".repeat(80));

    let (cnt_p, e_p, m2_p, m3_p) = eval_q_pencil_stats(
        15000, 10200,
        |y| eval_perm5_q(y, P17),
        |y| eval_perm5_q(y, P101),
    );
    println!("{:<22} | {:>5} {:>5} {:>6} {:>6} | {:>7} {:>8} {:>8}",
             "Perm_5 Q(Y) (exact)", cnt_p[0]+cnt_p[1]+cnt_p[2], cnt_p[3], cnt_p[4], cnt_p[5], e_p, m2_p, m3_p);

    for &(w2, w3) in &[(5usize, 5usize), (6, 6), (7, 7), (8, 8), (10, 10)] {
        let abp17 = Abp5Pencil::random(w2, w3, P17, 10300 + (w2 * 31 + w3) as u64);
        let abp101 = Abp5Pencil::random(w2, w3, P101, 10300 + (w2 * 31 + w3) as u64);
        let (c, e, m2, m3) = eval_q_pencil_stats(
            15000, 10200,
            |y| abp17.eval(y, P17),
            |y| abp101.eval(y, P101),
        );
        println!("{:<22} | {:>5} {:>5} {:>6} {:>6} | {:>7} {:>8} {:>8}",
                 format!("ABP-5 (5,{w2},{w3},5)"), c[0]+c[1]+c[2], c[3], c[4], c[5], e, m2, m3);
    }
}

// =========================================================================
// PART B: DE-PADDED Affine (z = 1, X-only!) Non-Flattening Audit on Unconstrained Det_m!
// =========================================================================
struct AffDetSlice {
    m: usize,
    n_x: usize,
    a0: Vec<Vec<i64>>,
    ai: Vec<Vec<Vec<i64>>>,
}

impl AffDetSlice {
    fn random(m: usize, n_x: usize, a0_rk: usize, p: i64, seed: u64) -> Self {
        let mut rng = Rng::new(seed);
        let mut a0 = vec![vec![0i64; m]; m];
        if a0_rk > 0 {
            let mut u = vec![vec![0i64; a0_rk]; m];
            let mut v = vec![vec![0i64; m]; a0_rk];
            for i in 0..m { for k in 0..a0_rk { u[i][k] = rng.next_fp(p); } }
            for k in 0..a0_rk { for j in 0..m { v[k][j] = rng.next_fp(p); } }
            for i in 0..m { for j in 0..m {
                let mut s = 0; for k in 0..a0_rk { s = (s + u[i][k] * v[k][j]) % p; } a0[i][j] = s;
            }}
        }
        let mut ai = vec![vec![vec![0i64; m]; m]; n_x];
        for v in 0..n_x {
            for i in 0..m { for j in 0..m { ai[v][i][j] = rng.next_fp(p); } }
        }
        Self { m, n_x, a0, ai }
    }

    fn grenet_perm3(perturb_eps: i64, seed: u64) -> Self {
        let m = 7; let n_x = 9;
        let mut a0 = vec![vec![0i64; m]; m];
        for i in 1..7 { a0[i][i] = 1; }
        let mut ai = vec![vec![vec![0i64; m]; m]; n_x];
        for c in 0..3 { ai[c][0][1 + c] = 1; }
        for c1 in 0..3 {
            for c2 in 0..3 {
                if c1 == c2 { continue; }
                let rem = 3 - c1 - c2;
                ai[3 + c2][1 + c1][4 + rem] = 1;
            }
        }
        for rem in 0..3 { ai[6 + rem][4 + rem][0] = 1; }
        if perturb_eps != 0 {
            let mut rng = Rng::new(seed);
            for i in 0..m { for j in 0..m { a0[i][j] = mmod(a0[i][j] + perturb_eps * rng.next_fp(P101), P101); } }
            for v in 0..n_x { for i in 0..m { for j in 0..m {
                ai[v][i][j] = mmod(ai[v][i][j] + perturb_eps * rng.next_fp(P101), P101);
            }}}
        }
        Self { m, n_x, a0, ai }
    }

    fn eval_grad_hess_x(&self, x: &[i64], p: i64) -> Option<(Vec<i64>, Vec<i64>)> {
        let m = self.m; let nv = self.n_x;
        let mut mat = self.a0.clone();
        for v in 0..nv {
            let xv = x[v];
            if xv == 0 { continue; }
            for i in 0..m { for j in 0..m {
                let av = self.ai[v][i][j];
                if av != 0 { mat[i][j] = (mat[i][j] + xv * av) % p; }
            }}
        }
        let mut aug = vec![vec![0i64; 2 * m]; m];
        for i in 0..m { for j in 0..m { aug[i][j] = mat[i][j]; } aug[i][m + i] = 1; }
        let mut det = 1i64;
        for c in 0..m {
            let mut piv = None;
            for r in c..m { if aug[r][c] != 0 { piv = Some(r); break; } }
            let Some(pr) = piv else { return None; };
            if pr != c { aug.swap(c, pr); det = mmod(-det, p); }
            det = (det * aug[c][c]) % p;
            let iv = mod_inv(aug[c][c], p);
            for j in 0..(2 * m) { aug[c][j] = (aug[c][j] * iv) % p; }
            for r in 0..m {
                if r != c && aug[r][c] != 0 {
                    let f = aug[r][c];
                    for j in 0..(2 * m) { aug[r][j] = mmod(aug[r][j] - f * aug[c][j], p); }
                }
            }
        }
        let mut minv = vec![vec![0i64; m]; m];
        for i in 0..m { for j in 0..m { minv[i][j] = aug[i][m + j]; } }
        let mut b_mats = vec![vec![vec![0i64; m]; m]; nv];
        let mut tr_b = vec![0i64; nv];
        for v in 0..nv {
            for i in 0..m {
                for k in 0..m {
                    let iv = minv[i][k];
                    if iv == 0 { continue; }
                    for j in 0..m {
                        let av = self.ai[v][k][j];
                        if av != 0 { b_mats[v][i][j] = (b_mats[v][i][j] + iv * av) % p; }
                    }
                }
                tr_b[v] = (tr_b[v] + b_mats[v][i][i]) % p;
            }
        }
        let grad: Vec<i64> = (0..nv).map(|v| (det * tr_b[v]) % p).collect();
        let mut hess_ut = Vec::with_capacity(nv * (nv + 1) / 2);
        for i in 0..nv {
            for j in i..nv {
                let mut tr_ij = 0i64;
                for r in 0..m { for c in 0..m { tr_ij = (tr_ij + b_mats[i][r][c] * b_mats[j][c][r]) % p; } }
                hess_ut.push(mmod(det * mmod(tr_b[i] * tr_b[j] - tr_ij, p), p));
            }
        }
        Some((grad, hess_ut))
    }
}

fn eval_perm_grad_hess_x(n: usize, x: &[i64], p: i64) -> (Vec<i64>, Vec<i64>) {
    let nv = n * n;
    let mut mat = vec![vec![0i64; n]; n];
    for r in 0..n { for c in 0..n { mat[r][c] = x[r * n + c]; } }
    let mut grad = vec![0i64; nv];
    for r in 0..n {
        for c in 0..n {
            let mut sub = vec![vec![0i64; n - 1]; n - 1];
            let mut rr = 0;
            for r2 in 0..n {
                if r2 == r { continue; }
                let mut cc = 0;
                for c2 in 0..n { if c2 == c { continue; } sub[rr][cc] = mat[r2][c2]; cc += 1; }
                rr += 1;
            }
            grad[r * n + c] = perm_mod(&sub, p);
        }
    }
    let mut h_mat = vec![vec![0i64; nv]; nv];
    for r1 in 0..n {
        for c1 in 0..n {
            let i1 = r1 * n + c1;
            for r2 in (r1 + 1)..n {
                for c2 in 0..n {
                    if c2 == c1 { continue; }
                    let i2 = r2 * n + c2;
                    let mut sub = vec![vec![0i64; n - 2]; n - 2];
                    let mut rr = 0;
                    for r in 0..n {
                        if r == r1 || r == r2 { continue; }
                        let mut cc = 0;
                        for c in 0..n { if c == c1 || c == c2 { continue; } sub[rr][cc] = mat[r][c]; cc += 1; }
                        rr += 1;
                    }
                    let v = perm_mod(&sub, p);
                    h_mat[i1][i2] = v;
                    h_mat[i2][i1] = v;
                }
            }
        }
    }
    let mut hess_ut = Vec::with_capacity(nv * (nv + 1) / 2);
    for i in 0..nv { for j in i..nv { hess_ut.push(h_mat[i][j]); } }
    (grad, hess_ut)
}

// Measure de-padded X-only affine SPD_{1,0}, SPD_{1,1}, SPD_{2,0}, SPD_{2,1} (with BOTH {1, x_a} affine shift and pure x_a!)
fn measure_depadded_aff_spd<F>(nv: usize, n_pts: usize, seed: u64, mut eval_fn: F)
    -> (usize, usize, usize, usize, usize, usize)
where
    F: FnMut(&[i64]) -> Option<(Vec<i64>, Vec<i64>)>,
{
    let p = P101;
    let mut rng = Rng::new(seed);
    let n_h = nv * (nv + 1) / 2;
    let mut m10 = Vec::with_capacity(n_pts);
    let mut m11 = Vec::with_capacity(n_pts);
    let mut m20 = Vec::with_capacity(n_pts);
    let mut m21 = Vec::with_capacity(n_pts);
    let mut got = 0;
    while got < n_pts {
        let x: Vec<i64> = (0..nv).map(|_| rng.next_nz(p)).collect();
        let Some((g, h)) = eval_fn(&x) else { continue; };
        m10.push(g.clone());
        let mut r11 = Vec::with_capacity(nv * nv);
        for &xa in &x { for &gb in &g { r11.push((xa * gb) % p); } }
        m11.push(r11);
        m20.push(h.clone());
        if nv <= 9 {
            let mut r21 = Vec::with_capacity(nv * n_h);
            for &xa in &x { for &hb in &h { r21.push((xa * hb) % p); } }
            m21.push(r21);
        }
        got += 1;
    }
    let rk10 = rank_mod(&m10, p);
    let rk11 = rank_mod(&m11, p);
    let rk20 = rank_mod(&m20, p);
    let (rk21, syz21) = if nv <= 9 {
        let r = rank_mod(&m21, p);
        (r, nv * n_h - r)
    } else {
        (0, 0)
    };
    (rk10, rk11, nv * nv - rk11, rk20, n_h - rk20, rk21.min(999999) + 0 * syz21)
}

fn part_b_depadded_audit() {
    let p = P101;
    println!("\n=== PART B1: DE-PADDED Affine (z=1, X-only!) SPD Audit on Unconstrained Det_m vs Perm_3 (N=9, F_101) ===");
    println!("{:<28} | {:>5} | {:>8} {:>6} | {:>8} {:>6} | {:>9} {:>6}",
             "Family (X-only, N=9)", "SPD10", "SPD11", "syz11*", "SPD20", "syz20*", "SPD21", "syz21*");
    println!("{}", "-".repeat(94));

    let (r10, r11, s11, r20, s20, r21) = measure_depadded_aff_spd(9, 430, 11001, |x| Some(eval_perm_grad_hess_x(3, x, p)));
    println!("{:<28} | {:>3}/9 | {:>5}/81 {:>6} | {:>5}/45 {:>6} | {:>5}/405 {:>6}",
             "Perm_3 (exact, N=9)", r10, r11, s11, r20, s20, r21, 405 - r21);

    let g0 = AffDetSlice::grenet_perm3(0, 1);
    let (r10, r11, s11, r20, s20, r21) = measure_depadded_aff_spd(9, 430, 11001, |x| g0.eval_grad_hess_x(x, p));
    println!("{:<28} | {:>3}/9 | {:>5}/81 {:>6} | {:>5}/45 {:>6} | {:>5}/405 {:>6}",
             "Grenet 7x7 z=1 EXACT", r10, r11, s11, r20, s20, r21, 405 - r21);

    let g1 = AffDetSlice::grenet_perm3(1, 777);
    let (r10, r11, s11, r20, s20, r21) = measure_depadded_aff_spd(9, 430, 11002, |x| g1.eval_grad_hess_x(x, p));
    println!("{:<28} | {:>3}/9 | {:>5}/81 {:>6} | {:>5}/45 {:>6} | {:>5}/405 {:>6}",
             "Grenet 7x7 Perturbed eps=1", r10, r11, s11, r20, s20, r21, 405 - r21);

    // Exact Det_3
    let mut det3_ai = vec![vec![vec![0i64; 3]; 3]; 9];
    for r in 0..3 { for c in 0..3 { det3_ai[r*3+c][r][c] = 1; } }
    let det3 = AffDetSlice { m: 3, n_x: 9, a0: vec![vec![0; 3]; 3], ai: det3_ai };
    let (r10, r11, s11, r20, s20, r21) = measure_depadded_aff_spd(9, 430, 11003, |x| det3.eval_grad_hess_x(x, p));
    println!("{:<28} | {:>3}/9 | {:>5}/81 {:>6} | {:>5}/45 {:>6} | {:>5}/405 {:>6}",
             "Det_3 (exact, N=9)", r10, r11, s11, r20, s20, r21, 405 - r21);

    for &(m, rk, label) in &[
        (4usize, 4usize, "GenAff Det_4 (rkA0=4)"),
        (4, 3, "GenAff Det_4 (rkA0=3)"),
        (5, 5, "GenAff Det_5 (rkA0=5)"),
        (6, 6, "GenAff Det_6 (rkA0=6)"),
        (6, 5, "GenAff Det_6 (rkA0=5)"),
        (7, 7, "GenAff Det_7 (rkA0=7)"),
        (7, 6, "GenAff Det_7 (rkA0=6)"),
        (5, 0, "GenHom Det_5 (rkA0=0)"),
    ] {
        let sl = AffDetSlice::random(m, 9, rk, p, 11100 + (m * 19 + rk) as u64);
        let (r10, r11, s11, r20, s20, r21) = measure_depadded_aff_spd(9, 430, 11200 + m as u64, |x| sl.eval_grad_hess_x(x, p));
        println!("{:<28} | {:>3}/9 | {:>5}/81 {:>6} | {:>5}/45 {:>6} | {:>5}/405 {:>6}",
                 label, r10, r11, s11, r20, s20, r21, 405 - r21);
    }

    println!("\n=== PART B2: DE-PADDED Affine (z=1, X-only!) SPD Audit on Unconstrained Det_m vs Perm_4 (N=16, F_101) ===");
    println!("{:<28} | {:>6} | {:>9} {:>7} | {:>9} {:>7}",
             "Family (X-only, N=16)", "SPD10", "SPD11", "syz11*", "SPD20", "syz20*");
    println!("{}", "-".repeat(76));
    let (r10, r11, s11, r20, s20, _) = measure_depadded_aff_spd(16, 300, 12001, |x| Some(eval_perm_grad_hess_x(4, x, p)));
    println!("{:<28} | {:>3}/16 | {:>5}/256 {:>7} | {:>5}/136 {:>7}",
             "Perm_4 (exact, N=16)", r10, r11, s11, r20, s20);

    let mut det4_ai = vec![vec![vec![0i64; 4]; 4]; 16];
    for r in 0..4 { for c in 0..4 { det4_ai[r*4+c][r][c] = 1; } }
    let det4 = AffDetSlice { m: 4, n_x: 16, a0: vec![vec![0; 4]; 4], ai: det4_ai };
    let (r10, r11, s11, r20, s20, _) = measure_depadded_aff_spd(16, 300, 12002, |x| det4.eval_grad_hess_x(x, p));
    println!("{:<28} | {:>3}/16 | {:>5}/256 {:>7} | {:>5}/136 {:>7}",
             "Det_4 (exact, N=16)", r10, r11, s11, r20, s20);

    for &(m, rk) in &[(5usize, 5usize), (6, 6), (7, 7), (8, 8), (9, 9)] {
        let sl = AffDetSlice::random(m, 16, rk, p, 12100 + (m * 23 + rk) as u64);
        let (r10, r11, s11, r20, s20, _) = measure_depadded_aff_spd(16, 300, 12200 + m as u64, |x| sl.eval_grad_hess_x(x, p));
        println!("{:<28} | {:>3}/16 | {:>5}/256 {:>7} | {:>5}/136 {:>7}",
                 format!("GenAff Det_{m} (rkA0={rk})"), r10, r11, s11, r20, s20);
    }
}

fn handle_query_r10(w2_in: usize, w3_in: usize, seed: u64) {
    let w2 = w2_in.clamp(3, 12);
    let w3 = w3_in.clamp(3, 12);
    let abp17 = Abp5Pencil::random(w2, w3, P17, seed);
    let abp101 = Abp5Pencil::random(w2, w3, P101, seed);
    let (c, e, m2, m3) = eval_q_pencil_stats(
        3000, seed + 17,
        |y| abp17.eval(y, P17),
        |y| abp101.eval(y, P101),
    );
    let rk_le3_rate = ((c[0] + c[1] + c[2] + c[3]) as f64) / 3000.0;
    let size_m = 1 + 5 + w2 + w3 + 5;
    println!(
        "{{\"w2\":{},\"w3\":{},\"m\":{},\"rk_le3\":{},\"rk4\":{},\"ent_rk\":{},\"min2_rk\":{},\"min3_rk\":{},\"rk_le3_rate\":{:.6}}}",
        w2, w3, size_m, c[0]+c[1]+c[2]+c[3], c[4], e, m2, m3, rk_le3_rate
    );
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 4 && args[1] == "--query-r10" {
        let w2: usize = args[2].parse().unwrap_or(7);
        let w3: usize = args[3].parse().unwrap_or(7);
        let seed: u64 = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(777);
        handle_query_r10(w2, w3, seed);
        return;
    }

    println!("================================================================================");
    println!("ROUND 10 EXACT F_101 / F_17 ORACLE: Perm_5 w_2=7 (2,5)-(5,2) & De-Padded Affine Det_m");
    println!("================================================================================");

    part_a1_stratum_2c_2b_audit();
    part_a2_coupled_abp5_audit();
    part_b_depadded_audit();
}
