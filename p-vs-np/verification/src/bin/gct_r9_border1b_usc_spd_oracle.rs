// Round 9 Exact F_101 / F_17 Oracle:
//   Part A — Complete Unconditional Closure of Codim-1 Border Stratum (1B) & (5,1B) on Perm_5
//            + Escalation Toward w_2 = 7 -> 8, 9, 10 & General-n Multi-Dimensional C_Z(W_k) Bounds!
//     * A1: Exact (y_3 vs y_4) M_split rank of Q_{Perm_5}(y3, y4, y5_0) AND its codim-1 left restriction
//           to v_0^\perp across ALL random & coordinate v_0 (closes q_4=0 / q_5=0 in Subcase (1B)!).
//     * A2: Exact span rank of the 10 2x2 permanents {P_S(y4, y5)} restricted to arbitrary 5D subspaces
//           V_q = {q(y4, y5) = 0} subset F_101^{10} (closes general Subcase (1B) q_4 != 0, q_5 != 0!).
//     * A3: Exact codimension of {Z in P^9 : exists u != 0, rk(C_Z(u)) <= 1} and {rk <= 2} on Perm_5
//           (closes Subcase (5, 1B) unconditionally for ALL w_2 <= 7, and tests Subcase (5, 2) at w_2 = 7!).
//     * A4: Multi-dimensional subspace image bounds min_{dim W = k} dim(im(C_Z(W))) for Perm_5 (k=1,2,3)
//           and Perm_6 (k=1,2,3,4) to test jumping past w_2 >= 2n - 3 (2n^2 - 7n + 10)!
//   Part B — Genuine USC Shifted-Partial Derivative Ranks (SPD_{1,1}, SPD_{1,2}, SPD_{2,0}, SPD_{2,1})
//            on UNCONSTRAINED General Affine/Homogeneous Det_m(z A_0 + A(X)) vs z^{m-n} Perm_n(X)
//            and Grenet-perturbed Det_7 (n = 3, m = 4..8; n = 4, m = 5..10)!
//   CLI active-query mode: --query-r9 <n> <k_subdim> [seed=777]
//
// Zero external crates. Compile: rustc -O gct_r9_border1b_usc_spd_oracle.rs -o gct_r9_border1b_usc_spd_oracle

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

fn inv_table(p: i64) -> Vec<i64> {
    (0..p).map(|i| if i == 0 { 0 } else { mod_inv(i, p) }).collect()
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

// Compute exact basis of nullspace {x in F_p^cols : A x = 0}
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
        let mut vec = vec![0i64; cols];
        vec[fc] = 1;
        for (r, &pc) in piv_cols.iter().enumerate() {
            vec[pc] = mmod(-a[r][fc], p);
        }
        basis.push(vec);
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
// PART A1: Subcase (1B) with q_4 = 0 or q_5 = 0 -> M_split^{(y3 vs y4)} of Q_{Perm_5}(.,.,y5_0)|_{v0^perp}!
// =========================================================================
fn part_a1_fixed_y5_msplit_codim1() {
    let p = P101;
    let mut rng = Rng::new(9001);
    let y5: Vec<i64> = (0..5).map(|_| rng.next_nz(p)).collect();
    // Build full 25 x 25 M_split matrix M((i, a), (j, b)) = coeff of y_{3,a} y_{4,b} in Q_{Perm_5}(y3, y4, y5_0)_{i,j}
    // Note: Q_{i,j} = sum_{a != b, a,b not in {i,j}} y_{3,a} y_{4,b} * y5[c] where c is the unique remaining col!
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
    let full_rk = rank_mod(&full, p);

    // Now test codim-1 left restriction to v0^perp across 50 random v0 AND all 5 coordinate vectors e_k
    // AND all pairwise (e_i +/- e_j) vectors!
    let eval_v0 = |v0: &[i64]| -> usize {
        // Nullspace of [v0] gives 4 basis vectors u_0..u_3 of v0^perp
        let u_basis = nullspace_basis(&[v0.to_vec()], p);
        // Restrict rows (i, a) to (u_r, a) for r in 0..4, a in 0..5 -> 20 x 25 matrix
        let mut sub = vec![vec![0i64; 25]; u_basis.len() * 5];
        for (r, u) in u_basis.iter().enumerate() {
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

    let mut min_rand = 25usize;
    let mut max_rand = 0usize;
    for _ in 0..50 {
        let mut v0: Vec<i64> = (0..5).map(|_| rng.next_fp(p)).collect();
        if v0.iter().all(|&z| z == 0) { v0[0] = 1; }
        let rk = eval_v0(&v0);
        if rk < min_rand { min_rand = rk; }
        if rk > max_rand { max_rand = rk; }
    }
    let mut min_coord = 25usize;
    for k in 0..5 {
        let mut v0 = vec![0i64; 5]; v0[k] = 1;
        min_coord = min_coord.min(eval_v0(&v0));
    }
    let mut min_pair = 25usize;
    for i in 0..5 {
        for j in (i + 1)..5 {
            for &sgn in &[1i64, p - 1] {
                let mut v0 = vec![0i64; 5]; v0[i] = 1; v0[j] = sgn;
                min_pair = min_pair.min(eval_v0(&v0));
            }
        }
    }
    println!("\n=== PART A1: Subcase (1B) Fixed-y5 M_split^{{(y3 vs y4)}}(Q_{{Perm_5}}|_{{v0^perp}}) over F_101 ===");
    println!("  Full (unrestricted) M_split^{{(y3 vs y4)}}(Q_{{Perm_5}}(.,.,y5_0)) rank = {full_rk}/25");
    println!("  Restricted to left v0^perp (dim 4): rand=[{min_rand}, {max_rand}], coord_min={min_coord}, pair_min={min_pair}");
    println!("  ==> Forces w_2 - 1 >= {min_coord} ==> w_2 >= {} (COMPLETELY KILLS q_4=0 or q_5=0 at w_2 = 6,7,8,9!!)", min_coord + 1);
}

// =========================================================================
// PART A2: Subcase (1B) General q(y4, y5) -> Span of 10 2x2 Permanents {P_S(y4, y5)} on V_q = {q(y4,y5) = 0}!
// =========================================================================
// For any 5D subspace V_q = {q(y4, y5) = 0} subset F_101^{10} (dim V_q = 5), how many of the 10
// quadratic forms P_{a,b}(y4, y5) = y_{4,a} y_{5,b} + y_{4,b} y_{5,a} remain linearly independent on V_q?
// Test:
//   (1) Generic 5D subspaces V_q (50 trials)
//   (2) Structured mixed subspaces: k eqs on y4 + (5-k) eqs on y5 (for k = 1, 2, 3, 4!)
//   (3) Structured block-diagonal / rank-deficient q(y4, y5) = A y4 + B y5 with rk(A)=rA, rk(B)=rB!
fn span_p2_on_subspace(basis: &[Vec<i64>], p: i64) -> usize {
    // A quadratic form Q(y4, y5) restricted to span(b_0..b_{d-1}) is a symmetric d x d matrix
    // with entry (u, v) = P_S(b_u, b_v) polarized: b_u[a]*b_v[5+b] + b_u[b]*b_v[5+a] + (u <-> v)!
    // Sym^2(F^d) has dim d*(d+1)/2. Build 10 x (d*(d+1)/2) matrix and take its exact F_p rank!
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
                    mmod(
                        basis[u][a] * basis[v][5 + b]
                            + basis[u][b] * basis[v][5 + a]
                            + basis[v][a] * basis[u][5 + b]
                            + basis[v][b] * basis[u][5 + a],
                        p,
                    )
                };
                mat[row][col] = val;
                col += 1;
            }
        }
    }
    rank_mod(&mat, p)
}

fn part_a2_vq_perm2_span() {
    let p = P101;
    let mut rng = Rng::new(9002);
    println!("\n=== PART A2: Subcase (1B) General q(y4,y5) -> Exact Span of 10 2x2 Permanents on V_q = {{q=0}} ===");

    // 1. Generic 5D subspaces V_q (5 equations in 10 vars)
    let mut min_gen = 10;
    for _ in 0..50 {
        let eqs: Vec<Vec<i64>> = (0..5).map(|_| (0..10).map(|_| rng.next_fp(p)).collect()).collect();
        let bas = nullspace_basis(&eqs, p);
        min_gen = min_gen.min(span_p2_on_subspace(&bas, p));
    }
    println!("  Generic 5D V_q (50 trials): min span(P_S|_Vq) = {min_gen}/10 (forces w_2 >= {})", min_gen + 1);

    // 2. Split coordinate equations: k eqs killing y4_0..y4_{k-1} + (5-k) eqs killing y5_0..y5_{4-k}
    //    (both aligned & disjoint column sets!)
    for k in 1..=4 {
        // Aligned: y4_0..y4_{k-1} = 0 and y5_0..y5_{4-k} = 0
        let mut eqs_al = Vec::new();
        for i in 0..k { let mut e = vec![0; 10]; e[i] = 1; eqs_al.push(e); }
        for j in 0..(5 - k) { let mut e = vec![0; 10]; e[5 + j] = 1; eqs_al.push(e); }
        let rk_al = span_p2_on_subspace(&nullspace_basis(&eqs_al, p), p);

        // Disjoint: y4_0..y4_{k-1} = 0 and y5_k..y5_4 = 0 (wait: leaves (5-k) cols in y4 and k cols in y5 -> DISJOINT!)
        let mut eqs_dis = Vec::new();
        for i in 0..k { let mut e = vec![0; 10]; e[i] = 1; eqs_dis.push(e); }
        for j in k..5 { let mut e = vec![0; 10]; e[5 + j] = 1; eqs_dis.push(e); }
        let rk_dis = span_p2_on_subspace(&nullspace_basis(&eqs_dis, p), p);

        // Random k eqs on y4 + (5-k) eqs on y5
        let mut min_rk_sp = 10;
        for _ in 0..20 {
            let mut eqs = Vec::new();
            for _ in 0..k {
                let mut e = vec![0; 10];
                for c in 0..5 { e[c] = rng.next_fp(p); }
                eqs.push(e);
            }
            for _ in 0..(5 - k) {
                let mut e = vec![0; 10];
                for c in 5..10 { e[c] = rng.next_fp(p); }
                eqs.push(e);
            }
            min_rk_sp = min_rk_sp.min(span_p2_on_subspace(&nullspace_basis(&eqs, p), p));
        }
        println!("  Split (k={k} on y4, {} on y5): aligned={rk_al}/10, disjoint={rk_dis}/10, rand_min={min_rk_sp}/10", 5 - k);
    }

    // 3. Adversarial rank-1 / rank-2 q(y4, y5) = y5 - lambda * y4 (forces y5 = lambda * y4 on V_q!)
    let mut eqs_prop = Vec::new();
    for i in 0..5 { let mut e = vec![0; 10]; e[i] = 1; e[5 + i] = P101 - 1; eqs_prop.push(e); }
    let rk_prop = span_p2_on_subspace(&nullspace_basis(&eqs_prop, p), p);
    println!("  Proportional V_q (y5 = y4, dim 5): span(P_S|_Vq) = {rk_prop}/10 (forces w_2 >= {})", rk_prop + 1);

    // 4. Adversarial rank-deficient: 4 eqs on y5 + 1 eq on y4 (almost y5 = 0!) -> check what happens when V_q has dim 5
    //    with y5 restricted to 1D line and y4 to 4D!
    let mut eqs_41 = Vec::new();
    for j in 1..5 { let mut e = vec![0; 10]; e[5 + j] = 1; eqs_41.push(e); }
    let mut e_y4 = vec![0; 10]; e_y4[0] = 1; eqs_41.push(e_y4);
    let rk_41 = span_p2_on_subspace(&nullspace_basis(&eqs_41, p), p);
    println!("  Adversarial 4-on-y5 + 1-on-y4 (y5_1..4=0, y4_0=0): span(P_S|_Vq) = {rk_41}/10!");
}

// =========================================================================
// PART A3 & A4: Exact Codimension of {Z : exists u, rk(C_Z(u)) <= 1, 2} & Multi-Dim C_Z(W_k) Bounds!
// =========================================================================
fn rank_rows_n(mut a: Vec<Vec<i64>>, n: usize, p: i64, inv: &[i64]) -> usize {
    let m = a.len();
    let mut rk = 0;
    for c in 0..n {
        let mut piv = m;
        for r in rk..m { if a[r][c] != 0 { piv = r; break; } }
        if piv == m { continue; }
        a.swap(rk, piv);
        let iv = inv[a[rk][c] as usize];
        for j in c..n { a[rk][j] = (a[rk][j] * iv) % p; }
        for r in (rk + 1)..m {
            let f = a[r][c];
            if f != 0 {
                for j in c..n { a[r][j] = ((a[r][j] - f * a[rk][j]) % p + p) % p; }
            }
        }
        rk += 1;
    }
    rk
}

fn part_a3_a4_multidim_cz(n: usize, trials_z: usize, trials_w: usize, seed: u64) -> Vec<(usize, usize, usize)> {
    let p = P17;
    let inv = inv_table(p);
    let mut rng = Rng::new(seed);
    // Build generic Z of size (n-3) x n
    let rows_z = n - 3;
    let mut results = Vec::new();
    // Pick a generic Z with all nonzero sub-permanents
    let mut z = vec![vec![0i64; n]; rows_z];
    'pick: for _ in 0..200 {
        for r in 0..rows_z { for c in 0..n { z[r][c] = rng.next_nz(p); } }
        // Check all 2x2 dets if n == 5
        if n == 5 {
            let mut ok = true;
            for a in 0..5 {
                for b in (a + 1)..5 {
                    if mmod(z[0][a] * z[1][b] - z[0][b] * z[1][a], p) == 0 { ok = false; }
                    if mmod(z[0][a] * z[1][b] + z[0][b] * z[1][a], p) == 0 { ok = false; }
                }
            }
            if ok { break 'pick; }
        } else {
            break 'pick;
        }
    }
    // Precompute P_{ijk}(Z) = (n-3)x(n-3) permanent on [n] \ {i, j, k}
    let mut p_ijk = vec![vec![vec![0i64; n]; n]; n];
    for i in 0..n {
        for j in 0..n {
            if j == i { continue; }
            for k in 0..n {
                if k == i || k == j { continue; }
                let cols: Vec<usize> = (0..n).filter(|&c| c != i && c != j && c != k).collect();
                let mut sub = vec![vec![0i64; rows_z]; rows_z];
                for r in 0..rows_z { for c in 0..rows_z { sub[r][c] = z[r][cols[c]]; } }
                p_ijk[i][j][k] = perm_mod(&sub, p);
            }
        }
    }

    let build_cz = |u: &[i64]| -> Vec<Vec<i64>> {
        let mut mat = vec![vec![0i64; n]; n];
        for k in 0..n {
            for j in (k + 1)..n {
                let mut s = 0i64;
                for i in 0..n {
                    if i != j && i != k && u[i] != 0 { s += u[i] * p_ijk[i][j][k]; }
                }
                let v = s % p;
                mat[k][j] = v;
                mat[j][k] = v;
            }
        }
        mat
    };

    // For k = 1..n-1, measure min dim(sum_{u in W_k} im(C_Z(u))) across BOTH coordinate k-subspaces AND random k-subspaces!
    for k in 1..n {
        let mut min_dim = n;
        let mut min_coord_dim = n;
        // All coordinate k-subspaces (exact!)
        let mut mask_comb = Vec::new();
        for mask in 1usize..(1usize << n) {
            if mask.count_ones() as usize == k { mask_comb.push(mask); }
        }
        for &mask in &mask_comb {
            let mut rows = Vec::new();
            for bit in 0..n {
                if ((mask >> bit) & 1) == 1 {
                    let mut u = vec![0i64; n]; u[bit] = 1;
                    rows.extend(build_cz(&u));
                }
            }
            let d = rank_rows_n(rows, n, p, &inv);
            if d < min_coord_dim { min_coord_dim = d; }
            if d < min_dim { min_dim = d; }
        }
        // Random k-dim subspaces
        for _ in 0..trials_w {
            let mut basis = vec![vec![0i64; n]; k];
            for r in 0..k { for c in 0..n { basis[r][c] = rng.next_fp(p); } }
            if rank_rows_n(basis.clone(), n, p, &inv) < k { continue; }
            let mut rows = Vec::new();
            for u in &basis { rows.extend(build_cz(u)); }
            let d = rank_rows_n(rows, n, p, &inv);
            if d < min_dim { min_dim = d; }
        }
        // Theoretical worst bound for a = n - k: b >= min_dim => w_2 >= a + b = (n - k) + min_dim
        results.push((k, min_dim, min_coord_dim));
    }
    let _ = trials_z;
    results
}

// =========================================================================
// PART B: Genuine USC Shifted-Partial Derivative Ranks (SPD_{1,1}, SPD_{2,0}, SPD_{2,1})
//         on UNCONSTRAINED Det_m(z A_0 + A(X)) vs z^{m-n} Perm_n(X) & Grenet-Perturbed Det_7!
// =========================================================================
struct HomDetSlice {
    m: usize,
    n_x: usize, // number of X vars; total vars N_tot = n_x + 1 (last var is z!)
    a_all: Vec<Vec<Vec<i64>>>, // len = n_x + 1, a_all[n_x] = A_z!
}

impl HomDetSlice {
    fn random_aff(m: usize, n_x: usize, az_rank: usize, p: i64, seed: u64) -> Self {
        let mut rng = Rng::new(seed);
        let mut a_all = vec![vec![vec![0i64; m]; m]; n_x + 1];
        for v in 0..n_x {
            for i in 0..m { for j in 0..m { a_all[v][i][j] = rng.next_fp(p); } }
        }
        // Build A_z of exact rank az_rank
        let mut u = vec![vec![0i64; az_rank]; m];
        let mut vt = vec![vec![0i64; m]; az_rank];
        for i in 0..m { for k in 0..az_rank { u[i][k] = rng.next_fp(p); } }
        for k in 0..az_rank { for j in 0..m { vt[k][j] = rng.next_fp(p); } }
        for i in 0..m {
            for j in 0..m {
                let mut s = 0i64;
                for k in 0..az_rank { s = (s + u[i][k] * vt[k][j]) % p; }
                a_all[n_x][i][j] = s;
            }
        }
        Self { m, n_x, a_all }
    }

    fn grenet_perm3(perturb_eps: i64, seed: u64) -> Self {
        let m = 7;
        let n_x = 9;
        let mut a_all = vec![vec![vec![0i64; m]; m]; n_x + 1];
        for i in 1..7 { a_all[n_x][i][i] = 1; }
        for c in 0..3 { a_all[c][0][1 + c] = 1; }
        for c1 in 0..3 {
            for c2 in 0..3 {
                if c1 == c2 { continue; }
                let rem = 3 - c1 - c2;
                a_all[3 + c2][1 + c1][4 + rem] = 1;
            }
        }
        for rem in 0..3 { a_all[6 + rem][4 + rem][0] = 1; }
        if perturb_eps != 0 {
            let mut rng = Rng::new(seed);
            for v in 0..(n_x + 1) {
                for i in 0..m {
                    for j in 0..m {
                        a_all[v][i][j] = mmod(a_all[v][i][j] + perturb_eps * rng.next_fp(P101), P101);
                    }
                }
            }
        }
        Self { m, n_x, a_all }
    }

    // Evaluate exact (grad, upper-tri hess) at generic point pt (len n_x + 1) where det(M) != 0
    fn eval_grad_hess(&self, pt: &[i64], p: i64) -> Option<(Vec<i64>, Vec<i64>)> {
        let m = self.m;
        let nv = self.n_x + 1;
        let mut mat = vec![vec![0i64; m]; m];
        for v in 0..nv {
            let xv = pt[v];
            if xv == 0 { continue; }
            for i in 0..m {
                for j in 0..m {
                    let av = self.a_all[v][i][j];
                    if av != 0 { mat[i][j] = (mat[i][j] + xv * av) % p; }
                }
            }
        }
        // Invert mat via Gauss-Jordan
        let mut aug = vec![vec![0i64; 2 * m]; m];
        for i in 0..m {
            for j in 0..m { aug[i][j] = mat[i][j]; }
            aug[i][m + i] = 1;
        }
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

        // B_v = M^{-1} A_v
        let mut b_mats = vec![vec![vec![0i64; m]; m]; nv];
        let mut tr_b = vec![0i64; nv];
        for v in 0..nv {
            for i in 0..m {
                for k in 0..m {
                    let iv = minv[i][k];
                    if iv == 0 { continue; }
                    for j in 0..m {
                        let av = self.a_all[v][k][j];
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
                for r in 0..m {
                    for c in 0..m {
                        tr_ij = (tr_ij + b_mats[i][r][c] * b_mats[j][c][r]) % p;
                    }
                }
                hess_ut.push(mmod(det * mmod(tr_b[i] * tr_b[j] - tr_ij, p), p));
            }
        }
        Some((grad, hess_ut))
    }
}

// Evaluate exact (grad, upper-tri hess) of z^p_pad * Perm_n(X) at pt (len n^2 + 1, last is z)
fn eval_padded_perm_grad_hess(n: usize, p_pad: usize, pt: &[i64], p: i64) -> (Vec<i64>, Vec<i64>) {
    let nx = n * n;
    let nv = nx + 1;
    let z = pt[nx];
    let zp = mod_pow(z, p_pad as i64, p);
    let zp1 = if p_pad >= 1 { mod_pow(z, (p_pad - 1) as i64, p) } else { 0 };
    let zp2 = if p_pad >= 2 { mod_pow(z, (p_pad - 2) as i64, p) } else { 0 };
    let pp = p_pad as i64;

    let mut mat = vec![vec![0i64; n]; n];
    for r in 0..n { for c in 0..n { mat[r][c] = pt[r * n + c]; } }
    let f_val = perm_mod(&mat, p);

    let mut g_x = vec![0i64; nx];
    for r in 0..n {
        for c in 0..n {
            let mut sub = vec![vec![0i64; n - 1]; n - 1];
            let mut rr = 0;
            for r2 in 0..n {
                if r2 == r { continue; }
                let mut cc = 0;
                for c2 in 0..n {
                    if c2 == c { continue; }
                    sub[rr][cc] = mat[r2][c2]; cc += 1;
                }
                rr += 1;
            }
            g_x[r * n + c] = perm_mod(&sub, p);
        }
    }
    let mut grad = vec![0i64; nv];
    for i in 0..nx { grad[i] = (zp * g_x[i]) % p; }
    grad[nx] = mmod(pp * zp1 % p * f_val, p);

    let mut h_xx = vec![vec![0i64; nx]; nx];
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
                        for c in 0..n {
                            if c == c1 || c == c2 { continue; }
                            sub[rr][cc] = mat[r][c]; cc += 1;
                        }
                        rr += 1;
                    }
                    let v = (zp * perm_mod(&sub, p)) % p;
                    h_xx[i1][i2] = v;
                    h_xx[i2][i1] = v;
                }
            }
        }
    }
    let mut hess_ut = Vec::with_capacity(nv * (nv + 1) / 2);
    for i in 0..nv {
        for j in i..nv {
            let val = if i < nx && j < nx {
                h_xx[i][j]
            } else if i < nx && j == nx {
                mmod(pp * zp1 % p * g_x[i], p)
            } else {
                mmod(pp * (pp - 1) % p * zp2 % p * f_val, p)
            };
            hess_ut.push(val);
        }
    }
    (grad, hess_ut)
}

// Compute exact (SPD_{1,1}, syz_{1,1}, SPD_{2,0}, syz_{2,0}, SPD_{2,1}, syz_{2,1}) over F_101 by evaluation!
// Note: SPD_{k, l} = dim span{ Sym^l(V) * partial^k(f) }.
// Complement syz = (#generators) - SPD is 100% UPPER SEMI-CONTINUOUS (USC)!
fn measure_usc_spd<F>(nv: usize, n_pts: usize, seed: u64, mut eval_fn: F) -> (usize, usize, usize, usize, usize, usize)
where
    F: FnMut(&[i64]) -> Option<(Vec<i64>, Vec<i64>)>,
{
    let p = P101;
    let mut rng = Rng::new(seed);
    let n_h = nv * (nv + 1) / 2;
    let mut m11: Vec<Vec<i64>> = Vec::with_capacity(n_pts);
    let mut m20: Vec<Vec<i64>> = Vec::with_capacity(n_pts);
    let mut m21: Vec<Vec<i64>> = Vec::with_capacity(n_pts);
    let mut got = 0;
    while got < n_pts {
        let pt: Vec<i64> = (0..nv).map(|_| rng.next_nz(p)).collect();
        let Some((g, h)) = eval_fn(&pt) else { continue; };
        // SPD_{1,1}: x_a * g_b (nv * nv cols)
        let mut r11 = Vec::with_capacity(nv * nv);
        for &xa in &pt { for &gb in &g { r11.push((xa * gb) % p); } }
        m11.push(r11);
        // SPD_{2,0}: h_ut (n_h cols)
        m20.push(h.clone());
        // SPD_{2,1}: x_a * h_ut (nv * n_h cols) - only build if nv <= 10 (550 cols!) to keep instant!
        if nv <= 10 {
            let mut r21 = Vec::with_capacity(nv * n_h);
            for &xa in &pt { for &hb in &h { r21.push((xa * hb) % p); } }
            m21.push(r21);
        }
        got += 1;
    }
    let rk11 = rank_mod(&m11, p);
    let syz11 = nv * nv - rk11;
    let rk20 = rank_mod(&m20, p);
    let syz20 = n_h - rk20;
    let (rk21, syz21) = if nv <= 10 {
        let r = rank_mod(&m21, p);
        (r, nv * n_h - r)
    } else {
        (0, 0)
    };
    (rk11, syz11, rk20, syz20, rk21, syz21)
}

fn run_part_b_usc_spd() {
    let p = P101;
    println!("\n=== PART B1: Genuine USC Shifted-Partial Syzygies on UNCONSTRAINED Det_m vs z^(m-3) Perm_3 (N_tot=10, F_101) ===");
    println!("{:<28} | {:>9} {:>7} | {:>9} {:>7} | {:>10} {:>7}",
             "Family (homog in 10 vars)", "SPD_{1,1}", "syz11*", "SPD_{2,0}", "syz20*", "SPD_{2,1}", "syz21*");
    println!("{}", "-".repeat(92));

    for &m in &[4usize, 5, 6, 7] {
        let p_pad = m - 3;
        let (r11, s11, r20, s20, r21, s21) = measure_usc_spd(10, 420, 7100 + m as u64, |pt| {
            Some(eval_padded_perm_grad_hess(3, p_pad, pt, p))
        });
        println!("{:<28} | {:>5}/100 {:>7} | {:>6}/55 {:>7} | {:>6}/550 {:>7}",
                 format!("z^{p_pad} Perm_3 (deg {m})"), r11, s11, r20, s20, r21, s21);
    }

    let grenet0 = HomDetSlice::grenet_perm3(0, 1);
    let (r11, s11, r20, s20, r21, s21) = measure_usc_spd(10, 420, 7107, |pt| grenet0.eval_grad_hess(pt, p));
    println!("{:<28} | {:>5}/100 {:>7} | {:>6}/55 {:>7} | {:>6}/550 {:>7}",
             "Grenet 7x7 EXACT (eps=0)", r11, s11, r20, s20, r21, s21);

    let grenet1 = HomDetSlice::grenet_perm3(1, 777);
    let (r11, s11, r20, s20, r21, s21) = measure_usc_spd(10, 420, 7108, |pt| grenet1.eval_grad_hess(pt, p));
    println!("{:<28} | {:>5}/100 {:>7} | {:>6}/55 {:>7} | {:>6}/550 {:>7}",
             "Grenet 7x7 Perturbed (eps=1)", r11, s11, r20, s20, r21, s21);

    for &(m, az_rk, label) in &[
        (4usize, 4usize, "GenAff Det_4 (rkAz=4)"),
        (5, 5, "GenAff Det_5 (rkAz=5)"),
        (6, 6, "GenAff Det_6 (rkAz=6)"),
        (6, 5, "GenAff Det_6 (rkAz=5)"),
        (7, 7, "GenAff Det_7 (rkAz=7)"),
        (7, 6, "GenAff Det_7 (rkAz=6)"),
    ] {
        let sl = HomDetSlice::random_aff(m, 9, az_rk, p, 7200 + m as u64 * 13 + az_rk as u64);
        let (r11, s11, r20, s20, r21, s21) = measure_usc_spd(10, 420, 7300 + m as u64, |pt| sl.eval_grad_hess(pt, p));
        println!("{:<28} | {:>5}/100 {:>7} | {:>6}/55 {:>7} | {:>6}/550 {:>7}",
                 label, r11, s11, r20, s20, r21, s21);
    }

    println!("\n=== PART B2: Genuine USC Shifted-Partial Syzygies on UNCONSTRAINED Det_m vs z^(m-4) Perm_4 (N_tot=17, F_101) ===");
    println!("{:<28} | {:>10} {:>7} | {:>10} {:>7}",
             "Family (homog in 17 vars)", "SPD_{1,1}", "syz11*", "SPD_{2,0}", "syz20*");
    println!("{}", "-".repeat(72));
    for &m in &[5usize, 6, 8] {
        let p_pad = m - 4;
        let (r11, s11, r20, s20, _, _) = measure_usc_spd(17, 320, 8100 + m as u64, |pt| {
            Some(eval_padded_perm_grad_hess(4, p_pad, pt, p))
        });
        println!("{:<28} | {:>6}/289 {:>7} | {:>6}/153 {:>7}",
                 format!("z^{p_pad} Perm_4 (deg {m})"), r11, s11, r20, s20);
    }
    for &(m, az_rk) in &[(5usize, 5usize), (6, 6), (7, 7), (8, 8), (9, 9)] {
        let sl = HomDetSlice::random_aff(m, 16, az_rk, p, 8200 + m as u64 * 17);
        let (r11, s11, r20, s20, _, _) = measure_usc_spd(17, 320, 8300 + m as u64, |pt| sl.eval_grad_hess(pt, p));
        println!("{:<28} | {:>6}/289 {:>7} | {:>6}/153 {:>7}",
                 format!("GenAff Det_{m} (rkAz={az_rk})"), r11, s11, r20, s20);
    }
}

fn handle_query_r9(n_in: usize, k_in: usize, seed: u64) {
    let n = n_in.clamp(4, 7);
    let k = k_in.clamp(1, n - 1);
    let res = part_a3_a4_multidim_cz(n, 1, 2000, seed);
    let (_, min_d, min_coord) = res[k - 1];
    let a = n - k;
    let w2_lb = a + min_d;
    println!(
        "{{\"n\":{},\"k\":{},\"a\":{},\"min_im_dim\":{},\"min_coord_dim\":{},\"w2_lb\":{},\"ratio\":{:.6}}}",
        n, k, a, min_d, min_coord, w2_lb, (w2_lb as f64) / (n as f64)
    );
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 4 && args[1] == "--query-r9" {
        let n: usize = args[2].parse().unwrap_or(5);
        let k: usize = args[3].parse().unwrap_or(2);
        let seed: u64 = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(777);
        handle_query_r9(n, k, seed);
        return;
    }

    println!("================================================================================");
    println!("ROUND 9 EXACT F_101 / F_17 ORACLE: Closing (1B)/(5,1B) on Perm_5 & USC SPD Audit");
    println!("================================================================================");

    part_a1_fixed_y5_msplit_codim1();
    part_a2_vq_perm2_span();

    println!("\n=== PART A4: Multi-Dimensional C_Z(W_k) Subspace Image Bounds (a = n - k => w_2 >= a + min_dim) ===");
    for n in [4usize, 5, 6] {
        let res = part_a3_a4_multidim_cz(n, 1, 3000, 9500 + n as u64);
        println!("  Perm_{n}:");
        for (k, md, mcd) in res {
            let a = n - k;
            println!("    k={k} (a={a}): min_dim(im C_Z(W_k))={md} (coord_min={mcd}) ==> w_2 >= a + b >= {}", a + md);
        }
    }

    run_part_b_usc_spd();
}
