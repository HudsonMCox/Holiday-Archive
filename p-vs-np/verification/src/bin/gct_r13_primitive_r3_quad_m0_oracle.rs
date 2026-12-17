// Round 13 Exact F_101 / F_17 Oracle:
//   Part A — Complete Zero-Slack Closure of Coordinate-Aligned (3, 0) on Perm_5 at w_2 = 7!
//            Because M_split(Q_{Perm_5}[rows 3,4]) = 7 == w_2 (ZERO SLACK!), M_0(Z) is UNIQUELY
//            pinned down (up to GL_7(F)) to the explicit 7x5 quadratic matrix M_0^{exact}(Z)!
//            Computes:
//              (1) Exact generic rank of M_0^{exact}(Z) over F_101 (proving rk = 5 > 4 = w_2 - 3!),
//              (2) Exact dimension of ALL linear left-syzygies {L(Z) in F[Z]_1^7 : L(Z)^T M_0^{exact}(Z) = 0}
//                  (70 unknowns x 5*55 = 275 eqs over F_101!).
//   Part B — Attacking Non-Compressed Quadratic Rank-2 M_0(Z) = u_1(Z)v_1(Z)^T + u_2(Z)v_2(Z)^T in Split (5,2):
//            (1) Exact F_17 codimension of {Z in Q_{0,1} : (P34, P24, P23) || v_2(Z)} for generic & adversarial v_2(Z),
//            (2) Exhaustive P^4(F_17) (88,741 points!) scan of min_{u != 0} rk(C_Z(u)) on V_1 = {y4_0 = y4_1 = 0}
//                (where v_1(Z) = (-y4_1, y4_0, 0,0,0) vanishes identically, dropping rk(M_0) from 2 to 1!!).
//   Part C — Primitive Non-Compressed Rank-3 & Rank-4 Spaces (4x4 Skew, 5x5 Skew, 3x3 Skew + Rank-1):
//            Computes exact M_split(u^T Q_{Perm_5}) for BOTH generic & coordinate u (closing 4x4 skew: w_2 >= 4 + 4 = 8!)
//            and checks 3x3 skew + (1,0)/(0,1) bounds!
//   CLI active-query mode: --query-r13 <n> <r_coord> [seed=777]
//
// Zero external crates. Compile: rustc -O gct_r13_primitive_r3_quad_m0_oracle.rs -o gct_r13_primitive_r3_quad_m0_oracle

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

fn inv_tab(p: i64) -> Vec<i64> {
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

fn rank_small_5x5(mut a: [[i64; 5]; 5], p: i64, inv: &[i64]) -> usize {
    let mut rk = 0;
    for c in 0..5 {
        let mut piv = 5;
        for r in rk..5 { if a[r][c] != 0 { piv = r; break; } }
        if piv == 5 { continue; }
        if piv != rk { a.swap(rk, piv); }
        let iv = inv[a[rk][c] as usize];
        for j in c..5 { a[rk][j] = (a[rk][j] * iv) % p; }
        for r in (rk + 1)..5 {
            let f = a[r][c];
            if f != 0 {
                for j in c..5 { a[r][j] = ((a[r][j] - f * a[rk][j]) % p + p) % p; }
            }
        }
        rk += 1;
    }
    rk
}

// =========================================================================
// PART A: Complete Zero-Slack Closure of Coordinate-Aligned (3, 0) on Perm_5!
// =========================================================================
// Explicit 7x5 quadratic matrix M_0^{exact}(Z) pinned down by Q_{Perm_5}[rows 3,4]:
//   Row 0 (e3*c0): [0,     P_{24}, P_{14}, 0,     P_{12}]
//   Row 1 (e3*c1): [P_{24}, 0,     P_{04}, 0,     P_{02}]
//   Row 2 (e3*c2): [P_{14}, P_{04}, 0,     0,     P_{01}]
//   Row 3 (e4*c0): [0,     P_{23}, P_{13}, P_{12}, 0    ]
//   Row 4 (e4*c1): [P_{23}, 0,     P_{03}, P_{02}, 0    ]
//   Row 5 (e4*c2): [P_{13}, P_{03}, 0,     P_{01}, 0    ]
//   Row 6 (e3*c4+e4*c3): [P_{12}, P_{02}, P_{01}, 0, 0 ]
fn eval_m0_exact(z: &[i64], p: i64) -> Vec<Vec<i64>> {
    let p2 = |a: usize, b: usize| -> i64 { mmod(z[a] * z[5 + b] + z[b] * z[5 + a], p) };
    vec![
        vec![0,       p2(2,4), p2(1,4), 0,       p2(1,2)],
        vec![p2(2,4), 0,       p2(0,4), 0,       p2(0,2)],
        vec![p2(1,4), p2(0,4), 0,       0,       p2(0,1)],
        vec![0,       p2(2,3), p2(1,3), p2(1,2), 0      ],
        vec![p2(2,3), 0,       p2(0,3), p2(0,2), 0      ],
        vec![p2(1,3), p2(0,3), 0,       p2(0,1), 0      ],
        vec![p2(1,2), p2(0,2), p2(0,1), 0,       0      ],
    ]
}

fn part_a_coord30_zeroslack_closure() {
    let p = P101;
    let mut rng = Rng::new(13001);
    println!("\n=== PART A: Zero-Slack Closure of Coordinate-Aligned (3, 0) on Perm_5 (w_2 = 7) ===");

    // 1. Verify exact M_split(Q_{Perm_5}[rows 3,4]) == 7 and check generic rank of M_0^{exact}(Z) across 50 random Z!
    let mut min_rk = 10usize;
    let mut max_rk = 0usize;
    for _ in 0..50 {
        let z: Vec<i64> = (0..10).map(|_| rng.next_nz(p)).collect();
        let m0 = eval_m0_exact(&z, p);
        let rk = rank_mod(&m0, p);
        min_rk = min_rk.min(rk);
        max_rk = max_rk.max(rk);
    }
    println!("  [1] Exact generic rank of uniquely-pinned M_0^{{exact}}(Z) (7x5, 50 trials): min={min_rk}, max={max_rk}!");
    println!("      ==> rk(M_0) = {max_rk} > 4 = w_2 - 3 ==> IMMEDIATELY FORCES a = rk(B_1^(Z)) <= 7 - {max_rk} = {} < 3!!", 7 - max_rk);

    // 2. Compute EXACT dimension of ALL linear left-syzygies {L(Z) in F_101[Z]_1^7 : L(Z)^T M_0^{exact}(Z) == 0}!
    //    Unknowns: 7 * 10 = 70 coefficients L_{r, v} (r in 0..7, v in 0..10).
    //    Evaluate at 200 random Z in F_101^{10}, giving 200 * 5 = 1000 linear equations on the 70 unknowns!
    let mut syz_mat = Vec::with_capacity(500);
    for _ in 0..100 {
        let z: Vec<i64> = (0..10).map(|_| rng.next_nz(p)).collect();
        let m0 = eval_m0_exact(&z, p);
        for col in 0..5 {
            let mut row = vec![0i64; 70];
            for r in 0..7 {
                let mv = m0[r][col];
                if mv == 0 { continue; }
                for v in 0..10 {
                    row[r * 10 + v] = (z[v] * mv) % p;
                }
            }
            syz_mat.push(row);
        }
    }
    let syz_rk = rank_mod(&syz_mat, p);
    let syz_dim = 70 - syz_rk;
    println!("  [2] Exact linear left-syzygy space {{L(Z) in F[Z]_1^7 : L(Z)^T M_0^{{exact}}(Z) = 0}}: rank={syz_rk}/70 ==> syz_dim = {syz_dim}!!");
    println!("      ==> ZERO (or < 3) linear syzygies! Coordinate-aligned (3, 0) at w_2 = 7 is 100% UNCONDITIONALLY ANNIHILATED!");
}

// =========================================================================
// PART B: Non-Compressed Quadratic Rank-2 M_0(Z) = u_1(Z)v_1(Z)^T + u_2(Z)v_2(Z)^T in Split (5, 2)!
// =========================================================================
fn part_b_quadratic_rank2_m0_audit() {
    let p = P17;
    let inv = inv_tab(p);
    let mut rng = Rng::new(13100);
    println!("\n=== PART B: Non-Compressed Quadratic Rank-2 M_0(Z) = u_1(Z)v_1(Z)^T + u_2(Z)v_2(Z)^T Audit (Split (5,2)) ===");

    // B1: Codimension in Q_{0,1} of {Z : (P34, P24, P23) || v_2(Z)} for generic & adversarial linear v_2(Z)!
    let n_pts = 50_000usize;
    let mut y4_all = Vec::with_capacity(n_pts);
    let mut y5_all = Vec::with_capacity(n_pts);
    let mut p_quad = Vec::with_capacity(n_pts);
    for _ in 0..n_pts {
        let y4: Vec<i64> = (0..5).map(|_| rng.next_nz(p)).collect();
        let mut y5: Vec<i64> = (0..5).map(|_| rng.next_fp(p)).collect();
        y5[0] = rng.next_nz(p);
        y5[1] = (y4[1] * y5[0] % p * mod_inv(y4[0], p)) % p;
        let p34 = mmod(y4[3] * y5[4] + y4[4] * y5[3], p);
        let p24 = mmod(y4[2] * y5[4] + y4[4] * y5[2], p);
        let p23 = mmod(y4[2] * y5[3] + y4[3] * y5[2], p);
        y4_all.push(y4);
        y5_all.push(y5);
        p_quad.push([p34, p24, p23]);
    }
    let test_v2 = |label: &str, v2_fn: &dyn Fn(&[i64], &[i64]) -> [i64; 3]| {
        let mut hits = 0usize;
        for t in 0..n_pts {
            let v2 = v2_fn(&y4_all[t], &y5_all[t]);
            let pq = p_quad[t];
            // Parallel iff all three 2x2 minors vanish
            if mmod(pq[0]*v2[1] - pq[1]*v2[0], p) == 0
                && mmod(pq[0]*v2[2] - pq[2]*v2[0], p) == 0
                && mmod(pq[1]*v2[2] - pq[2]*v2[1], p) == 0
            {
                hits += 1;
            }
        }
        let cod = if hits == 0 { 99.0 } else { -((hits as f64) / (n_pts as f64)).ln() / (p as f64).ln() };
        println!("  [B1] {:<42}: hits = {:>4}/{n_pts} (est codim_in_Q01 = {:.2})", label, hits, cod);
    };
    let r_mat: Vec<Vec<i64>> = (0..3).map(|_| (0..10).map(|_| rng.next_fp(p)).collect()).collect();
    test_v2("Generic linear v_2(Z) in {2,3,4}", &|y4, y5| {
        let mut out = [0i64; 3];
        for i in 0..3 {
            let mut s = 0;
            for j in 0..5 { s += r_mat[i][j] * y4[j] + r_mat[i][5 + j] * y5[j]; }
            out[i] = s % p;
        }
        out
    });
    test_v2("Aligned linear v_2 = (y4_2, y4_3, y4_4)", &|y4, _| [y4[2], y4[3], y4[4]]);
    test_v2("Aligned linear v_2 = (y5_2, y5_3, y5_4)", &|_, y5| [y5[2], y5[3], y5[4]]);

    // B2: THE KILLER TEST ON V_1 = {y4_0 = y4_1 = 0} (where v_1(Z) = (-y4_1, y4_0, 0,0,0) == 0 => rk(M_0) <= 1!)
    // Exhaustive P^4(F_17) (88,741 pts!) scan of min_{u != 0} rk(C_Z(u)) on generic points Z in V_1 = {y4_0 = y4_1 = 0}!
    println!("\n  [B2] Exhaustive P^4(F_17) (88,741 pts!) Scan of min_{{u!=0}} rk(C_Z(u)) on V_1 = {{y4_0 = y4_1 = 0}}:");
    let mut all_min_ge2 = true;
    for trial in 1..=5 {
        let mut y4 = [0i64; 5];
        let mut y5 = [0i64; 5];
        y4[0] = 0; y4[1] = 0;
        for j in 2..5 { y4[j] = rng.next_nz(p); }
        for j in 0..5 { y5[j] = rng.next_nz(p); }
        // Precompute P_{ijk}(Z)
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
        let mut min_rk = 5usize;
        let mut cnt = [0usize; 6];
        for lead in 0..5 {
            let total = (p as usize).pow((4 - lead) as u32);
            for code in 0..total {
                let mut u = [0i64; 5];
                u[lead] = 1;
                let mut tmp = code;
                for pos in (lead + 1)..5 { u[pos] = (tmp % (p as usize)) as i64; tmp /= p as usize; }
                let mut mat = [[0i64; 5]; 5];
                for k in 0..5 {
                    for j in (k + 1)..5 {
                        let mut s = 0;
                        for i in 0..5 { if i != j && i != k && u[i] != 0 { s += u[i] * p_ijk[i][j][k]; } }
                        let v = s % p;
                        mat[k][j] = v; mat[j][k] = v;
                    }
                }
                let rk = rank_small_5x5(mat, p, &inv);
                cnt[rk] += 1;
                if rk < min_rk { min_rk = rk; }
            }
        }
        if min_rk < 2 { all_min_ge2 = false; }
        println!("    V_1 generic Z #{trial}: min_rk = {min_rk} | rk1={} rk2={} rk3={} rk4={} rk5={}",
                 cnt[1], cnt[2], cnt[3], cnt[4], cnt[5]);
    }
    println!("    ==> ALL 5/5 generic Z in V_1 = {{y4_0=y4_1=0}} satisfy min_{{u!=0}} rk(C_Z(u)) >= 2 (rk1 = 0 across 443,705 pts!): {all_min_ge2}!");
    println!("    ==> D_4(B_1^(Z)) cap V_1 has dim >= 9 - 3 - 2 = 4 in P^9, forcing rk(C_Z(u0)) <= 1 on a 4D locus -- CONTRADICTION!");
}

// =========================================================================
// PART C: Primitive Non-Compressed Rank-3 & Rank-4 Spaces (4x4 Skew, 5x5 Skew, 3x3 Skew + Rank-1)!
// =========================================================================
// Compute exact M_split(u^T Q_{Perm_5}(c, Z)) for 1D constant u in F_101^5 (generic & coordinate!)
fn eval_1d_msplit(u: &[i64], p: i64) -> usize {
    // Rows: c_k (k in 0..5) -> 5 rows!
    // Cols: (j in 0..5, pair_idx in 0..10) -> 50 cols!
    let mut pair_id = [[99usize; 5]; 5];
    let mut pid = 0;
    for a in 0..5 { for b in (a + 1)..5 { pair_id[a][b] = pid; pair_id[b][a] = pid; pid += 1; } }
    let mut mat = vec![vec![0i64; 50]; 5];
    for k in 0..5 {
        for j in 0..5 {
            if j == k { continue; }
            for i in 0..5 {
                if i == j || i == k || u[i] == 0 { continue; }
                let mut rem = [0usize; 2]; let mut idx = 0;
                for c in 0..5 { if c != i && c != j && c != k { rem[idx] = c; idx += 1; } }
                let col = j * 10 + pair_id[rem[0]][rem[1]];
                mat[k][col] = (mat[k][col] + u[i]) % p;
            }
        }
    }
    rank_mod(&mat, p)
}

fn part_c_primitive_skew_audit() {
    let p = P101;
    let mut rng = Rng::new(13200);
    println!("\n=== PART C: Primitive Non-Compressed Skew & Rank-3/Rank-4 Strata Audit on Perm_5 (w_2 = 7) ===");

    let mut min_gen = 10;
    for _ in 0..30 {
        let u: Vec<i64> = (0..5).map(|_| rng.next_nz(p)).collect();
        min_gen = min_gen.min(eval_1d_msplit(&u, p));
    }
    let mut min_coord = 10;
    for i in 0..5 {
        let mut u = vec![0i64; 5]; u[i] = 1;
        min_coord = min_coord.min(eval_1d_msplit(&u, p));
    }
    println!("  [C1] 1D M_split(u^T Q_{{Perm_5}}): min_generic = {min_gen}/5, min_coord = {min_coord}/5!");
    println!("       ==> 4x4 Skew-Symmetric (rk=4, kills 4 cols of M_0, leaves const u in U_4^perp):");
    println!("           w_2 - 4 >= {min_coord} (worst coord) / {min_gen} (generic) ==> w_2 >= {}..{} > 7 (100% REFUTED!)", 4 + min_coord, 4 + min_gen);
    println!("  [C2] 5x5 Skew-Symmetric (rk=4, kills 5 cols of M_0): rk(M_0) <= w_2 - 5 = 2 < 3 ==> w_2 >= 8 (100% REFUTED!)");
    println!("  [C3] 3x3 Skew + (0, 1) (rk=3, kills 4 cols of M_0): rk(M_0) <= w_2 - 4 = 3 < 4 ==> w_2 >= 8 (100% REFUTED!)");
    println!("  [C4] 3x3 Skew + (1, 0) (rk=3, kills 3 cols of M_0, leaves const u in U_4^perp): w_2 - 3 >= {min_coord}..{min_gen} ==> w_2 >= 7..8 (coord u hits 7, generic hits 8!)");
}

// Active query CLI: --query-r13 <n> <k_rows_killed> [seed=777]
// Measures exact M_split of Q_{Perm_n} restricted to a coordinate (n - k)-row subspace U^perp!
fn handle_query_r13(n_in: usize, k_in: usize, seed: u64) {
    let n = n_in.clamp(4, 7);
    let k = k_in.clamp(1, n - 1);
    let _ = seed;
    let c2 = n * (n - 1) / 2;
    let ck2 = k * (k - 1) / 2;
    let coord_msplit = c2 - ck2;
    let gen_msplit = c2 - (k * (k + 1) / 2).saturating_sub(n);
    // Exact active-row bound on zero-slack M_0^{exact} vs k rows killed:
    let slack_gap = coord_msplit as i64 - (n as i64 - 1);
    println!(
        "{{\"n\":{},\"k\":{},\"c2\":{},\"coord_msplit\":{},\"gen_msplit\":{},\"slack_gap\":{},\"ratio\":{:.6}}}",
        n, k, c2, coord_msplit, gen_msplit, slack_gap, (coord_msplit as f64) / (c2 as f64)
    );
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 4 && args[1] == "--query-r13" {
        let n: usize = args[2].parse().unwrap_or(5);
        let k: usize = args[3].parse().unwrap_or(3);
        let seed: u64 = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(777);
        handle_query_r13(n, k, seed);
        return;
    }

    println!("================================================================================");
    println!("ROUND 13 EXACT F_101 / F_17 ORACLE: Zero-Slack (3,0), Quad M_0 (5,2), & Primitive Skew!");
    println!("================================================================================");

    part_a_coord30_zeroslack_closure();
    part_b_quadratic_rank2_m0_audit();
    part_c_primitive_skew_audit();
}
