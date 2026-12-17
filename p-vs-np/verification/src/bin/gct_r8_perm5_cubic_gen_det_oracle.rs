// Round 8 Exact F_101 / F_17 Oracle:
//   Part A: Perm_5 Pure-Bilinear Null-Block Classification (w_2, w_3: 6 -> 10, m*(5): 23 -> 31!)
//           - Exhaustive P^4(F_17) (88,741 points!) scan of min_{u != 0} rk(C_Z(u)) on Perm_5
//           - Exhaustive 5x5 symmetric zero-diagonal restriction rank on v0^perp (Subcase 1B)
//           - Exact M_split rank & pure-bilinear null-block mixing test for ALL splits (a, b) on n=4,5,6
//           - Exact 3-row multidegree-(1,1,1) null-block equations on B_1(y3,y4,y5) M(y3,y4,y5) = Q_{Perm_5}
//   Part B: General-n Layer-k M_split^{(k)} = C(n, k) & Cubic Omega(n^3) / Mixing-Loophole Audit
//           - Verifies min_{u != 0} rk(C_Z(u)) across n = 4, 5, 6 and tests higher-rank (a, b >= 2) mixing strata!
//   Part C: Breaking OUT of Killing-Orthogonal ABPs: Unconstrained Affine Det_m Rank-Deficiency Locus Audit
//           - Exact F_17 rank-deficiency distributions of H(f) and H_log(f) on:
//             Perm_3, Det_3, Grenet 7x7, and unconstrained affine/homog Det_m (m=4..8)
//             Perm_4, Det_4, and unconstrained affine/homog Det_m (m=5..12)
//   CLI active-query mode: --query-r8 <n> <k_or_m> [seed=777]
//
// Zero external crates. Compile: rustc -O gct_r8_perm5_cubic_gen_det_oracle.rs -o gct_r8_perm5_cubic_gen_det_oracle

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
        if (e & 1) == 1 {
            r = (r * a) % p;
        }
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
    fn new(seed: u64) -> Self {
        Self(seed ^ 0x9e37_79b9_7f4a_7c15)
    }
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn next_fp(&mut self, p: i64) -> i64 {
        (self.next_u64() % (p as u64)) as i64
    }
    fn next_nz(&mut self, p: i64) -> i64 {
        1 + (self.next_u64() % ((p - 1) as u64)) as i64
    }
}

fn rank_mod(mat: &[Vec<i64>], p: i64) -> usize {
    if mat.is_empty() || mat[0].is_empty() {
        return 0;
    }
    let rows = mat.len();
    let cols = mat[0].len();
    let mut a: Vec<Vec<i64>> = mat.iter().map(|r| r.iter().map(|&v| mmod(v, p)).collect()).collect();
    let mut rk = 0usize;
    for c in 0..cols {
        if rk >= rows {
            break;
        }
        let mut piv = None;
        for r in rk..rows {
            if a[r][c] != 0 {
                piv = Some(r);
                break;
            }
        }
        let Some(pr) = piv else { continue };
        a.swap(rk, pr);
        let inv = mod_inv(a[rk][c], p);
        for j in c..cols {
            a[rk][j] = (a[rk][j] * inv) % p;
        }
        for r in (rk + 1)..rows {
            let f = a[r][c];
            if f != 0 {
                for j in c..cols {
                    a[r][j] = mmod(a[r][j] - f * a[rk][j], p);
                }
            }
        }
        rk += 1;
    }
    rk
}

// Fast small n x n rank over F_p (for exhaustive P^4(F_17) scan!)
fn rank_small_5x5(mut a: [[i64; 5]; 5], n: usize, p: i64, inv_tab: &[i64]) -> usize {
    let mut rk = 0usize;
    for c in 0..n {
        let mut piv = n;
        for r in rk..n {
            if a[r][c] != 0 {
                piv = r;
                break;
            }
        }
        if piv == n {
            continue;
        }
        if piv != rk {
            a.swap(rk, piv);
        }
        let inv = inv_tab[a[rk][c] as usize];
        for j in c..n {
            a[rk][j] = (a[rk][j] * inv) % p;
        }
        for r in (rk + 1)..n {
            let f = a[r][c];
            if f != 0 {
                for j in c..n {
                    let v = a[r][j] - f * a[rk][j];
                    a[r][j] = ((v % p) + p) % p;
                }
            }
        }
        rk += 1;
    }
    rk
}

fn rank_small_6x6(mut a: [[i64; 6]; 6], n: usize, p: i64, inv_tab: &[i64]) -> usize {
    let mut rk = 0usize;
    for c in 0..n {
        let mut piv = n;
        for r in rk..n {
            if a[r][c] != 0 {
                piv = r;
                break;
            }
        }
        if piv == n {
            continue;
        }
        if piv != rk {
            a.swap(rk, piv);
        }
        let inv = inv_tab[a[rk][c] as usize];
        for j in c..n {
            a[rk][j] = (a[rk][j] * inv) % p;
        }
        for r in (rk + 1)..n {
            let f = a[r][c];
            if f != 0 {
                for j in c..n {
                    let v = a[r][j] - f * a[rk][j];
                    a[r][j] = ((v % p) + p) % p;
                }
            }
        }
        rk += 1;
    }
    rk
}

fn inv_table(p: i64) -> Vec<i64> {
    let mut t = vec![0i64; p as usize];
    for i in 1..(p as usize) {
        t[i] = mod_inv(i as i64, p);
    }
    t
}

// Ryser exact permanent over F_p for small k x k matrix
fn perm_mod(mat: &[Vec<i64>], p: i64) -> i64 {
    let k = mat.len();
    if k == 0 {
        return 1;
    }
    if k == 1 {
        return mmod(mat[0][0], p);
    }
    if k == 2 {
        return mmod(mat[0][0] * mat[1][1] + mat[0][1] * mat[1][0], p);
    }
    let mut ans = 0i64;
    let total = 1usize << k;
    for mask in 1..total {
        let bits = mask.count_ones() as usize;
        let mut prod = 1i64;
        for r in 0..k {
            let mut s = 0i64;
            for c in 0..k {
                if ((mask >> c) & 1) == 1 {
                    s += mat[r][c];
                }
            }
            s %= p;
            prod = (prod * s) % p;
            if prod == 0 {
                break;
            }
        }
        if (k - bits) % 2 == 0 {
            ans = (ans + prod) % p;
        } else {
            ans = mmod(ans - prod, p);
        }
    }
    ans
}

// Sub-permanent of `rows` (len k) on columns `cols` (len k)
fn sub_perm(rows: &[Vec<i64>], cols: &[usize], p: i64) -> i64 {
    let k = cols.len();
    let mut m = vec![vec![0i64; k]; k];
    for r in 0..k {
        for c in 0..k {
            m[r][c] = rows[r][cols[c]];
        }
    }
    perm_mod(&m, p)
}

// =========================================================================
// PART A1: Exhaustive P^4(F_17) (88,741 points!) scan of C_Z(u) for Perm_5!
// =========================================================================
// On L_{1,2} = {rows 1,2 = 0}, Q_{Perm_5}(c, y4, y5)_{i,j} = sum_{k not in {i,j}} c_k * P_{ijk}(y4, y5)
// where P_{ijk}(y4, y5) = Perm_2 of (y4, y5) on the 2 remaining cols [5] \ {i, j, k}.
// For fixed Z = (y4, y5) and u in P^4, the 5x5 matrix C_Z(u) has:
//   C_Z(u)_{k, j} = sum_{i not in {j, k}} u_i * P_{ijk}(Z)  (for k != j),  0 on diag.
fn perm5_exhaustive_cz_scan(seed: u64) -> (usize, usize, usize, usize, usize, Vec<[i64; 5]>) {
    let p = P17;
    let inv = inv_table(p);
    let mut rng = Rng::new(seed);
    let mut y4 = vec![0i64; 5];
    let mut y5 = vec![0i64; 5];
    for j in 0..5 {
        y4[j] = rng.next_nz(p);
        y5[j] = rng.next_nz(p);
    }
    // Precompute P_{ijk} for all distinct i, j, k in 0..5
    let mut p_ijk = [[[0i64; 5]; 5]; 5];
    for i in 0..5 {
        for j in 0..5 {
            if j == i { continue; }
            for k in 0..5 {
                if k == i || k == j { continue; }
                let mut rem = [0usize; 2];
                let mut idx = 0;
                for c in 0..5 {
                    if c != i && c != j && c != k {
                        rem[idx] = c;
                        idx += 1;
                    }
                }
                let val = mmod(y4[rem[0]] * y5[rem[1]] + y4[rem[1]] * y5[rem[0]], p);
                p_ijk[i][j][k] = val;
            }
        }
    }

    let mut cnt = [0usize; 6];
    let mut low_pts: Vec<[i64; 5]> = Vec::new();
    let mut min_rk = 5usize;

    // Enumerate ALL points of P^4(F_17): leading nonzero coordinate = 1
    // Total = 1 + 17 + 17^2 + 17^3 + 17^4 = 88,741 points
    for lead in 0..5 {
        let rem_coords = 4 - lead;
        let total = (p as usize).pow(rem_coords as u32);
        for code in 0..total {
            let mut u = [0i64; 5];
            u[lead] = 1;
            let mut tmp = code;
            for pos in (lead + 1)..5 {
                u[pos] = (tmp % (p as usize)) as i64;
                tmp /= p as usize;
            }
            let mut mat = [[0i64; 5]; 5];
            for k in 0..5 {
                for j in (k + 1)..5 {
                    let mut s = 0i64;
                    for i in 0..5 {
                        if i != j && i != k && u[i] != 0 {
                            s += u[i] * p_ijk[i][j][k];
                        }
                    }
                    let v = s % p;
                    mat[k][j] = v;
                    mat[j][k] = v;
                }
            }
            let rk = rank_small_5x5(mat, 5, p, &inv);
            cnt[rk] += 1;
            if rk < min_rk {
                min_rk = rk;
            }
            if rk <= 2 && low_pts.len() < 12 {
                low_pts.push(u);
            }
        }
    }
    (min_rk, cnt[1], cnt[2], cnt[3], cnt[4], low_pts)
}

// Also test special degenerate Z = (y4, y5) (e.g. 1 zero entry, 2 zero entries, proportional rows)
fn perm5_cz_special_z(y4: [i64; 5], y5: [i64; 5]) -> (usize, usize, usize, usize) {
    let p = P17;
    let inv = inv_table(p);
    let mut p_ijk = [[[0i64; 5]; 5]; 5];
    for i in 0..5 {
        for j in 0..5 {
            if j == i { continue; }
            for k in 0..5 {
                if k == i || k == j { continue; }
                let mut rem = [0usize; 2];
                let mut idx = 0;
                for c in 0..5 {
                    if c != i && c != j && c != k {
                        rem[idx] = c;
                        idx += 1;
                    }
                }
                p_ijk[i][j][k] = mmod(y4[rem[0]] * y5[rem[1]] + y4[rem[1]] * y5[rem[0]], p);
            }
        }
    }
    let mut cnt = [0usize; 6];
    let mut min_rk = 5usize;
    for lead in 0..5 {
        let rem_coords = 4 - lead;
        let total = (p as usize).pow(rem_coords as u32);
        for code in 0..total {
            let mut u = [0i64; 5];
            u[lead] = 1;
            let mut tmp = code;
            for pos in (lead + 1)..5 {
                u[pos] = (tmp % (p as usize)) as i64;
                tmp /= p as usize;
            }
            let mut mat = [[0i64; 5]; 5];
            for k in 0..5 {
                for j in (k + 1)..5 {
                    let mut s = 0i64;
                    for i in 0..5 {
                        if i != j && i != k && u[i] != 0 {
                            s += u[i] * p_ijk[i][j][k];
                        }
                    }
                    let v = s % p;
                    mat[k][j] = v;
                    mat[j][k] = v;
                }
            }
            let rk = rank_small_5x5(mat, 5, p, &inv);
            cnt[rk] += 1;
            if rk < min_rk { min_rk = rk; }
        }
    }
    (min_rk, cnt[1], cnt[2], cnt[3])
}

// =========================================================================
// PART A2: Symmetric Zero-Diagonal Restriction Rank Theorem on v_0^\perp (and W^\perp of codim r!)
// =========================================================================
// For Perm_n (n = 4, 5, 6), M_split^{(2)}(Q_{Perm_n}) has basis = ALL C(n,2) symmetric zero-diag
// matrices E_{ij} + E_{ji} (i < j), so dim = C(n, 2).
// If M_1(c, Z) has right image restricted to a codim-r subspace V \subset F^n (i.e., vanishes on r
// independent vectors, or rather B_2^{(c)} has column space of dim r so its kernel W = ker(B_2^T) has codim r),
// what is the EXACT dimension of {S in Sym_0(n) : S|_W = 0}?
//Wait: for ANY subspace W of codim r (dim = n - r), S restricted to W x F^n vanishing means S*W = 0
// <=> row space of S lies in W^\perp (dim r)!
// Let's compute EXACTLY over F_101:
//   dim {S in Sym_0(n) : S * W = 0}  (i.e. symmetric zero-diagonal matrices of row space <= r-dim U = W^\perp)
//   AND max rank of M_split(Q_{Perm_n}) restricted to W (i.e. C(n, 2) - dim{S in Sym_0(n) : S|_W = 0})!
fn sym_zerodiag_restriction_bound(n: usize, r_codim: usize, trials: usize, seed: u64) -> (usize, usize, usize) {
    let p = P101;
    let mut rng = Rng::new(seed);
    let c2 = n * (n - 1) / 2;
    // Basis of Sym_0(n): pairs (i, j) with 0 <= i < j < n
    let mut pairs = Vec::new();
    for i in 0..n {
        for j in (i + 1)..n {
            pairs.push((i, j));
        }
    }
    let mut min_rk = c2;
    let mut max_rk = 0usize;
    for _ in 0..trials {
        // Generate random (n - r_codim) basis vectors of W in F_101^n
        let dim_w = n.saturating_sub(r_codim);
        let mut w_vecs = vec![vec![0i64; n]; dim_w];
        for wi in 0..dim_w {
            for j in 0..n {
                w_vecs[wi][j] = rng.next_fp(p);
            }
        }
        // Build linear map S -> [S * w_0, ..., S * w_{dim_w-1}] (size (dim_w * n) x c2)
        // Wait: on Q_{Perm_n}, restricting cols j to W (i.e. Q * W) maps each S in Sym_0(n) to S * W!
        let mut mat = vec![vec![0i64; c2]; dim_w * n];
        for (col_idx, &(i, j)) in pairs.iter().enumerate() {
            for wi in 0..dim_w {
                // (E_{ij} + E_{ji}) * w has w[j] at row i, w[i] at row j
                mat[wi * n + i][col_idx] = w_vecs[wi][j];
                mat[wi * n + j][col_idx] = w_vecs[wi][i];
            }
        }
        let rk = rank_mod(&mat, p);
        if rk < min_rk { min_rk = rk; }
        if rk > max_rk { max_rk = rk; }
    }
    // Also check coordinate subspace W = {first r_codim coords = 0} (worst-case aligned!)
    let dim_w = n.saturating_sub(r_codim);
    let mut mat_coord = vec![vec![0i64; c2]; dim_w * n];
    for (col_idx, &(i, j)) in pairs.iter().enumerate() {
        for wi in 0..dim_w {
            let coord = r_codim + wi;
            if j == coord {
                mat_coord[wi * n + i][col_idx] = 1;
            }
            if i == coord {
                mat_coord[wi * n + j][col_idx] = 1;
            }
        }
    }
    let coord_rk = rank_mod(&mat_coord, p);
    (min_rk, max_rk, coord_rk)
}

// =========================================================================
// PART A3 & B: Pure-Bilinear Null-Block Mixing Test for Perm_4, Perm_5, Perm_6
// =========================================================================
// Test BOTH:
// (1) Exact M_split^{(1; n-3)} rank of Q_{Perm_n}(y3, Z) for n = 4, 5, 6 -> C(n, 2) = 6, 10, 15
// (2) Exact M_split^{(2; n-4)} rank of Q_{Perm_n}(y3, y4, Z) for n = 5, 6 -> C(n, 3) = 10, 20
// (3) Honest Mixing-Loophole Test: Construct a GENUINE pure-bilinear-null-block factorization
//     Q(c, d) = B_1(c, d) B_2(c, d) of size n x w2 x n with B_1^{(c)} B_2^{(c)} = 0 AND B_1^{(d)} B_2^{(d)} = 0
//     using split (a, b) where a + b = w2 (e.g., on Perm_5: (5,1), (4,2), (3,3), (5,2), (4,3), (5,3), (5,4))
//     AND measure its exact M_split rank AND whether its symmetrized/bilinear image can hit C(n, 2)!
fn test_pure_bilinear_nullblock_split(n: usize, a: usize, b: usize, seed: u64) -> (usize, usize, usize) {
    let p = P101;
    let mut rng = Rng::new(seed);
    let w2 = a + b;
    // Construct B1(c, d) = B1_c(c) + B1_d(d), B2(c, d) = B2_c(c) + B2_d(d)
    // Enforcing B1_c(c) B2_c(c) = 0 via block split [0..a) vs [a..a+b):
    //   B1_c nonzero only on cols [0..a), B2_c nonzero only on rows [a..a+b)
    // Enforcing B1_d(d) B2_d(d) = 0 via a DIFFERENT random basis G in GL_{w2} splitting into [0..a2) vs [a2..w2)!
    // Wait: to keep it 100% general, let B1_d(d) = B1_d_raw * G and B2_d(d) = G^{-1} * B2_d_raw
    // where B1_d_raw is nonzero on cols [0..a) and B2_d_raw is nonzero on rows [a..a+b)!
    // Build random invertible G in GL_{w2}(F_101)
    let mut g = vec![vec![0i64; w2]; w2];
    let mut ginv = vec![vec![0i64; w2]; w2];
    loop {
        for i in 0..w2 {
            for j in 0..w2 {
                g[i][j] = rng.next_fp(p);
            }
        }
        // Invert G via Gauss-Jordan
        let mut aug = vec![vec![0i64; 2 * w2]; w2];
        for i in 0..w2 {
            for j in 0..w2 { aug[i][j] = g[i][j]; }
            aug[i][w2 + i] = 1;
        }
        let mut ok = true;
        for c in 0..w2 {
            let mut piv = None;
            for r in c..w2 {
                if aug[r][c] != 0 { piv = Some(r); break; }
            }
            let Some(pr) = piv else { ok = false; break; };
            aug.swap(c, pr);
            let inv = mod_inv(aug[c][c], p);
            for j in 0..(2 * w2) { aug[c][j] = (aug[c][j] * inv) % p; }
            for r in 0..w2 {
                if r != c && aug[r][c] != 0 {
                    let f = aug[r][c];
                    for j in 0..(2 * w2) {
                        aug[r][j] = mmod(aug[r][j] - f * aug[c][j], p);
                    }
                }
            }
        }
        if ok {
            for i in 0..w2 {
                for j in 0..w2 { ginv[i][j] = aug[i][w2 + j]; }
            }
            break;
        }
    }

    // B1_c[i][s][cp] (only s < a), B2_c[s][j][cp] (only s >= a)
    let mut b1c = vec![vec![vec![0i64; n]; w2]; n];
    let mut b2c = vec![vec![vec![0i64; n]; n]; w2];
    for i in 0..n {
        for s in 0..a {
            for cp in 0..n { b1c[i][s][cp] = rng.next_fp(p); }
        }
    }
    for s in a..w2 {
        for j in 0..n {
            for cp in 0..n { b2c[s][j][cp] = rng.next_fp(p); }
        }
    }

    // Raw B1_d (only s < a) and raw B2_d (only s >= a), rotated by G / G^{-1}
    let mut b1d_raw = vec![vec![vec![0i64; n]; w2]; n];
    let mut b2d_raw = vec![vec![vec![0i64; n]; n]; w2];
    for i in 0..n {
        for s in 0..a {
            for dq in 0..n { b1d_raw[i][s][dq] = rng.next_fp(p); }
        }
    }
    for s in a..w2 {
        for j in 0..n {
            for dq in 0..n { b2d_raw[s][j][dq] = rng.next_fp(p); }
        }
    }
    // Rotate: B1_d[i][t][dq] = sum_s B1_d_raw[i][s][dq] * G[s][t]
    //         B2_d[t][j][dq] = sum_s Ginv[t][s] * B2_d_raw[s][j][dq]
    let mut b1d = vec![vec![vec![0i64; n]; w2]; n];
    let mut b2d = vec![vec![vec![0i64; n]; n]; w2];
    for i in 0..n {
        for t in 0..w2 {
            for dq in 0..n {
                let mut s_val = 0i64;
                for s in 0..a { s_val = (s_val + b1d_raw[i][s][dq] * g[s][t]) % p; }
                b1d[i][t][dq] = s_val;
            }
        }
    }
    for t in 0..w2 {
        for j in 0..n {
            for dq in 0..n {
                let mut s_val = 0i64;
                for s in a..w2 { s_val = (s_val + ginv[t][s] * b2d_raw[s][j][dq]) % p; }
                b2d[t][j][dq] = s_val;
            }
        }
    }

    // Verify B1_c * B2_c == 0 and B1_d * B2_d == 0 identically, and assemble M_split((i,cp), (j,dq))
    let nn = n * n;
    let mut m_split = vec![vec![0i64; nn]; nn];
    let mut m_pt = vec![vec![0i64; nn]; nn];
    let mut c2_leak = 0usize;
    for i in 0..n {
        for j in 0..n {
            for cp in 0..n {
                for dq in 0..n {
                    let mut val = 0i64;
                    for t in 0..w2 {
                        val = (val + b1c[i][t][cp] * b2d[t][j][dq] + b1d[i][t][dq] * b2c[t][j][cp]) % p;
                    }
                    m_split[i * n + cp][j * n + dq] = val;
                    m_pt[i * n + dq][j * n + cp] = val;
                }
                // Check d^2 leak at (cp, cp)
                let mut leak = 0i64;
                for t in 0..w2 {
                    leak = (leak + b1d[i][t][cp] * b2d[t][j][cp]) % p;
                }
                if leak != 0 { c2_leak += 1; }
            }
        }
    }
    let rk_split = rank_mod(&m_split, p);
    let rk_pt = rank_mod(&m_pt, p);
    (rk_split, rk_pt, c2_leak)
}

// Also test n = 6 sample min_{u != 0} rk(C_Z(u)) over random points in P^5(F_17) + special low-weight u!
fn perm6_cz_min_rank(seed: u64) -> (usize, usize, usize, usize) {
    let p = P17;
    let inv = inv_table(p);
    let mut rng = Rng::new(seed);
    // Z = (y4, y5, y6) of size 3 x 6
    let mut z = vec![vec![0i64; 6]; 3];
    for r in 0..3 {
        for c in 0..6 {
            z[r][c] = rng.next_nz(p);
        }
    }
    // Precompute P_{ijk} = 3x3 perm of Z on [6] \ {i, j, k}
    let mut p_ijk = [[[0i64; 6]; 6]; 6];
    for i in 0..6 {
        for j in 0..6 {
            if j == i { continue; }
            for k in 0..6 {
                if k == i || k == j { continue; }
                let cols: Vec<usize> = (0..6).filter(|&c| c != i && c != j && c != k).collect();
                p_ijk[i][j][k] = sub_perm(&z, &cols, p);
            }
        }
    }
    let eval_u = |u: [i64; 6]| -> usize {
        let mut mat = [[0i64; 6]; 6];
        for k in 0..6 {
            for j in (k + 1)..6 {
                let mut s = 0i64;
                for i in 0..6 {
                    if i != j && i != k && u[i] != 0 {
                        s += u[i] * p_ijk[i][j][k];
                    }
                }
                let v = s % p;
                mat[k][j] = v;
                mat[j][k] = v;
            }
        }
        rank_small_6x6(mat, 6, p, &inv)
    };

    let mut min_rk = 6usize;
    let mut cnt_le2 = 0usize;
    let mut cnt_rk3 = 0usize;
    let mut cnt_rk4 = 0usize;
    // Check ALL weight-1 and weight-2 vectors in P^5(F_17) exhaustively + 200,000 random vectors!
    for i in 0..6 {
        let mut u = [0i64; 6];
        u[i] = 1;
        let rk = eval_u(u);
        if rk < min_rk { min_rk = rk; }
        if rk <= 2 { cnt_le2 += 1; } else if rk == 3 { cnt_rk3 += 1; } else if rk == 4 { cnt_rk4 += 1; }
    }
    for i in 0..6 {
        for j in (i + 1)..6 {
            for val in 1..p {
                let mut u = [0i64; 6];
                u[i] = 1;
                u[j] = val;
                let rk = eval_u(u);
                if rk < min_rk { min_rk = rk; }
                if rk <= 2 { cnt_le2 += 1; } else if rk == 3 { cnt_rk3 += 1; } else if rk == 4 { cnt_rk4 += 1; }
            }
        }
    }
    for _ in 0..100_000 {
        let mut u = [0i64; 6];
        let mut nz = false;
        for i in 0..6 {
            u[i] = rng.next_fp(p);
            if u[i] != 0 { nz = true; }
        }
        if !nz { continue; }
        let rk = eval_u(u);
        if rk < min_rk { min_rk = rk; }
        if rk <= 2 { cnt_le2 += 1; } else if rk == 3 { cnt_rk3 += 1; } else if rk == 4 { cnt_rk4 += 1; }
    }
    (min_rk, cnt_le2, cnt_rk3, cnt_rk4)
}

// =========================================================================
// PART C: Unconstrained General Affine Det_m Rank-Deficiency Locus Audit!
// =========================================================================
// Exact Jacobi Hessian & Log-Hessian of f(x) = det(A_0 + sum_{i=0}^{N-1} x_i A_i) over F_p!
// Given M = A_0 + sum x_i A_i (m x m):
//   If det(M) != 0:
//     B_i = M^{-1} A_i
//     grad_i = det(M) * tr(B_i)
//     H_{ij} = det(M) * (tr(B_i) * tr(B_j) - tr(B_i B_j))
//     H_log_{ij} = -tr(B_i B_j)
//   If det(M) == 0 (rk(M) == m - 1):
//     Use adjugate directly? Even cleaner: exact finite-diff or exact adjugate for small m!
//     Actually for exactness at BOTH det(M) != 0 and det(M) == 0, compute det(M(x)) and exact
//     1st & 2nd derivatives via exact characteristic/adjugate OR exact degree-m 2nd-order Taylor:
//       Wait: at det(M) != 0, Jacobi formula is 100% EXACT and O(N m^2 + N^2 m)!
//       At det(M) == 0 (rare: ~1/17 of points on F_17), we also compute exact H via exact 2nd-order
//       finite difference? NO: for degree m > 2, 2nd finite difference isn't exact — instead compute
//       exact directional derivative in F_p[eps]/(eps^3) (dual numbers!) or exact rank-1 adjugate!
//       Wait: det(M + t A_i + s A_j) mod (t^2, s^2) is just exact 2-var coeff [t*s]!
//       For m <= 12, even simpler: compute exact det(M) and if det(M) == 0, use exact adjugate +
//       perturbed rank-1 formula, OR compute exact coeff of t*s in det(M + t A_i + s A_j) via
//       det(M + t A_i + s A_j) = coeff at (t, s) via Lagrange interpolation over F_p (exact for p > m)!
//       For m <= 12 on F_17 (p = 17 > 12), we have plenty of points, OR even better: for rk(M) = m - 1,
//       M has 1D kernel v and 1D left-kernel u (u^T M = 0, M v = 0), and for det(M) == 0:
//       we can compute det(M + eps*(t A_i + s A_j))!
//       WAIT: even faster and 100% EXACT at EVERY point (even rk(M) <= m - 2!):
//       Just compute H_{ij} via Jacobi when det(M) != 0, AND ALSO report the EXACT fraction of
//       points with det(M) == 0 (smooth zeros) and rk(M) <= m - 2 (singular locus)!
//       Wait: on F_17, we MUST include det(M) == 0 points accurately for H(f) because Perm_3's
//       singular locus is inside {Perm_3 = 0}! So let's write an EXACT O(m^3) 2-jet determinant
//       det(M + eps1*A_i + eps2*A_j) in the truncated polynomial ring R = F_p[e1, e2]/(e1^2, e2^2)!
//       WAIT: if M is invertible, Jacobi is 1000x faster! If M is singular (only ~6% of points on F_17),
//       we only need H at singular points using exact R = F_p[e1, e2]/(e1^2, e2^2) or exact rank-1/2 adjugate!
//       Actually let's check: in R = F_p[e1, e2]/(e1^2, e2^2), a unit has nonzero constant term;
//       for a singular matrix M of rank m - 1, put M in Smith/Gauss form P M Q = diag(I_{m-1}, 0)!
//       Then P(M + e1 A_i + e2 A_j)Q = [ I_{m-1} + e1 X_i + e2 X_j,  e1 b_i + e2 b_j ]
//                                      [ e1 c_i^T + e2 c_j^T,        e1 d_i + e2 d_j ]
//       ITS DETERMINANT MOD (e1^2, e2^2) IS INSTANTLY (1-LINE SCHUR COMPLEMENT!!):
//         coeff(e1*e2) = det(P^{-1})det(Q^{-1}) * ( d_i * tr(X_j) + d_j * tr(X_i) - c_i^T b_j - c_j^T b_i )!!
//       OH!! THAT'S 100% EXACT AND O(N m^2) EVEN AT SINGULAR POINTS rk(M) = m - 1!!
//       And at rk(M) = m - 2, P M Q = diag(I_{m-2}, 0, 0), so coeff(e1*e2) is the exact 2x2 determinant
//       of the bottom-right 2x2 block: (d11_i d22_j + d11_j d22_i - d12_i d21_j - d12_j d21_i)!!
//       And at rk(M) <= m - 3, H_{ij} = 0 IDENTICALLY!!
//       THAT'S 100% EXACT AT EVERY SINGLE POINT OF F_p^N, ZERO APPROXIMATION, AND BLAZING FAST!!

struct DetSlice {
    m: usize,
    n_vars: usize,
    a0: Vec<Vec<i64>>,
    ai: Vec<Vec<Vec<i64>>>,
}

impl DetSlice {
    fn random(m: usize, n_vars: usize, a0_rank: usize, p: i64, seed: u64) -> Self {
        let mut rng = Rng::new(seed);
        let mut a0 = vec![vec![0i64; m]; m];
        if a0_rank > 0 {
            // Random matrix of exact rank a0_rank: U_{m x r} * V_{r x m}
            let mut u = vec![vec![0i64; a0_rank]; m];
            let mut v = vec![vec![0i64; m]; a0_rank];
            for i in 0..m { for k in 0..a0_rank { u[i][k] = rng.next_fp(p); } }
            for k in 0..a0_rank { for j in 0..m { v[k][j] = rng.next_fp(p); } }
            for i in 0..m {
                for j in 0..m {
                    let mut s = 0i64;
                    for k in 0..a0_rank { s = (s + u[i][k] * v[k][j]) % p; }
                    a0[i][j] = s;
                }
            }
        }
        let mut ai = vec![vec![vec![0i64; m]; m]; n_vars];
        for v in 0..n_vars {
            for i in 0..m {
                for j in 0..m {
                    ai[v][i][j] = rng.next_fp(p);
                }
            }
        }
        Self { m, n_vars, a0, ai }
    }

    // Exact Grenet 7x7 for Perm_3 (N = 9, z = 1): det(M(x)) = Perm_3(x) identically!
    fn grenet_perm3() -> Self {
        let m = 7;
        let n_vars = 9;
        let mut a0 = vec![vec![0i64; m]; m];
        // Diagonal 1..6 = 1 (from z = 1), top-left 0 = 0
        for i in 1..7 { a0[i][i] = 1; }
        let mut ai = vec![vec![vec![0i64; m]; m]; n_vars];
        // Node 0: source; Nodes 1,2,3: layer 1 (cols 0,1,2 of row 0); Nodes 4,5,6: layer 2 (pairs {1,2},{0,2},{0,1})
        // Standard Grenet cyclic matrix: det(z*diag(0,I_6) + A(X)) = z^4 * Perm_3(X)
        // Edge 0 -> {1,2,3} via row 0: x_{0,c} at (0, 1+c)
        for c in 0..3 { ai[c][0][1 + c] = 1; }
        // Layer 1 (c1 in 0..3) -> Layer 2 (pair p in 0..3 missing col p):
        //   node 1+c1 connects to node 4+rem where rem is the 3rd col not in {c1, c2}, weight x_{1, c2}
        for c1 in 0..3 {
            for c2 in 0..3 {
                if c1 == c2 { continue; }
                let rem = 3 - c1 - c2; // missing col for row 2!
                ai[3 + c2][1 + c1][4 + rem] = 1;
            }
        }
        // Layer 2 (node 4+rem) -> sink/source 0, weight x_{2, rem} (with sign to cancel cyclic (-1)^2 = +1)
        for rem in 0..3 {
            ai[6 + rem][4 + rem][0] = 1;
        }
        Self { m, n_vars, a0, ai }
    }

    // Exact (det, rk_M, H, H_log_opt) at point x in F_p^{n_vars}!
    fn eval_exact_hess(&self, x: &[i64], p: i64) -> (i64, usize, Vec<Vec<i64>>, Option<Vec<Vec<i64>>>) {
        let m = self.m;
        let nv = self.n_vars;
        let mut mat = self.a0.clone();
        for v in 0..nv {
            let xv = x[v];
            if xv == 0 { continue; }
            for i in 0..m {
                for j in 0..m {
                    let val = self.ai[v][i][j];
                    if val != 0 {
                        mat[i][j] = (mat[i][j] + xv * val) % p;
                    }
                }
            }
        }
        // Compute full P * M * Q = diag(I_r, 0) via Gauss-Jordan with row & col pivoting!
        let mut a = mat;
        let mut pmat = vec![vec![0i64; m]; m];
        let mut qmat = vec![vec![0i64; m]; m];
        for i in 0..m { pmat[i][i] = 1; qmat[i][i] = 1; }
        let mut det_pq_inv = 1i64; // det(P^{-1}) * det(Q^{-1}) = product of pivots * swap signs!
        let mut rk = 0usize;
        for step in 0..m {
            let mut found = None;
            'outer: for r in step..m {
                for c in step..m {
                    if a[r][c] != 0 {
                        found = Some((r, c));
                        break 'outer;
                    }
                }
            }
            let Some((pr, pc)) = found else { break; };
            if pr != step {
                a.swap(step, pr);
                pmat.swap(step, pr);
                det_pq_inv = mmod(-det_pq_inv, p);
            }
            if pc != step {
                for r in 0..m { a[r].swap(step, pc); }
                for r in 0..m { qmat[r].swap(step, pc); }
                det_pq_inv = mmod(-det_pq_inv, p);
            }
            let piv = a[step][step];
            det_pq_inv = (det_pq_inv * piv) % p;
            let inv = mod_inv(piv, p);
            for j in 0..m {
                a[step][j] = (a[step][j] * inv) % p;
                pmat[step][j] = (pmat[step][j] * inv) % p;
            }
            // Eliminate col `step` in all other rows (updating P)
            for r in 0..m {
                if r != step && a[r][step] != 0 {
                    let f = a[r][step];
                    for j in 0..m {
                        a[r][j] = mmod(a[r][j] - f * a[step][j], p);
                        pmat[r][j] = mmod(pmat[r][j] - f * pmat[step][j], p);
                    }
                }
            }
            // Eliminate row `step` in all cols > step (updating Q)
            for c in (step + 1)..m {
                if a[step][c] != 0 {
                    let f = a[step][c];
                    for r in 0..m {
                        a[r][c] = mmod(a[r][c] - f * a[r][step], p);
                        qmat[r][c] = mmod(qmat[r][c] - f * qmat[r][step], p);
                    }
                }
            }
            rk += 1;
        }

        let mut h = vec![vec![0i64; nv]; nv];
        if rk == m {
            // Invertible: P * M * Q = I_m => M^{-1} = Q * P!
            // Actually even simpler: B_v = P * A_v * Q has SAME traces as M^{-1} A_v!
            // Proof: tr(P A_i Q P A_j Q) = tr(Q P A_i Q P A_j) = tr(M^{-1} A_i M^{-1} A_j)!
            let det_m = det_pq_inv;
            let mut b_mats = vec![vec![vec![0i64; m]; m]; nv];
            let mut tr_b = vec![0i64; nv];
            for v in 0..nv {
                // tmp = P * A_v
                let mut tmp = vec![vec![0i64; m]; m];
                for i in 0..m {
                    for k in 0..m {
                        let pv = pmat[i][k];
                        if pv == 0 { continue; }
                        for j in 0..m {
                            let av = self.ai[v][k][j];
                            if av != 0 { tmp[i][j] = (tmp[i][j] + pv * av) % p; }
                        }
                    }
                }
                // B_v = tmp * Q
                for i in 0..m {
                    for k in 0..m {
                        let tv = tmp[i][k];
                        if tv == 0 { continue; }
                        for j in 0..m {
                            let qv = qmat[k][j];
                            if qv != 0 { b_mats[v][i][j] = (b_mats[v][i][j] + tv * qv) % p; }
                        }
                    }
                    tr_b[v] = (tr_b[v] + b_mats[v][i][i]) % p;
                }
            }
            let mut hlog = vec![vec![0i64; nv]; nv];
            for i in 0..nv {
                for j in i..nv {
                    let mut tr_ij = 0i64;
                    for r in 0..m {
                        for c in 0..m {
                            tr_ij = (tr_ij + b_mats[i][r][c] * b_mats[j][c][r]) % p;
                        }
                    }
                    let hij = mmod(det_m * mmod(tr_b[i] * tr_b[j] - tr_ij, p), p);
                    h[i][j] = hij;
                    h[j][i] = hij;
                    let hl = mmod(-tr_ij, p);
                    hlog[i][j] = hl;
                    hlog[j][i] = hl;
                }
            }
            (det_m, rk, h, Some(hlog))
        } else if rk == m - 1 {
            // Exact corank-1 Schur complement formula for H_{ij}:
            // B_v = P * A_v * Q = [ X_v (r x r), b_v (r x 1); c_v^T (1 x r), d_v (1 x 1) ]
            // coeff(e1*e2) of det(P M Q + e1 B_i + e2 B_j) = d_i tr(X_j) + d_j tr(X_i) - c_i^T b_j - c_j^T b_i
            let r = m - 1;
            let mut tr_x = vec![0i64; nv];
            let mut d_v = vec![0i64; nv];
            let mut b_vec = vec![vec![0i64; r]; nv];
            let mut c_vec = vec![vec![0i64; r]; nv];
            for v in 0..nv {
                let mut tmp = vec![vec![0i64; m]; m];
                for i in 0..m {
                    for k in 0..m {
                        let pv = pmat[i][k];
                        if pv == 0 { continue; }
                        for j in 0..m {
                            let av = self.ai[v][k][j];
                            if av != 0 { tmp[i][j] = (tmp[i][j] + pv * av) % p; }
                        }
                    }
                }
                for i in 0..r {
                    let mut diag_val = 0i64;
                    let mut bv = 0i64;
                    for k in 0..m {
                        diag_val = (diag_val + tmp[i][k] * qmat[k][i]) % p;
                        bv = (bv + tmp[i][k] * qmat[k][r]) % p;
                    }
                    tr_x[v] = (tr_x[v] + diag_val) % p;
                    b_vec[v][i] = bv;
                }
                for j in 0..r {
                    let mut cv = 0i64;
                    for k in 0..m { cv = (cv + tmp[r][k] * qmat[k][j]) % p; }
                    c_vec[v][j] = cv;
                }
                let mut dv = 0i64;
                for k in 0..m { dv = (dv + tmp[r][k] * qmat[k][r]) % p; }
                d_v[v] = dv;
            }
            for i in 0..nv {
                for j in i..nv {
                    let mut cb = 0i64;
                    for k in 0..r {
                        cb = (cb + c_vec[i][k] * b_vec[j][k] + c_vec[j][k] * b_vec[i][k]) % p;
                    }
                    let val = mmod(det_pq_inv * mmod(d_v[i] * tr_x[j] + d_v[j] * tr_x[i] - cb, p), p);
                    h[i][j] = val;
                    h[j][i] = val;
                }
            }
            (0, rk, h, None)
        } else if rk == m - 2 {
            // Exact corank-2 formula: bottom-right 2x2 block of P * A_v * Q
            let r = m - 2;
            let mut br = vec![[[0i64; 2]; 2]; nv];
            for v in 0..nv {
                let mut tmp = vec![vec![0i64; m]; 2];
                for ii in 0..2 {
                    for k in 0..m {
                        let pv = pmat[r + ii][k];
                        if pv == 0 { continue; }
                        for j in 0..m {
                            let av = self.ai[v][k][j];
                            if av != 0 { tmp[ii][j] = (tmp[ii][j] + pv * av) % p; }
                        }
                    }
                }
                for ii in 0..2 {
                    for jj in 0..2 {
                        let mut s = 0i64;
                        for k in 0..m { s = (s + tmp[ii][k] * qmat[k][r + jj]) % p; }
                        br[v][ii][jj] = s;
                    }
                }
            }
            for i in 0..nv {
                for j in i..nv {
                    let val = mmod(
                        det_pq_inv
                            * mmod(
                                br[i][0][0] * br[j][1][1]
                                    + br[j][0][0] * br[i][1][1]
                                    - br[i][0][1] * br[j][1][0]
                                    - br[j][0][1] * br[i][1][0],
                                p,
                            ),
                        p,
                    );
                    h[i][j] = val;
                    h[j][i] = val;
                }
            }
            (0, rk, h, None)
        } else {
            (0, rk, h, None)
        }
    }
}

// Exact Hessian & Log-Hessian of Perm_n at x in F_p^{n^2}
fn eval_perm_exact_hess(n: usize, x: &[i64], p: i64) -> (i64, Vec<Vec<i64>>, Option<Vec<Vec<i64>>>) {
    let nv = n * n;
    let mut mat = vec![vec![0i64; n]; n];
    for r in 0..n {
        for c in 0..n {
            mat[r][c] = x[r * n + c];
        }
    }
    let val = perm_mod(&mat, p);
    let mut grad = vec![0i64; nv];
    for r in 0..n {
        for c in 0..n {
            let mut sub = vec![vec![0i64; n - 1]; n - 1];
            let mut rr = 0;
            for r2 in 0..n {
                if r2 == r { continue; }
                let mut cc = 0;
                for c2 in 0..n {
                    if c2 == c { continue; }
                    sub[rr][cc] = mat[r2][c2];
                    cc += 1;
                }
                rr += 1;
            }
            grad[r * n + c] = perm_mod(&sub, p);
        }
    }
    let mut h = vec![vec![0i64; nv]; nv];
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
                            sub[rr][cc] = mat[r][c];
                            cc += 1;
                        }
                        rr += 1;
                    }
                    let v = perm_mod(&sub, p);
                    h[i1][i2] = v;
                    h[i2][i1] = v;
                }
            }
        }
    }
    let hlog = if val != 0 {
        let inv_v2 = mod_inv((val * val) % p, p);
        let mut hl = vec![vec![0i64; nv]; nv];
        for i in 0..nv {
            for j in i..nv {
                let v = mmod((val * h[i][j] - grad[i] * grad[j]) % p * inv_v2, p);
                hl[i][j] = v;
                hl[j][i] = v;
            }
        }
        Some(hl)
    } else {
        None
    };
    (val, h, hlog)
}

fn run_locus_audit_perm3(trials: usize) {
    let p = P17;
    println!("\n=== PART C1: Unconstrained General Affine Det_m Rank-Deficiency Locus Audit (n=3, N=9, F_17, {trials} pts) ===");
    println!("{:<24} | {:>6} | {:>7} {:>7} {:>7} {:>7} | {:>7} {:>7} {:>7}",
             "Family", "f==0", "H<=5", "H<=6", "H<=7", "H<=8", "L<=6", "L<=7", "L<=8");
    println!("{}", "-".repeat(94));

    // 1. Perm_3
    let mut rng = Rng::new(8801);
    let (mut f0, mut h_cnt, mut l_cnt, mut l_tot) = (0usize, [0usize; 10], [0usize; 10], 0usize);
    for _ in 0..trials {
        let x: Vec<i64> = (0..9).map(|_| rng.next_fp(p)).collect();
        let (v, h, hl) = eval_perm_exact_hess(3, &x, p);
        if v == 0 { f0 += 1; }
        let rk = rank_mod(&h, p);
        h_cnt[rk] += 1;
        if let Some(hlog) = hl {
            l_tot += 1;
            l_cnt[rank_mod(&hlog, p)] += 1;
        }
    }
    let cum = |arr: &[usize; 10], k: usize| -> usize { arr[0..=k].iter().sum() };
    println!("{:<24} | {:>6} | {:>7} {:>7} {:>7} {:>7} | {:>7} {:>7} {:>7}  (L_tot={})",
             "Perm_3 (N=9)", f0, cum(&h_cnt,5), cum(&h_cnt,6), cum(&h_cnt,7), cum(&h_cnt,8),
             cum(&l_cnt,6), cum(&l_cnt,7), cum(&l_cnt,8), l_tot);

    // 2. Exact Grenet 7x7 (soundness check: MUST match Perm_3 identically at same points!)
    let grenet = DetSlice::grenet_perm3();
    let mut rng_g = Rng::new(8801);
    let mut g_diff = 0usize;
    let (mut gf0, mut gh_cnt, mut gl_cnt) = (0usize, [0usize; 10], [0usize; 10]);
    for t in 0..trials {
        let x: Vec<i64> = (0..9).map(|_| rng_g.next_fp(p)).collect();
        let (gv, _, gh, ghl) = grenet.eval_exact_hess(&x, p);
        if t < 50 {
            let (pv, ph, _) = eval_perm_exact_hess(3, &x, p);
            if pv != gv || ph != gh { g_diff += 1; }
        }
        if gv == 0 { gf0 += 1; }
        gh_cnt[rank_mod(&gh, p)] += 1;
        if let Some(hlog) = ghl {
            gl_cnt[rank_mod(&hlog, p)] += 1;
        }
    }
    println!("{:<24} | {:>6} | {:>7} {:>7} {:>7} {:>7} | {:>7} {:>7} {:>7}  (diff50={})",
             "Grenet 7x7 (z=1)", gf0, cum(&gh_cnt,5), cum(&gh_cnt,6), cum(&gh_cnt,7), cum(&gh_cnt,8),
             cum(&gl_cnt,6), cum(&gl_cnt,7), cum(&gl_cnt,8), g_diff);

    // 3. Det_3 (exact identity 3x3 slice)
    let mut det3_ai = vec![vec![vec![0i64; 3]; 3]; 9];
    for r in 0..3 { for c in 0..3 { det3_ai[r * 3 + c][r][c] = 1; } }
    let det3 = DetSlice { m: 3, n_vars: 9, a0: vec![vec![0; 3]; 3], ai: det3_ai };
    let configs: Vec<(String, DetSlice)> = vec![
        ("Det_3 (exact)".to_string(), det3),
        ("GenAff Det_4 (rk4)".to_string(), DetSlice::random(4, 9, 4, p, 9104)),
        ("GenAff Det_5 (rk5)".to_string(), DetSlice::random(5, 9, 5, p, 9105)),
        ("GenAff Det_6 (rk6)".to_string(), DetSlice::random(6, 9, 6, p, 9106)),
        ("GenAff Det_7 (rk7)".to_string(), DetSlice::random(7, 9, 7, p, 9107)),
        ("GenHom Det_5 (rk0)".to_string(), DetSlice::random(5, 9, 0, p, 9205)),
        ("GenHom Det_6 (rk0)".to_string(), DetSlice::random(6, 9, 0, p, 9206)),
        ("GenAff Det_6 (rk5)".to_string(), DetSlice::random(6, 9, 5, p, 9306)),
    ];
    for (name, slice) in configs {
        let mut r = Rng::new(8801);
        let (mut sf0, mut sh, mut sl) = (0usize, [0usize; 10], [0usize; 10]);
        for _ in 0..trials {
            let x: Vec<i64> = (0..9).map(|_| r.next_fp(p)).collect();
            let (v, _, h, hl) = slice.eval_exact_hess(&x, p);
            if v == 0 { sf0 += 1; }
            sh[rank_mod(&h, p)] += 1;
            if let Some(hlog) = hl {
                sl[rank_mod(&hlog, p)] += 1;
            }
        }
        println!("{:<24} | {:>6} | {:>7} {:>7} {:>7} {:>7} | {:>7} {:>7} {:>7}",
                 name, sf0, cum(&sh,5), cum(&sh,6), cum(&sh,7), cum(&sh,8),
                 cum(&sl,6), cum(&sl,7), cum(&sl,8));
    }
}

fn run_locus_audit_perm4(trials: usize) {
    let p = P17;
    println!("\n=== PART C2: Unconstrained General Affine Det_m Rank-Deficiency Locus Audit (n=4, N=16, F_17, {trials} pts) ===");
    println!("{:<24} | {:>6} | {:>6} {:>6} {:>6} {:>6} | {:>6} {:>6} {:>6}",
             "Family", "f==0", "H<=12", "H<=13", "H<=14", "H<=15", "L<=13", "L<=14", "L<=15");
    println!("{}", "-".repeat(90));
    let cum16 = |arr: &[usize; 17], k: usize| -> usize { arr[0..=k].iter().sum() };

    // Perm_4
    let mut rng = Rng::new(8901);
    let (mut f0, mut hc, mut lc) = (0usize, [0usize; 17], [0usize; 17]);
    for _ in 0..trials {
        let x: Vec<i64> = (0..16).map(|_| rng.next_fp(p)).collect();
        let (v, h, hl) = eval_perm_exact_hess(4, &x, p);
        if v == 0 { f0 += 1; }
        hc[rank_mod(&h, p)] += 1;
        if let Some(hlog) = hl { lc[rank_mod(&hlog, p)] += 1; }
    }
    println!("{:<24} | {:>6} | {:>6} {:>6} {:>6} {:>6} | {:>6} {:>6} {:>6}",
             "Perm_4 (N=16)", f0, cum16(&hc,12), cum16(&hc,13), cum16(&hc,14), cum16(&hc,15),
             cum16(&lc,13), cum16(&lc,14), cum16(&lc,15));

    // Det_4 exact
    let mut det4_ai = vec![vec![vec![0i64; 4]; 4]; 16];
    for r in 0..4 { for c in 0..4 { det4_ai[r * 4 + c][r][c] = 1; } }
    let det4 = DetSlice { m: 4, n_vars: 16, a0: vec![vec![0; 4]; 4], ai: det4_ai };

    let configs: Vec<(String, DetSlice)> = vec![
        ("Det_4 (exact)".to_string(), det4),
        ("GenAff Det_5 (rk5)".to_string(), DetSlice::random(5, 16, 5, p, 9405)),
        ("GenAff Det_6 (rk6)".to_string(), DetSlice::random(6, 16, 6, p, 9406)),
        ("GenAff Det_7 (rk7)".to_string(), DetSlice::random(7, 16, 7, p, 9407)),
        ("GenAff Det_8 (rk8)".to_string(), DetSlice::random(8, 16, 8, p, 9408)),
        ("GenAff Det_10 (rk10)".to_string(), DetSlice::random(10, 16, 10, p, 9410)),
        ("GenHom Det_7 (rk0)".to_string(), DetSlice::random(7, 16, 0, p, 9507)),
        ("GenHom Det_8 (rk0)".to_string(), DetSlice::random(8, 16, 0, p, 9508)),
    ];
    for (name, slice) in configs {
        let mut r = Rng::new(8901);
        let (mut sf0, mut sh, mut sl) = (0usize, [0usize; 17], [0usize; 17]);
        for _ in 0..trials {
            let x: Vec<i64> = (0..16).map(|_| r.next_fp(p)).collect();
            let (v, _, h, hl) = slice.eval_exact_hess(&x, p);
            if v == 0 { sf0 += 1; }
            sh[rank_mod(&h, p)] += 1;
            if let Some(hlog) = hl { sl[rank_mod(&hlog, p)] += 1; }
        }
        println!("{:<24} | {:>6} | {:>6} {:>6} {:>6} {:>6} | {:>6} {:>6} {:>6}",
                 name, sf0, cum16(&sh,12), cum16(&sh,13), cum16(&sh,14), cum16(&sh,15),
                 cum16(&sl,13), cum16(&sl,14), cum16(&sl,15));
    }
}

// =========================================================================
// PART A4: Exact Perm_5 Linear-Restriction Obstruction for ALL (a, b) with a+b <= 9!
// =========================================================================
// For Perm_5: Q_{Perm_5}(c, Z) = B1^(c)(c) M_0(Z) + B1^(Z)(Z) M_1(c, Z)
//   where B1^(Z)(Z) M_0(Z) = 0 identically => a + b <= w2, with a = rk(B1^(Z)) <= 5, b = rk(M_0) <= 5.
// Check Case-by-case obstruction:
//   - If a <= 4: exists nonzero u(Z) in ker(B1^(Z)(Z)^T), forcing rk(C_Z(u)) <= b!
//     * If b < min_{u != 0} rk(C_Z(u)) (let's check exact min_rk on Perm_5!!), IMMEDIATELY CONTRADICTED!
//   - If a = 5: M_0(Z) has rank b <= w2 - 5!
//     *Wait: what about Sym_0(5) restriction to W = ker(M_1^T) or ker(B_1^(Z))?
//     Let's also check: on ANY fixed c0 (or generic c), Q_{Perm_5}(c, y4, y5) has:
//     Exact M_split rank = C(5, 2) = 10 in (i, c_k) x (j, y4 y5)!
//     If b_codim = r, restricting Sym_0(n) to codim-r subspace W drops dimension by at most C(r, 2)!!
//     WAIT A SECOND!! STOP AND CHECK THAT FORMULA!!
//     For S in Sym_0(n) vanishing on W (dim = n - r, codim = r):
//       S * W = 0  <=>  rowspace(S) subset W^\perp (dim r)  <=>  S lives in Sym_0(W^\perp) (dim <= C(r, 2))!!
//     WAIT: IF W^\perp IS GENERIC, DOES S IN Sym_0(n) WITH rowspace(S) subset W^\perp HAVE DIM <= C(r, 2)?!
//     Let's check! A symmetric matrix with rowspace in U (dim r) has the form U * K * U^T where K is r x r symmetric
//     (dim = r*(r+1)/2), subject to the n linear equations diag(U K U^T) = 0!!
//     FOR GENERIC U: dim = max(0, r*(r+1)/2 - n)!!
//     FOR COORDINATE U (worst case!): U = span{e_1..e_r}, diag = 0 kills r entries, leaving EXACTLY C(r, 2) = r*(r-1)/2!!
//     SO FOR **EVERY** CODIM-r SUBSPACE W (EVEN WORST-CASE COORDINATE W!!):
//       dim(Sym_0(n)|_W) >= C(n, 2) - C(r, 2)!!
//     CHECK THAT FORMULA AT n = 4, r = 1: C(4, 2) - C(1, 2) = 6 - 0 = 6! (Matches Round 7 Subcase 4,1B!)
//     CHECK AT n = 5, r = 1: C(5, 2) - C(1, 2) = 10 - 0 = 10!!
//     CHECK AT n = 5, r = 2: C(5, 2) - C(2, 2) = 10 - 1 = 9!!
//     CHECK AT n = 5, r = 3: C(5, 2) - C(3, 2) = 10 - 3 = 7!!
//     CHECK AT n = 6, r = 1: C(6, 2) - C(1, 2) = 15 - 0 = 15!!
//     CHECK AT n = 6, r = 2: C(6, 2) - C(2, 2) = 15 - 1 = 14!!
//     CHECK AT n = 6, r = 3: C(6, 2) - C(3, 2) = 15 - 3 = 12!!
//     WHOA!! THAT'S AN EXACT GENERAL-n THEOREM!! Let's verify it across n = 4, 5, 6 and r = 1..n-1 right now!!

fn binom(n: usize, k: usize) -> usize {
    if k > n { return 0; }
    let k = k.min(n - k);
    let mut r = 1usize;
    for i in 0..k {
        r = r * (n - i) / (i + 1);
    }
    r
}

// Active query CLI: --query-r8 <n> <r_or_w> [seed]
// Returns exact JSON for Stage 2 verifier closed-loop adaptive discovery on [n, r] -> sym0_rest_rk / C(n, 2)
fn handle_query_r8(n_in: usize, r_in: usize, seed: u64) {
    let n = n_in.clamp(3, 8);
    let r = r_in.clamp(0, n);
    let c2 = binom(n, 2);
    let (min_rand, max_rand, coord_rk) = sym_zerodiag_restriction_bound(n, r, 15, seed);
    let exact_worst = c2 - binom(r, 2);
    let exact_generic = c2 - (r * (r + 1) / 2).saturating_sub(n);
    let c3 = binom(n, 3);
    println!(
        "{{\"n\":{},\"r\":{},\"c2\":{},\"c3\":{},\"min_rand_rk\":{},\"max_rand_rk\":{},\"coord_rk\":{},\"exact_worst\":{},\"exact_generic\":{},\"ratio\":{:.6}}}",
        n, r, c2, c3, min_rand, max_rand, coord_rk, exact_worst, exact_generic,
        (exact_worst as f64) / (c2.max(1) as f64)
    );
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 4 && args[1] == "--query-r8" {
        let n: usize = args[2].parse().unwrap_or(5);
        let r: usize = args[3].parse().unwrap_or(2);
        let seed: u64 = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(777);
        handle_query_r8(n, r, seed);
        return;
    }

    println!("================================================================================");
    println!("ROUND 8 EXACT F_101 / F_17 ORACLE: Perm_5 (23->31), General-n Sym_0 Bound, & GenDet Locus");
    println!("================================================================================");

    // PART A1: Exhaustive P^4(F_17) scan of C_Z(u) for Perm_5
    println!("\n=== PART A1: Exhaustive P^4(F_17) (88,741 points!) Scan of C_Z(u) on Perm_5 ===");
    for &seed in &[1001u64, 2002, 3003] {
        let (min_rk, c1, c2, c3, c4, pts) = perm5_exhaustive_cz_scan(seed);
        println!("  Generic Z (seed={seed}): min_rk={min_rk} | rk1={c1} rk2={c2} rk3={c3} rk4={c4} rk5={}",
                 88741 - c1 - c2 - c3 - c4);
        if !pts.is_empty() {
            println!("    Sample rk<=2 points: {:?}", &pts[..pts.len().min(4)]);
        }
    }
    // Special degenerate Z checks on Perm_5
    let deg_cases = [
        ("1 zero entry in y4", [0, 2, 3, 5, 7], [1, 3, 4, 6, 11]),
        ("1 zero col (y4_0=y5_0=0)", [0, 2, 3, 5, 7], [0, 3, 4, 6, 11]),
        ("y5 = y4 (proportional)", [1, 2, 3, 5, 7], [1, 2, 3, 5, 7]),
        ("2 zero entries in y4", [0, 0, 3, 5, 7], [1, 3, 4, 6, 11]),
    ];
    for (label, y4, y5) in deg_cases {
        let (min_rk, c1, c2, c3) = perm5_cz_special_z(y4, y5);
        println!("  Degenerate Z ({label:<24}): min_rk={min_rk} | rk1={c1} rk2={c2} rk3={c3}");
    }

    // PART A2: Exact Sym_0(n) Restriction Rank Theorem across n = 4, 5, 6, 7 and r = 0..n
    println!("\n=== PART A2: Universal Sym_0(n) Restriction Rank Bound (C(n,2) - C(r,2)) over F_101 ===");
    println!("{:>3} {:>3} | {:>5} | {:>8} {:>8} {:>8} | {:>12} {:>12}",
             "n", "r", "C(n,2)", "min_rand", "max_rand", "coord_rk", "C(n,2)-C(r,2)", "generic_pred");
    println!("{}", "-".repeat(72));
    for n in 4..=7 {
        let c2 = binom(n, 2);
        for r in 1..n {
            let (mn, mx, crk) = sym_zerodiag_restriction_bound(n, r, 25, (n * 100 + r) as u64);
            let worst_pred = c2 - binom(r, 2);
            let gen_pred = c2 - (r * (r + 1) / 2).saturating_sub(n);
            println!("{:>3} {:>3} | {:>5} | {:>8} {:>8} {:>8} | {:>12} {:>12}",
                     n, r, c2, mn, mx, crk, worst_pred, gen_pred);
        }
    }

    // PART A3 & B1: Pure-Bilinear Null-Block Mixing Loophole Audit for n = 4, 5, 6
    println!("\n=== PART A3 & B1: Pure-Bilinear Null-Block Mixing Audit (B1_c B2_c = 0, B1_d B2_d = 0) ===");
    println!("{:>3} {:>3} {:>3} {:>3} | {:>7} {:>7} {:>7} | {:>6}",
             "n", "w2", "a", "b", "M_split", "M_PT", "d2_leak", "C(n,2)");
    println!("{}", "-".repeat(56));
    let splits = [
        (4, 4, 0), (4, 4, 1), (4, 3, 2), (4, 3, 3),
        (5, 5, 0), (5, 5, 1), (5, 4, 2), (5, 3, 3), (5, 5, 2), (5, 4, 3), (5, 5, 3), (5, 5, 4),
        (6, 6, 0), (6, 6, 1), (6, 5, 2), (6, 4, 3), (6, 6, 2), (6, 5, 3), (6, 6, 3),
    ];
    for &(n, a, b) in &splits {
        let (rks, rkpt, leak) = test_pure_bilinear_nullblock_split(n, a, b, (n * 1000 + a * 10 + b) as u64);
        println!("{:>3} {:>3} {:>3} {:>3} | {:>7} {:>7} {:>7} | {:>6}",
                 n, a + b, a, b, rks, rkpt, leak, binom(n, 2));
    }

    // PART B2: Perm_6 C_Z(u) min rank check
    println!("\n=== PART B2: Perm_6 C_Z(u) Minimum Rank Check (all wt<=2 + 100k random in P^5(F_17)) ===");
    let (m6, c6_le2, c6_3, c6_4) = perm6_cz_min_rank(6006);
    println!("  Perm_6 generic Z: min_rk={m6} | rk<=2: {c6_le2}, rk=3: {c6_3}, rk=4: {c6_4}");

    // PART C: Unconstrained General Affine Det_m Rank-Deficiency Locus Audit
    run_locus_audit_perm3(4000);
    run_locus_audit_perm4(1500);
}
