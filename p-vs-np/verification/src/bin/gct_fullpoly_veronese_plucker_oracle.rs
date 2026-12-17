// Round 2 Exact F_101 Oracle: Full-Poly Jacobi Hessian Veronese/Plucker + 3x3 Minors (Lambda^3)
// & High-Core Veronese (d=8,9) Assault on C3-ZeroRow, Corank-2, and General Full-Poly Det_m Slices!
// =================================================================================================
// PART A (ZERO JET TRUNCATION — Exact Full-Polynomial Hessians via Jacobi + Ryser):
//   - Perm_3 vs Det_3 (N=9)
//   - z^4 * Perm_3 vs exact Grenet 7x7 Det_7 (N=10, exact Hessian soundness check!)
//   - Homogeneous & Affine GenLin Det_m (N=10: m=4,5,6,7,8,10)
//   - Perm_4 vs Det_4 (N=16) and z^{m-4}*Perm_4 (N=17) vs Homog & Affine GenLin Det_m (m=4,5,6,7,8,10,12)
//   Computes exact (hess_rk, ver5/120, plk5/50, ver6/231, plk6/105, ver7/406, plk7/196, plk3_5/50, plk3_6/175)
//   to find the EXACT saturation threshold m*(n) vs Mignon-Ressayre (n^2/2)!
//
// PART B (Catching C3-ZeroRow & Corank-2 Past m >= 8 via Higher-Order & Higher-Core Nonlinear Invariants):
//   - Compares Perm_4 (N=16), Det_4 (N=16), Perm_5 (N=20), Det_5 (N=20) vs
//     C3-ZeroRow Det_m (m=5..12) and Corank-2 Det_m (m=5..12) + degenerate fixed-h2 slices!
//   - Computes:
//       * 3x3 Hessian-minor Plucker rank plk3_5 (max 50) & plk3_6 (max 175 = dim S_{(2,2,2)}(F^6))
//       * Cubic Veronese rank ver3_4 (max 220 = dim Sym^3(Sym^2(F^4)))
//       * High-core Quadratic Veronese ver8 (max 666), plk8 (max 336), ver9 (max 1035)
//       * Exact Unprojected Hessian-span dim I_2(H(W)) on degenerate fixed-h2 C3-ZeroRow & Corank-2!
//
// CLI active-query mode for Holiday /v2/unified/epistemic:
//   --query-r2 <m> <slice_rank_or_mode_param> [mode=fullpoly16|fullpoly10|zerorow|corank2] [seed=777]

use std::collections::HashMap;
use std::env;
use std::time::Instant;

const P: i64 = 101;

#[inline]
fn md(x: i64) -> i64 {
    let r = x % P;
    if r < 0 { r + P } else { r }
}

fn mod_pow(mut a: i64, mut e: i64) -> i64 {
    a = md(a);
    let mut r = 1i64;
    while e > 0 {
        if e & 1 == 1 { r = md(r * a); }
        a = md(a * a);
        e >>= 1;
    }
    r
}

#[inline]
fn inv(a: i64) -> i64 {
    debug_assert!(md(a) != 0);
    mod_pow(a, P - 2)
}

struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Self { Self(seed) }
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn f101(&mut self) -> i64 { (self.next_u64() % (P as u64)) as i64 }
    fn nz(&mut self) -> i64 { 1 + (self.next_u64() % ((P - 1) as u64)) as i64 }
}

// Fast F_101 Gaussian elimination rank using u32/i64 inner loop with delayed mod for speed!
fn rank_f101(mut mat: Vec<Vec<i64>>, ncols: usize) -> usize {
    let nrows = mat.len();
    let mut r = 0usize;
    for c in 0..ncols {
        if r >= nrows { break; }
        let mut piv = None;
        for i in r..nrows {
            if mat[i][c] != 0 { piv = Some(i); break; }
        }
        let Some(p_idx) = piv else { continue; };
        mat.swap(r, p_idx);
        let iv = inv(mat[r][c]);
        let piv_row_copy: Vec<i64> = {
            let row = &mut mat[r];
            for j in c..ncols { row[j] = md(row[j] * iv); }
            row[c..ncols].to_vec()
        };
        let len = ncols - c;
        for i in (r + 1)..nrows {
            let f = mat[i][c];
            if f != 0 {
                let row = &mut mat[i][c..ncols];
                for k in 0..len {
                    let pv = piv_row_copy[k];
                    if pv != 0 {
                        let v = row[k] - f * pv;
                        let rem = v % P;
                        row[k] = if rem < 0 { rem + P } else { rem };
                    }
                }
            }
        }
        r += 1;
    }
    r
}

fn mat_mul(a: &[Vec<i64>], b: &[Vec<i64>]) -> Vec<Vec<i64>> {
    let n = a.len();
    let k = b.len();
    let m = b[0].len();
    let mut out = vec![vec![0i64; m]; n];
    for i in 0..n {
        for t in 0..k {
            let ait = a[i][t];
            if ait == 0 { continue; }
            for j in 0..m { out[i][j] = md(out[i][j] + ait * b[t][j]); }
        }
    }
    out
}

fn mat_inv_f101(a: &[Vec<i64>]) -> Option<Vec<Vec<i64>>> {
    let n = a.len();
    let mut aug = vec![vec![0i64; 2 * n]; n];
    for i in 0..n {
        for j in 0..n { aug[i][j] = md(a[i][j]); }
        aug[i][n + i] = 1;
    }
    for c in 0..n {
        let mut piv = None;
        for i in c..n {
            if aug[i][c] != 0 { piv = Some(i); break; }
        }
        let p_idx = piv?;
        aug.swap(c, p_idx);
        let iv = inv(aug[c][c]);
        for j in c..(2 * n) { aug[c][j] = md(aug[c][j] * iv); }
        for i in 0..n {
            if i == c { continue; }
            let f = aug[i][c];
            if f != 0 {
                for j in c..(2 * n) {
                    aug[i][j] = md(aug[i][j] - f * aug[c][j]);
                }
            }
        }
    }
    let mut out = vec![vec![0i64; n]; n];
    for i in 0..n {
        for j in 0..n { out[i][j] = aug[i][n + j]; }
    }
    Some(out)
}

fn mat_det_f101(mut a: Vec<Vec<i64>>) -> i64 {
    let n = a.len();
    let mut det = 1i64;
    for c in 0..n {
        let mut piv = None;
        for i in c..n {
            if a[i][c] != 0 { piv = Some(i); break; }
        }
        let Some(p_idx) = piv else { return 0; };
        if p_idx != c {
            a.swap(c, p_idx);
            det = md(-det);
        }
        let pv = a[c][c];
        det = md(det * pv);
        let iv = inv(pv);
        for i in (c + 1)..n {
            let f = md(a[i][c] * iv);
            if f != 0 {
                for j in c..n { a[i][j] = md(a[i][j] - f * a[c][j]); }
            }
        }
    }
    det
}

#[inline]
fn det3_f101(b: &[Vec<i64>], r: [usize; 3], c: [usize; 3]) -> i64 {
    let m00 = md(b[r[1]][c[1]] * b[r[2]][c[2]] - b[r[1]][c[2]] * b[r[2]][c[1]]);
    let m01 = md(b[r[1]][c[0]] * b[r[2]][c[2]] - b[r[1]][c[2]] * b[r[2]][c[0]]);
    let m02 = md(b[r[1]][c[0]] * b[r[2]][c[1]] - b[r[1]][c[1]] * b[r[2]][c[0]]);
    md(b[r[0]][c[0]] * m00 - b[r[0]][c[1]] * m01 + b[r[0]][c[2]] * m02)
}

// =========================================================================
// PART A: EXACT FULL-POLYNOMIAL HESSIANS (ZERO JET TRUNCATION!)
// =========================================================================

fn perm_ryser(a: &[Vec<i64>]) -> i64 {
    let n = a.len();
    let mut total = 0i64;
    for mask in 1usize..(1usize << n) {
        let mut prod = 1i64;
        for i in 0..n {
            let mut s = 0i64;
            for j in 0..n {
                if (mask >> j) & 1 == 1 { s += a[i][j]; }
            }
            prod = md(prod * md(s));
        }
        let bits = mask.count_ones() as usize;
        if (n - bits) % 2 == 1 { total = md(total - prod); } else { total = md(total + prod); }
    }
    total
}

fn hessian_perm_n(x_flat: &[i64], n: usize) -> Vec<Vec<i64>> {
    let nv = n * n;
    let mut h = vec![vec![0i64; nv]; nv];
    let mut sub = vec![vec![0i64; n - 2]; n - 2];
    for r1 in 0..n {
        for c1 in 0..n {
            let idx1 = r1 * n + c1;
            for r2 in 0..n {
                if r2 == r1 { continue; }
                for c2 in 0..n {
                    if c2 == c1 { continue; }
                    let idx2 = r2 * n + c2;
                    if idx2 < idx1 { continue; }
                    let mut ri = 0;
                    for r in 0..n {
                        if r == r1 || r == r2 { continue; }
                        let mut ci = 0;
                        for c in 0..n {
                            if c == c1 || c == c2 { continue; }
                            sub[ri][ci] = x_flat[r * n + c];
                            ci += 1;
                        }
                        ri += 1;
                    }
                    let val = if n == 2 { 1 } else { perm_ryser(&sub) };
                    h[idx1][idx2] = val;
                    h[idx2][idx1] = val;
                }
            }
        }
    }
    h
}

fn hessian_padded_perm_n(x_z: &[i64], n: usize, pad_p: usize) -> Vec<Vec<i64>> {
    let n2 = n * n;
    let nv = n2 + 1;
    let z = x_z[n2];
    let zp = mod_pow(z, pad_p as i64);
    let zp1 = if pad_p >= 1 { md((pad_p as i64) * mod_pow(z, (pad_p - 1) as i64)) } else { 0 };
    let zp2 = if pad_p >= 2 { md((pad_p as i64) * ((pad_p - 1) as i64) * mod_pow(z, (pad_p - 2) as i64)) } else { 0 };

    let mut xmat = vec![vec![0i64; n]; n];
    for r in 0..n { for c in 0..n { xmat[r][c] = x_z[r * n + c]; } }
    let f_val = perm_ryser(&xmat);

    let mut grad = vec![0i64; n2];
    let mut sub1 = vec![vec![0i64; n - 1]; n - 1];
    for r1 in 0..n {
        for c1 in 0..n {
            let mut ri = 0;
            for r in 0..n {
                if r == r1 { continue; }
                let mut ci = 0;
                for c in 0..n {
                    if c == c1 { continue; }
                    sub1[ri][ci] = xmat[r][c];
                    ci += 1;
                }
                ri += 1;
            }
            grad[r1 * n + c1] = perm_ryser(&sub1);
        }
    }
    let h_inner = hessian_perm_n(&x_z[0..n2], n);
    let mut h = vec![vec![0i64; nv]; nv];
    for i in 0..n2 {
        for j in 0..n2 { h[i][j] = md(zp * h_inner[i][j]); }
        h[i][n2] = md(zp1 * grad[i]);
        h[n2][i] = h[i][n2];
    }
    h[n2][n2] = md(zp2 * f_val);
    h
}

// Exact Jacobi Hessian of det(A_0 + sum_i x_i A_i)
fn hessian_det_linear_slice(a0: &[Vec<i64>], ai: &[Vec<Vec<i64>>], x: &[i64]) -> Option<Vec<Vec<i64>>> {
    let m = a0.len();
    let nv = ai.len();
    let mut mat = a0.to_vec();
    for v in 0..nv {
        let xv = x[v];
        if xv == 0 { continue; }
        for r in 0..m {
            for c in 0..m {
                mat[r][c] = md(mat[r][c] + xv * ai[v][r][c]);
            }
        }
    }
    let det_m = mat_det_f101(mat.clone());
    if det_m == 0 { return None; }
    let m_inv = mat_inv_f101(&mat)?;

    let mut ms = Vec::with_capacity(nv);
    let mut trs = Vec::with_capacity(nv);
    for v in 0..nv {
        let mv = mat_mul(&m_inv, &ai[v]);
        let mut tr = 0i64;
        for d in 0..m { tr = md(tr + mv[d][d]); }
        trs.push(tr);
        ms.push(mv);
    }

    let mut h = vec![vec![0i64; nv]; nv];
    for i in 0..nv {
        for j in i..nv {
            let mut tr_ij = 0i64;
            for r in 0..m {
                for c in 0..m {
                    tr_ij = md(tr_ij + ms[i][r][c] * ms[j][c][r]);
                }
            }
            let val = md(det_m * md(trs[i] * trs[j] - tr_ij));
            h[i][j] = val;
            h[j][i] = val;
        }
    }
    Some(h)
}

fn build_grenet_7x7() -> (Vec<Vec<i64>>, Vec<Vec<Vec<i64>>>) {
    let a0 = vec![vec![0i64; 7]; 7];
    let mut ai = vec![vec![vec![0i64; 7]; 7]; 10];
    for d in 1..7 { ai[9][d][d] = 1; }
    ai[0][0][1] = 1; ai[1][0][2] = 1; ai[2][0][3] = 1;
    ai[4][1][4] = 1; ai[5][1][5] = 1;
    ai[3][2][4] = 1; ai[5][2][6] = 1;
    ai[3][3][5] = 1; ai[4][3][6] = 1;
    ai[8][4][0] = 1; ai[7][5][0] = 1; ai[6][6][0] = 1;
    (a0, ai)
}

// =========================================================================
// NONLINEAR VERONESE & PLUCKER INVARIANT SUITE ON ANY HESSIAN SAMPLE STREAM
// =========================================================================

struct NonlinearStats {
    hess_rk: usize,
    ver5: usize,  // max 120
    plk5: usize,  // max 50
    ver6: usize,  // max 231
    plk6: usize,  // max 105
    ver7: usize,  // max 406
    plk7: usize,  // max 196
    plk3_5: usize, // max 50 (dim S_{(2,2,2)}(F^5))
    plk3_6: usize, // max 175 (dim S_{(2,2,2)}(F^6))
    ver3_4: usize, // max 220 (dim Sym^3(Sym^2(F^4)))
}

fn compute_nonlinear_from_hessians(hs: &[Vec<Vec<i64>>], nv: usize, seed: u64) -> NonlinearStats {
    let hess_rk = rank_f101(hs[0].clone(), nv);
    let mut rng = Rng::new(seed);

    let make_proj = |d: usize, rng: &mut Rng| -> (Vec<Vec<i64>>, Vec<Vec<i64>>) {
        let mut pmat = vec![vec![0i64; nv]; d];
        for i in 0..d { for j in 0..nv { pmat[i][j] = rng.f101(); } }
        let mut pt = vec![vec![0i64; d]; nv];
        for i in 0..d { for j in 0..nv { pt[j][i] = pmat[i][j]; } }
        (pmat, pt)
    };

    // Helper: quadratic Veronese & 2x2 Plucker on d x d core
    let eval_quad_d = |d: usize, hs: &[Vec<Vec<i64>>], rng: &mut Rng| -> (usize, usize) {
        let (pmat, pt) = make_proj(d, rng);
        let d_sym = d * (d + 1) / 2;
        let ver_cols = d_sym * (d_sym + 1) / 2;
        let mut l_pairs = Vec::new();
        for i in 0..d { for j in (i + 1)..d { l_pairs.push((i, j)); } }
        let l_dim = l_pairs.len();
        let plk_cols = l_dim * (l_dim + 1) / 2;

        let n_use = hs.len().min(ver_cols + 30);
        let mut ver_rows = Vec::with_capacity(n_use);
        let mut plk_rows = Vec::with_capacity(n_use);
        for h in &hs[0..n_use] {
            let b = mat_mul(&mat_mul(&pmat, h), &pt);
            let mut bf = Vec::with_capacity(d_sym);
            for i in 0..d { for j in i..d { bf.push(b[i][j]); } }
            let mut vrow = Vec::with_capacity(ver_cols);
            for a in 0..d_sym {
                let ba = bf[a];
                for c in a..d_sym { vrow.push(md(ba * bf[c])); }
            }
            ver_rows.push(vrow);

            let mut prow = Vec::with_capacity(plk_cols);
            for p1 in 0..l_dim {
                let (i1, i2) = l_pairs[p1];
                for p2 in p1..l_dim {
                    let (j1, j2) = l_pairs[p2];
                    prow.push(md(b[i1][j1] * b[i2][j2] - b[i1][j2] * b[i2][j1]));
                }
            }
            plk_rows.push(prow);
        }
        (rank_f101(ver_rows, ver_cols), rank_f101(plk_rows, plk_cols))
    };

    // Helper: 3x3 Plucker minor rank Lambda^3(B) on d x d core
    let eval_plk3_d = |d: usize, hs: &[Vec<Vec<i64>>], rng: &mut Rng| -> usize {
        let (pmat, pt) = make_proj(d, rng);
        let mut triples = Vec::new();
        for i in 0..d { for j in (i + 1)..d { for k in (j + 1)..d { triples.push([i, j, k]); } } }
        let t_dim = triples.len();
        let cols = t_dim * (t_dim + 1) / 2;
        let n_use = hs.len().min(cols + 30);
        let mut rows = Vec::with_capacity(n_use);
        for h in &hs[0..n_use] {
            let b = mat_mul(&mat_mul(&pmat, h), &pt);
            let mut row = Vec::with_capacity(cols);
            for t1 in 0..t_dim {
                let r = triples[t1];
                for t2 in t1..t_dim {
                    let c = triples[t2];
                    row.push(det3_f101(&b, r, c));
                }
            }
            rows.push(row);
        }
        rank_f101(rows, cols)
    };

    // Helper: Cubic Veronese Sym^3(Sym^2(F^4)) (D=10 -> C(12,3)=220 cols)
    let eval_ver3_4 = |hs: &[Vec<Vec<i64>>], rng: &mut Rng| -> usize {
        let d = 4usize;
        let (pmat, pt) = make_proj(d, rng);
        let d_sym = 10usize;
        let cols = 220usize;
        let n_use = hs.len().min(cols + 30);
        let mut rows = Vec::with_capacity(n_use);
        for h in &hs[0..n_use] {
            let b = mat_mul(&mat_mul(&pmat, h), &pt);
            let mut bf = Vec::with_capacity(d_sym);
            for i in 0..d { for j in i..d { bf.push(b[i][j]); } }
            let mut row = Vec::with_capacity(cols);
            for a in 0..d_sym {
                let ba = bf[a];
                for c in a..d_sym {
                    let bac = md(ba * bf[c]);
                    for e in c..d_sym { row.push(md(bac * bf[e])); }
                }
            }
            rows.push(row);
        }
        rank_f101(rows, cols)
    };

    let (ver5, plk5) = eval_quad_d(5, hs, &mut rng);
    let (ver6, plk6) = eval_quad_d(6, hs, &mut rng);
    let (ver7, plk7) = eval_quad_d(7, hs, &mut rng);
    let plk3_5 = eval_plk3_d(5, hs, &mut rng);
    let plk3_6 = eval_plk3_d(6, hs, &mut rng);
    let ver3_4 = eval_ver3_4(hs, &mut rng);

    NonlinearStats { hess_rk, ver5, plk5, ver6, plk6, ver7, plk7, plk3_5, plk3_6, ver3_4 }
}

// High-core Veronese/Plucker (d=8: ver8/666, plk8/336; d=9: ver9/1035) to catch codim-6 C3-ZeroRow!
fn compute_high_core_ver89(hs: &[Vec<Vec<i64>>], nv: usize, seed: u64) -> (usize, usize, usize) {
    let mut rng = Rng::new(seed);
    let make_proj = |d: usize, rng: &mut Rng| -> (Vec<Vec<i64>>, Vec<Vec<i64>>) {
        let mut pmat = vec![vec![0i64; nv]; d];
        for i in 0..d { for j in 0..nv { pmat[i][j] = rng.f101(); } }
        let mut pt = vec![vec![0i64; d]; nv];
        for i in 0..d { for j in 0..nv { pt[j][i] = pmat[i][j]; } }
        (pmat, pt)
    };

    // d = 8 -> d_sym = 36, ver8_cols = 666; l_dim = 28, plk8_cols = 406 (max rank 336)
    let (p8, pt8) = make_proj(8, &mut rng);
    let mut l8 = Vec::new();
    for i in 0..8 { for j in (i + 1)..8 { l8.push((i, j)); } }
    let n8 = hs.len().min(700);
    let mut v8_rows = Vec::with_capacity(n8);
    let mut p8_rows = Vec::with_capacity(n8);
    for h in &hs[0..n8] {
        let b = mat_mul(&mat_mul(&p8, h), &pt8);
        let mut bf = Vec::with_capacity(36);
        for i in 0..8 { for j in i..8 { bf.push(b[i][j]); } }
        let mut vrow = Vec::with_capacity(666);
        for a in 0..36 {
            let ba = bf[a];
            for c in a..36 { vrow.push(md(ba * bf[c])); }
        }
        v8_rows.push(vrow);
        let mut prow = Vec::with_capacity(406);
        for p1 in 0..28 {
            let (i1, i2) = l8[p1];
            for p2 in p1..28 {
                let (j1, j2) = l8[p2];
                prow.push(md(b[i1][j1] * b[i2][j2] - b[i1][j2] * b[i2][j1]));
            }
        }
        p8_rows.push(prow);
    }
    let ver8 = rank_f101(v8_rows, 666);
    let plk8 = rank_f101(p8_rows, 406);

    // d = 9 -> d_sym = 45, ver9_cols = 1035
    let (p9, pt9) = make_proj(9, &mut rng);
    let n9 = hs.len().min(1065);
    let mut v9_rows = Vec::with_capacity(n9);
    for h in &hs[0..n9] {
        let b = mat_mul(&mat_mul(&p9, h), &pt9);
        let mut bf = Vec::with_capacity(45);
        for i in 0..9 { for j in i..9 { bf.push(b[i][j]); } }
        let mut vrow = Vec::with_capacity(1035);
        for a in 0..45 {
            let ba = bf[a];
            for c in a..45 { vrow.push(md(ba * bf[c])); }
        }
        v9_rows.push(vrow);
    }
    let ver9 = rank_f101(v9_rows, 1035);
    (ver8, plk8, ver9)
}

// =========================================================================
// PART B: QUARTIC JETS (Perm_4/5, Det_4/5, Corank-2, C3-ZeroRow)
// =========================================================================

type Poly4 = HashMap<[u8; 4], i64>;

fn add_m4(p: &mut Poly4, mut m: [u8; 4], c: i64) {
    let c = md(c);
    if c == 0 { return; }
    m.sort_unstable();
    let e = p.entry(m).or_insert(0);
    *e = md(*e + c);
    if *e == 0 { p.remove(&m); }
}

fn mul_lin_pair(u: &[i64], v: &[i64], n_vars: usize) -> Vec<Vec<i64>> {
    let mut q = vec![vec![0i64; n_vars]; n_vars];
    for a in 0..n_vars {
        let ua = u[a];
        if ua == 0 { continue; }
        for b in 0..n_vars {
            let vb = v[b];
            if vb == 0 { continue; }
            let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
            q[lo][hi] = md(q[lo][hi] + ua * vb);
        }
    }
    q
}

fn add_quad_scaled(dst: &mut [Vec<i64>], src: &[Vec<i64>], scale: i64, n_vars: usize) {
    let s = md(scale);
    if s == 0 { return; }
    for a in 0..n_vars {
        for b in a..n_vars {
            if src[a][b] != 0 { dst[a][b] = md(dst[a][b] + s * src[a][b]); }
        }
    }
}

fn add_quad_product(poly: &mut Poly4, q1: &[Vec<i64>], q2: &[Vec<i64>], scale: i64, n_vars: usize) {
    let s = md(scale);
    if s == 0 { return; }
    let mut t1 = Vec::new();
    let mut t2 = Vec::new();
    for a in 0..n_vars {
        for b in a..n_vars {
            if q1[a][b] != 0 { t1.push((a as u8, b as u8, q1[a][b])); }
            if q2[a][b] != 0 { t2.push((a as u8, b as u8, q2[a][b])); }
        }
    }
    for &(a0, a1, ca) in &t1 {
        let sca = md(s * ca);
        for &(b0, b1, cb) in &t2 { add_m4(poly, [a0, a1, b0, b1], sca * cb); }
    }
}

fn build_sub4_form(p: usize, q: usize, is_det: bool) -> Poly4 {
    let mut poly = Poly4::new();
    let mut r_subs = Vec::new();
    for r0 in 0..p { for r1 in (r0+1)..p { for r2 in (r1+1)..p { for r3 in (r2+1)..p { r_subs.push([r0, r1, r2, r3]); }}}}
    let mut c_subs = Vec::new();
    for c0 in 0..q { for c1 in (c0+1)..q { for c2 in (c1+1)..q { for c3 in (c2+1)..q { c_subs.push([c0, c1, c2, c3]); }}}}
    let perms: [([usize; 4], i64); 24] = [
        ([0,1,2,3], 1), ([0,1,3,2], -1), ([0,2,1,3], -1), ([0,2,3,1], 1),
        ([0,3,1,2], 1), ([0,3,2,1], -1), ([1,0,2,3], -1), ([1,0,3,2], 1),
        ([1,2,0,3], 1), ([1,2,3,0], -1), ([1,3,0,2], -1), ([1,3,2,0], 1),
        ([2,0,1,3], 1), ([2,0,3,1], -1), ([2,1,0,3], -1), ([2,1,3,0], 1),
        ([2,3,0,1], 1), ([2,3,1,0], -1), ([3,0,1,2], -1), ([3,0,2,1], 1),
        ([3,1,0,2], 1), ([3,1,2,0], -1), ([3,2,0,1], -1), ([3,2,1,0], 1),
    ];
    for rs in &r_subs {
        for cs in &c_subs {
            for (pm, sgn) in &perms {
                let coeff = if is_det { *sgn } else { 1 };
                let m = [(rs[0]*q+cs[pm[0]]) as u8, (rs[1]*q+cs[pm[1]]) as u8, (rs[2]*q+cs[pm[2]]) as u8, (rs[3]*q+cs[pm[3]]) as u8];
                add_m4(&mut poly, m, coeff);
            }
        }
    }
    poly
}

fn build_corank2_det_jet(n_vars: usize, m: usize, slice_rank: usize, seed: u64) -> Poly4 {
    let mut rng = Rng::new(seed);
    let r = m.saturating_sub(2).max(2);
    let k_eff = slice_rank.min(n_vars).max(1);
    let mut basis = vec![vec![0i64; n_vars]; k_eff];
    if k_eff == n_vars { for i in 0..n_vars { basis[i][i] = 1; } }
    else { for i in 0..k_eff { for j in 0..n_vars { basis[i][j] = rng.f101(); } } }
    let mk_lin = |rng: &mut Rng| -> Vec<i64> {
        let mut out = vec![0i64; n_vars];
        for bi in 0..k_eff {
            let coef = rng.f101();
            if coef == 0 { continue; }
            for v in 0..n_vars { out[v] = md(out[v] + coef * basis[bi][v]); }
        }
        out
    };
    let mut b_mat = vec![vec![vec![0i64; n_vars]; r]; 2];
    let mut c_mat = vec![vec![vec![0i64; n_vars]; 2]; r];
    for a in 0..2 { for j in 0..r { b_mat[a][j] = mk_lin(&mut rng); } }
    for j in 0..r { for b in 0..2 { c_mat[j][b] = mk_lin(&mut rng); } }
    let mut q = vec![vec![vec![vec![0i64; n_vars]; n_vars]; 2]; 2];
    for a in 0..2 { for b in 0..2 { for j in 0..r {
        let prod = mul_lin_pair(&b_mat[a][j], &c_mat[j][b], n_vars);
        add_quad_scaled(&mut q[a][b], &prod, 1, n_vars);
    }}}
    let mut poly = Poly4::new();
    add_quad_product(&mut poly, &q[0][0], &q[1][1], 1, n_vars);
    add_quad_product(&mut poly, &q[0][1], &q[1][0], -1, n_vars);
    poly
}

fn build_corank3_zerorow_jet(n_vars: usize, m: usize, slice_rank: usize, seed: u64) -> Poly4 {
    let mut rng = Rng::new(seed);
    let r = m.saturating_sub(3).max(1);
    let k_eff = slice_rank.min(n_vars).max(1);
    let mut basis = vec![vec![0i64; n_vars]; k_eff];
    if k_eff == n_vars { for i in 0..n_vars { basis[i][i] = 1; } }
    else { for i in 0..k_eff { for j in 0..n_vars { basis[i][j] = rng.f101(); } } }
    let mk_lin = |rng: &mut Rng| -> Vec<i64> {
        let mut out = vec![0i64; n_vars];
        for bi in 0..k_eff {
            let coef = rng.f101();
            if coef == 0 { continue; }
            for v in 0..n_vars { out[v] = md(out[v] + coef * basis[bi][v]); }
        }
        out
    };
    let mut a_mat = vec![vec![vec![0i64; n_vars]; 3]; 2];
    for i in 0..2 { for j in 0..3 { a_mat[i][j] = mk_lin(&mut rng); } }
    // Three 2x2 minors m_0, m_1, m_2 (col 2 of adj(A))
    let mut minors = vec![vec![vec![0i64; n_vars]; n_vars]; 3];
    for p in 0..3 {
        let cols: Vec<usize> = (0..3).filter(|&ci| ci != p).collect();
        let sgn = if (p + 2) % 2 == 0 { 1 } else { -1 };
        let t1 = mul_lin_pair(&a_mat[0][cols[0]], &a_mat[1][cols[1]], n_vars);
        let t2 = mul_lin_pair(&a_mat[0][cols[1]], &a_mat[1][cols[0]], n_vars);
        add_quad_scaled(&mut minors[p], &t1, sgn, n_vars);
        add_quad_scaled(&mut minors[p], &t2, -sgn, n_vars);
    }
    // B_{2, j} (row 2 of B) and C_{j, p}
    let mut b3 = vec![vec![0i64; n_vars]; r];
    let mut c_mat = vec![vec![vec![0i64; n_vars]; 3]; r];
    for j in 0..r { b3[j] = mk_lin(&mut rng); }
    for j in 0..r { for p in 0..3 { c_mat[j][p] = mk_lin(&mut rng); } }

    let mut bc3 = vec![vec![vec![0i64; n_vars]; n_vars]; 3];
    for p in 0..3 {
        for j in 0..r {
            let prod = mul_lin_pair(&b3[j], &c_mat[j][p], n_vars);
            add_quad_scaled(&mut bc3[p], &prod, 1, n_vars);
        }
    }
    let mut poly = Poly4::new();
    for p in 0..3 { add_quad_product(&mut poly, &minors[p], &bc3[p], -1, n_vars); }
    poly
}

fn poly4_to_deriv_map(poly: &Poly4) -> HashMap<[u8; 4], i64> {
    let mut out = HashMap::with_capacity(poly.len());
    for (&m, &c) in poly {
        let mut mult = 1i64;
        let mut i = 0;
        while i < 4 {
            let mut j = i + 1;
            while j < 4 && m[j] == m[i] { j += 1; }
            let fact = match j - i { 1 => 1, 2 => 2, 3 => 6, 4 => 24, _ => 1 };
            mult *= fact;
            i = j;
        }
        out.insert(m, md(c * mult));
    }
    out
}

struct FastHessEval {
    n_vars: usize,
    terms: Vec<Vec<(usize, usize, i64)>>,
}

impl FastHessEval {
    fn from_poly(poly: &Poly4, n_vars: usize) -> Self {
        let dmap = poly4_to_deriv_map(poly);
        let mut terms = Vec::with_capacity(n_vars * (n_vars + 1) / 2);
        for a in 0..n_vars {
            for b in a..n_vars {
                let mut t = Vec::new();
                for c in 0..n_vars {
                    for d in c..n_vars {
                        let mut key = [a as u8, b as u8, c as u8, d as u8];
                        key.sort_unstable();
                        if let Some(&val) = dmap.get(&key) {
                            let mult = if c == d { val } else { md(2 * val) };
                            if mult != 0 { t.push((c, d, mult)); }
                        }
                    }
                }
                terms.push(t);
            }
        }
        Self { n_vars, terms }
    }
    fn eval(&self, x: &[i64]) -> Vec<Vec<i64>> {
        let nv = self.n_vars;
        let mut h = vec![vec![0i64; nv]; nv];
        let mut idx = 0;
        for a in 0..nv {
            for b in a..nv {
                let mut acc = 0i64;
                for &(c, d, coeff) in &self.terms[idx] {
                    acc = md(acc + coeff * md(x[c] * x[d]));
                }
                h[a][b] = acc; h[b][a] = acc;
                idx += 1;
            }
        }
        h
    }
}

fn exact_h2_and_span_i2(poly: &Poly4, n_vars: usize, seed: u64, max_k: usize) -> (usize, Option<(usize, usize, usize)>) {
    let dmap = poly4_to_deriv_map(poly);
    let mut m2 = Vec::new();
    for a in 0..n_vars { for b in a..n_vars { m2.push((a as u8, b as u8)); } }
    let s2 = m2.len();
    let mut mat = vec![vec![0i64; s2]; s2];
    for (i, &(a, b)) in m2.iter().enumerate() {
        for (j, &(c, d)) in m2.iter().enumerate() {
            let mut key = [a, b, c, d]; key.sort_unstable();
            if let Some(&val) = dmap.get(&key) { mat[i][j] = val; }
        }
    }
    let mut rref = mat.clone();
    let mut piv_rows = Vec::new();
    let mut r = 0usize;
    for c in 0..s2 {
        if r >= s2 { break; }
        let mut piv = None;
        for i in r..s2 { if rref[i][c] != 0 { piv = Some(i); break; } }
        let Some(p_idx) = piv else { continue; };
        rref.swap(r, p_idx);
        let iv = inv(rref[r][c]);
        for j in c..s2 { rref[r][j] = md(rref[r][j] * iv); }
        for i in (r + 1)..s2 {
            let f = rref[i][c];
            if f != 0 {
                for j in c..s2 { rref[i][j] = md(rref[i][j] - f * rref[r][j]); }
            }
        }
        piv_rows.push(c);
        r += 1;
    }
    let k = piv_rows.len();
    if k == 0 || k > max_k { return (k, None); }
    let mut q_basis = Vec::with_capacity(k);
    for &row_id in &piv_rows {
        let mut terms = Vec::new();
        for (col_id, &(c, d)) in m2.iter().enumerate() {
            let val = mat[row_id][col_id];
            if val != 0 {
                let mult = if c == d { val } else { md(2 * val) };
                terms.push((c as usize, d as usize, mult));
            }
        }
        q_basis.push(terms);
    }
    let n_pairs = k * (k + 1) / 2;
    let n_samples = n_pairs + 35;
    let mut rng = Rng::new(seed);
    let mut rows = Vec::with_capacity(n_samples);
    for _ in 0..n_samples {
        let x: Vec<i64> = (0..n_vars).map(|_| rng.nz()).collect();
        let mut qvals = vec![0i64; k];
        for (qi, terms) in q_basis.iter().enumerate() {
            let mut acc = 0i64;
            for &(c, d, coeff) in terms { acc = md(acc + coeff * md(x[c] * x[d])); }
            qvals[qi] = acc;
        }
        let mut vrow = Vec::with_capacity(n_pairs);
        for a in 0..k {
            let qa = qvals[a];
            for b in a..k { vrow.push(md(qa * qvals[b])); }
        }
        rows.push(vrow);
    }
    let rk = rank_f101(rows, n_pairs);
    (k, Some((n_pairs, rk, n_pairs - rk)))
}

fn sample_full_det_hessians(nv: usize, m: usize, affine: bool, n_samples: usize, seed: u64) -> Vec<Vec<Vec<i64>>> {
    let mut rng = Rng::new(seed);
    let mut a0 = vec![vec![0i64; m]; m];
    if affine {
        for r in 0..m { for c in 0..m { a0[r][c] = rng.f101(); } }
    }
    let mut ai = vec![vec![vec![0i64; m]; m]; nv];
    for v in 0..nv {
        for r in 0..m { for c in 0..m { ai[v][r][c] = rng.f101(); } }
    }
    let mut hs = Vec::with_capacity(n_samples);
    while hs.len() < n_samples {
        let x: Vec<i64> = (0..nv).map(|_| rng.nz()).collect();
        if let Some(h) = hessian_det_linear_slice(&a0, &ai, &x) { hs.push(h); }
    }
    hs
}

fn main() {
    let args: Vec<String> = env::args().collect();

    // CLI active-query mode for Holiday /v2/unified/epistemic:
    //   --query-r2 <m> <slice_rank> [mode=zerorow|corank2|fullpoly16] [seed=777]
    if args.len() >= 4 && args[1] == "--query-r2" {
        let m: usize = args[2].parse().unwrap_or(6).clamp(4, 14);
        let srk: usize = args[3].parse().unwrap_or(14).clamp(6, 20);
        let mode = args.get(4).map(|s| s.as_str()).unwrap_or("zerorow");
        let seed: u64 = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(777);

        if mode == "fullpoly16" {
            let nv = srk.clamp(8, 16);
            let hs = sample_full_det_hessians(nv, m, true, 440, seed);
            let st = compute_nonlinear_from_hessians(&hs, nv, seed + 101);
            println!(
                "{{\"mode\":\"fullpoly16\",\"m\":{},\"n_vars\":{},\"hess_rk\":{},\"ver5\":{},\"plk5\":{},\"ver6\":{},\"plk6\":{},\"ver7\":{},\"plk7\":{},\"plk3_5\":{},\"plk3_6\":{},\"ver3_4\":{}}}",
                m, nv, st.hess_rk, st.ver5, st.plk5, st.ver6, st.plk6, st.ver7, st.plk7, st.plk3_5, st.plk3_6, st.ver3_4
            );
            return;
        }

        let nv = 20usize;
        let poly = if mode == "corank2" {
            build_corank2_det_jet(nv, m, srk, seed)
        } else {
            build_corank3_zerorow_jet(nv, m, srk, seed)
        };
        let heval = FastHessEval::from_poly(&poly, nv);
        let mut rng = Rng::new(seed + 19);
        let hs: Vec<_> = (0..1070).map(|_| {
            let x: Vec<i64> = (0..nv).map(|_| rng.nz()).collect();
            heval.eval(&x)
        }).collect();
        let st = compute_nonlinear_from_hessians(&hs[0..440], nv, seed + 101);
        let (ver8, plk8, ver9) = compute_high_core_ver89(&hs, nv, seed + 202);
        let (h2, sp) = exact_h2_and_span_i2(&poly, nv, seed + 303, 62);
        let i2_span: i64 = match sp { Some((_, _, i2)) => i2 as i64, None => -1 };
        println!(
            "{{\"mode\":\"{}\",\"m\":{},\"slice_rank\":{},\"n_vars\":{},\"h2\":{},\"hess_rk\":{},\"ver6\":{},\"plk6\":{},\"ver7\":{},\"plk7\":{},\"ver8\":{},\"plk8\":{},\"ver9\":{},\"plk3_5\":{},\"plk3_6\":{},\"ver3_4\":{},\"i2_span\":{}}}",
            mode, m, srk, nv, h2, st.hess_rk, st.ver6, st.plk6, st.ver7, st.plk7, ver8, plk8, ver9, st.plk3_5, st.plk3_6, st.ver3_4, i2_span
        );
        return;
    }

    let t0 = Instant::now();
    println!("=== ROUND 2: FULL-POLY VERONESE/PLUCKER (ZERO JET TRUNCATION) & 3x3 MINORS / VER8-9 ORACLE (F_101) ===");

    // ---------------------------------------------------------------------
    // PART A: EXACT FULL-POLYNOMIAL HESSIAN VERONESE & PLUCKER RANKS
    // ---------------------------------------------------------------------
    println!("\n--- PART A: EXACT FULL-POLYNOMIAL JACOBI HESSIAN VERONESE & PLUCKER (NO JET TRUNCATION!) ---");
    println!("Model                       |  N |  m | hrk | v5/120 | p5/50 | v6/231 | p6/105 | v7/406 | p7/196 | p3_5/50 | p3_6/175 | v3_4/220");

    let n_samp_a = 440usize;

    // A1: Perm_3 vs Det_3 (N=9)
    {
        let mut rng = Rng::new(1003);
        let xs: Vec<Vec<i64>> = (0..n_samp_a).map(|_| (0..9).map(|_| rng.nz()).collect()).collect();
        let hs_p: Vec<_> = xs.iter().map(|x| hessian_perm_n(x, 3)).collect();
        let st_p = compute_nonlinear_from_hessians(&hs_p, 9, 2003);
        println!("{:27} | {:2} | {:2} | {:3} | {:6} | {:5} | {:6} | {:6} | {:6} | {:6} | {:7} | {:8} | {:8}",
                 "Perm_3 (full poly)", 9, 3, st_p.hess_rk, st_p.ver5, st_p.plk5, st_p.ver6, st_p.plk6, st_p.ver7, st_p.plk7, st_p.plk3_5, st_p.plk3_6, st_p.ver3_4);

        let a0 = vec![vec![0i64; 3]; 3];
        let mut ai = vec![vec![vec![0i64; 3]; 3]; 9];
        for r in 0..3 { for c in 0..3 { ai[r*3+c][r][c] = 1; } }
        let mut hs_d = Vec::new();
        while hs_d.len() < n_samp_a {
            let x: Vec<i64> = (0..9).map(|_| rng.nz()).collect();
            if let Some(h) = hessian_det_linear_slice(&a0, &ai, &x) { hs_d.push(h); }
        }
        let st_d = compute_nonlinear_from_hessians(&hs_d, 9, 2003);
        println!("{:27} | {:2} | {:2} | {:3} | {:6} | {:5} | {:6} | {:6} | {:6} | {:6} | {:7} | {:8} | {:8}",
                 "Det_3  (full poly)", 9, 3, st_d.hess_rk, st_d.ver5, st_d.plk5, st_d.ver6, st_d.plk6, st_d.ver7, st_d.plk7, st_d.plk3_5, st_d.plk3_6, st_d.ver3_4);
    }

    // A2: z^4 Perm_3 vs Grenet 7x7 Det_7 (N=10, exact soundness check!)
    {
        let (ga0, gai) = build_grenet_7x7();
        let mut rng = Rng::new(7777);
        let mut hs_pad = Vec::with_capacity(n_samp_a);
        let mut hs_gr = Vec::with_capacity(n_samp_a);
        let mut exact_eq = 0usize;
        while hs_gr.len() < n_samp_a {
            let x: Vec<i64> = (0..10).map(|_| rng.nz()).collect();
            if let Some(hg) = hessian_det_linear_slice(&ga0, &gai, &x) {
                let hp = hessian_padded_perm_n(&x, 3, 4);
                if hg == hp { exact_eq += 1; }
                hs_pad.push(hp);
                hs_gr.push(hg);
            }
        }
        let st1 = compute_nonlinear_from_hessians(&hs_pad, 10, 2010);
        let st2 = compute_nonlinear_from_hessians(&hs_gr, 10, 2010);
        println!("{:27} | {:2} | {:2} | {:3} | {:6} | {:5} | {:6} | {:6} | {:6} | {:6} | {:7} | {:8} | {:8}",
                 "z^4 * Perm_3 (N=10)", 10, 7, st1.hess_rk, st1.ver5, st1.plk5, st1.ver6, st1.plk6, st1.ver7, st1.plk7, st1.plk3_5, st1.plk3_6, st1.ver3_4);
        println!("{:27} | {:2} | {:2} | {:3} | {:6} | {:5} | {:6} | {:6} | {:6} | {:6} | {:7} | {:8} | {:8}  (eq {}/{})",
                 "Grenet 7x7 Det_7 (N=10)", 10, 7, st2.hess_rk, st2.ver5, st2.plk5, st2.ver6, st2.plk6, st2.ver7, st2.plk7, st2.plk3_5, st2.plk3_6, st2.ver3_4, exact_eq, n_samp_a);
    }

    // A3: GenLin Det_m (N=10, homog & affine, m = 4, 5, 6, 7, 8, 10)
    for &affine in &[false, true] {
        let tag = if affine { "aff" } else { "hom" };
        for &m in &[4usize, 5, 6, 7, 8, 10] {
            let hs = sample_full_det_hessians(10, m, affine, n_samp_a, 3000 + (m as u64)*31 + if affine { 500 } else { 0 });
            let st = compute_nonlinear_from_hessians(&hs, 10, 2010);
            println!("{:27} | {:2} | {:2} | {:3} | {:6} | {:5} | {:6} | {:6} | {:6} | {:6} | {:7} | {:8} | {:8}",
                     format!("GenLin Det_{} ({}, N=10)", m, tag), 10, m, st.hess_rk, st.ver5, st.plk5, st.ver6, st.plk6, st.ver7, st.plk7, st.plk3_5, st.plk3_6, st.ver3_4);
        }
    }

    // A4: Perm_4 vs Det_4 (N=16) and z^4 * Perm_4 (N=17) vs GenLin Det_m (N=16, 17, m=4..12)
    {
        let mut rng = Rng::new(1004);
        let xs: Vec<Vec<i64>> = (0..n_samp_a).map(|_| (0..16).map(|_| rng.nz()).collect()).collect();
        let hs_p: Vec<_> = xs.iter().map(|x| hessian_perm_n(x, 4)).collect();
        let st_p = compute_nonlinear_from_hessians(&hs_p, 16, 2016);
        println!("{:27} | {:2} | {:2} | {:3} | {:6} | {:5} | {:6} | {:6} | {:6} | {:6} | {:7} | {:8} | {:8}",
                 "Perm_4 (full poly)", 16, 4, st_p.hess_rk, st_p.ver5, st_p.plk5, st_p.ver6, st_p.plk6, st_p.ver7, st_p.plk7, st_p.plk3_5, st_p.plk3_6, st_p.ver3_4);

        let a0 = vec![vec![0i64; 4]; 4];
        let mut ai = vec![vec![vec![0i64; 4]; 4]; 16];
        for r in 0..4 { for c in 0..4 { ai[r*4+c][r][c] = 1; } }
        let mut hs_d = Vec::new();
        while hs_d.len() < n_samp_a {
            let x: Vec<i64> = (0..16).map(|_| rng.nz()).collect();
            if let Some(h) = hessian_det_linear_slice(&a0, &ai, &x) { hs_d.push(h); }
        }
        let st_d = compute_nonlinear_from_hessians(&hs_d, 16, 2016);
        println!("{:27} | {:2} | {:2} | {:3} | {:6} | {:5} | {:6} | {:6} | {:6} | {:6} | {:7} | {:8} | {:8}",
                 "Det_4  (full poly)", 16, 4, st_d.hess_rk, st_d.ver5, st_d.plk5, st_d.ver6, st_d.plk6, st_d.ver7, st_d.plk7, st_d.plk3_5, st_d.plk3_6, st_d.ver3_4);

        // Padded z^4 * Perm_4 (N=17)
        let xs17: Vec<Vec<i64>> = (0..n_samp_a).map(|_| (0..17).map(|_| rng.nz()).collect()).collect();
        let hs_p17: Vec<_> = xs17.iter().map(|x| hessian_padded_perm_n(x, 4, 4)).collect();
        let st_p17 = compute_nonlinear_from_hessians(&hs_p17, 17, 2017);
        println!("{:27} | {:2} | {:2} | {:3} | {:6} | {:5} | {:6} | {:6} | {:6} | {:6} | {:7} | {:8} | {:8}",
                 "z^4 * Perm_4 (N=17)", 17, 8, st_p17.hess_rk, st_p17.ver5, st_p17.plk5, st_p17.ver6, st_p17.plk6, st_p17.ver7, st_p17.plk7, st_p17.plk3_5, st_p17.plk3_6, st_p17.ver3_4);
    }

    for &affine in &[false, true] {
        let tag = if affine { "aff" } else { "hom" };
        for &m in &[4usize, 5, 6, 7, 8, 10, 12] {
            let hs = sample_full_det_hessians(16, m, affine, n_samp_a, 4000 + (m as u64)*37 + if affine { 500 } else { 0 });
            let st = compute_nonlinear_from_hessians(&hs, 16, 2016);
            println!("{:27} | {:2} | {:2} | {:3} | {:6} | {:5} | {:6} | {:6} | {:6} | {:6} | {:7} | {:8} | {:8}",
                     format!("GenLin Det_{} ({}, N=16)", m, tag), 16, m, st.hess_rk, st.ver5, st.plk5, st.ver6, st.plk6, st.ver7, st.plk7, st.plk3_5, st.plk3_6, st.ver3_4);
        }
    }

    // ---------------------------------------------------------------------
    // PART B: CATCHING C3-ZEROROW & CORANK-2 PAST m >= 8 VIA HIGHER NONLINEAR INVARIANTS
    // ---------------------------------------------------------------------
    println!("\n--- PART B: HIGHER NONLINEAR INVARIANTS (plk3_5, plk3_6, ver3_4, ver8/666, plk8/336, ver9/1035, span_I2) ---");
    println!("Model                       |  N |  h2 | hrk | p3_5/50 | p3_6/175 | v3_4/220 | v8/666 | p8/336 | v9/1035 | dim I_2(H(W))");

    let run_part_b_row = |name: &str, poly: &Poly4, nv: usize, seed: u64| {
        let heval = FastHessEval::from_poly(poly, nv);
        let mut rng = Rng::new(seed + 19);
        let hs: Vec<_> = (0..1070).map(|_| {
            let x: Vec<i64> = (0..nv).map(|_| rng.nz()).collect();
            heval.eval(&x)
        }).collect();
        let st = compute_nonlinear_from_hessians(&hs[0..440], nv, seed + 101);
        let (v8, p8, v9) = compute_high_core_ver89(&hs, nv, seed + 202);
        let (h2, sp) = exact_h2_and_span_i2(poly, nv, seed + 303, 62);
        let i2_str = match sp {
            Some((tot, rk, i2)) => format!("{:4} ({}/{})", i2, rk, tot),
            None => "(h2>62)".to_string(),
        };
        println!(
            "{:27} | {:2} | {:3} | {:3} | {:7} | {:8} | {:8} | {:6} | {:6} | {:7} | {}",
            name, nv, h2, st.hess_rk, st.plk3_5, st.plk3_6, st.ver3_4, v8, p8, v9, i2_str
        );
    };

    // Baselines: Perm_4, Det_4, Perm_5, Det_5
    run_part_b_row("Perm_4 (N=16)", &build_sub4_form(4, 4, false), 16, 81001);
    run_part_b_row("Det_4  (N=16)", &build_sub4_form(4, 4, true),  16, 81002);
    run_part_b_row("Perm_5 (N=20)", &build_sub4_form(4, 5, false), 20, 81003);
    run_part_b_row("Det_5  (N=20)", &build_sub4_form(4, 5, true),  20, 81004);

    // C3-ZeroRow Det_m (N=20: m=5, 6, 7, 8, 10, 12 + fixed-h2 degenerate slices srk=12, 11)
    for &(m, srk) in &[(5usize, 20usize), (6, 20), (7, 20), (8, 20), (10, 20), (12, 20), (8, 12), (10, 11), (12, 11)] {
        let seed = 82000 + (m as u64)*31 + (srk as u64)*7;
        let poly = build_corank3_zerorow_jet(20, m, srk, seed);
        run_part_b_row(&format!("C3-ZeroRow m={} srk={}", m, srk), &poly, 20, seed);
    }

    // Corank-2 Det_m (N=20: m=5, 6, 7, 8, 10, 12 + fixed-h2 degenerate slices srk=12, 11)
    for &(m, srk) in &[(5usize, 20usize), (6, 20), (7, 20), (8, 20), (10, 20), (12, 20), (8, 12), (10, 11), (12, 11)] {
        let seed = 83000 + (m as u64)*37 + (srk as u64)*11;
        let poly = build_corank2_det_jet(20, m, srk, seed);
        run_part_b_row(&format!("Corank-2   m={} srk={}", m, srk), &poly, 20, seed);
    }

    println!("\nDone in {:.2}s", t0.elapsed().as_secs_f64());
}
