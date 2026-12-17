// Round 3 Exact F_101 Oracle: Padding-Decoupled Log-Hessian Geometry (nabla^2 log f)
// & Joint (J_4, J_5) Corank-2 Schur-Complement Coupling
// ==================================================================================
// PART A: EXACT PADDING-DECOUPLED LOG-HESSIAN GEOMETRY:
//   H_log(f)(x) = (f(x) * H(f)(x) - grad(f)(x) * grad(f)(x)^T) / f(x)^2
//   For z^p * Perm_n(X): H_log = diag(-p/z^2, H_log(Perm_n)(X)) (exact X-z decoupling for ALL p!)
//   For Det_m(M(x)):     H_log_{ij} = -tr(M^{-1} A_i M^{-1} A_j) (pure Killing/trace form!)
//   Computes exact (log_hrk, log_crk, log_cnull, log_span, log_v5/120, log_p5/50, log_v6/231, log_p6/105, log_p3_5/50, log_p3_6/175)
//   across:
//     - Perm_3 vs Det_3 (N=9), z^4*Perm_3 vs exact Grenet 7x7 (N=10, 100% match + X-z zero-block check!)
//     - Homog & Affine GenLin Det_m (N=10: m=4,5,6,7,8,10)
//     - Perm_4 vs Det_4 (N=16), z^p*Perm_4 (p=2,4,8, N=17) vs GenLin Det_m (N=16,17: m=4,5,6,7,8,10,12,16)
//     - Perm_5 vs Det_5 (N=25) vs GenLin Det_m (N=25: m=5,6,8,10,12)
//
// PART B: JOINT (J_4, J_5) CORANK-2 SCHUR-COMPLEMENT COUPLING (NO MONOMIAL EXPLOSION!):
//   M(x) = [[0_2, B_{2xr}(x)], [C_{rx2}(x), I_r + D_{rxr}(x)]],  r = m - 2
//   J_4 = det(B C),  J_5 = tr(D)*det(B C) - tr(adj(B C) * B D C)
//   Uses exact matrix automatic differentiation over F_101 to compute exact:
//     (j4_stab, j4_orb, j5_stab, j5_orb, joint_stab, joint_orb)
//   across N = 16, 17, 20, 24 and m = 4..10 (both general D and rank-constrained/diagonal D),
//   compared head-to-head against (1+z)*Perm_4 (N=17) and Perm_5(E_{55}+X) (N=24) & Perm_5(N=20)!
//
// CLI active-query mode for Holiday /v2/unified/epistemic:
//   --query-r3 <m> <param> [mode=joint20|joint17|logdet10|logdet16] [seed=777]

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

fn mat_comm(a: &[Vec<i64>], b: &[Vec<i64>]) -> Vec<Vec<i64>> {
    let ab = mat_mul(a, b);
    let ba = mat_mul(b, a);
    let n = a.len();
    let mut out = vec![vec![0i64; n]; n];
    for i in 0..n {
        for j in 0..n { out[i][j] = md(ab[i][j] - ba[i][j]); }
    }
    out
}

#[inline]
fn det3_f101(b: &[Vec<i64>], r: [usize; 3], c: [usize; 3]) -> i64 {
    let m00 = md(b[r[1]][c[1]] * b[r[2]][c[2]] - b[r[1]][c[2]] * b[r[2]][c[1]]);
    let m01 = md(b[r[1]][c[0]] * b[r[2]][c[2]] - b[r[1]][c[2]] * b[r[2]][c[0]]);
    let m02 = md(b[r[1]][c[0]] * b[r[2]][c[1]] - b[r[1]][c[1]] * b[r[2]][c[0]]);
    md(b[r[0]][c[0]] * m00 - b[r[0]][c[1]] * m01 + b[r[0]][c[2]] * m02)
}

// =========================================================================
// PART A: EXACT PADDING-DECOUPLED LOG-HESSIANS OVER F_101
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

// Exact Log-Hessian of Perm_n(X) at x_flat (N = n^2)
fn log_hessian_perm_n(x_flat: &[i64], n: usize) -> Option<Vec<Vec<i64>>> {
    let nv = n * n;
    let mut xmat = vec![vec![0i64; n]; n];
    for r in 0..n { for c in 0..n { xmat[r][c] = x_flat[r * n + c]; } }
    let f_val = perm_ryser(&xmat);
    if f_val == 0 { return None; }
    let inv_f = inv(f_val);
    let inv_f2 = md(inv_f * inv_f);

    // Gradient
    let mut grad = vec![0i64; nv];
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

    // Raw Hessian
    let mut h = vec![vec![0i64; nv]; nv];
    let mut sub2 = vec![vec![0i64; n - 2]; n - 2];
    for r1 in 0..n {
        for c1 in 0..n {
            let i1 = r1 * n + c1;
            for r2 in 0..n {
                if r2 == r1 { continue; }
                for c2 in 0..n {
                    if c2 == c1 { continue; }
                    let i2 = r2 * n + c2;
                    if i2 < i1 { continue; }
                    let mut ri = 0;
                    for r in 0..n {
                        if r == r1 || r == r2 { continue; }
                        let mut ci = 0;
                        for c in 0..n {
                            if c == c1 || c == c2 { continue; }
                            sub2[ri][ci] = xmat[r][c];
                            ci += 1;
                        }
                        ri += 1;
                    }
                    let val = if n == 2 { 1 } else { perm_ryser(&sub2) };
                    h[i1][i2] = val;
                    h[i2][i1] = val;
                }
            }
        }
    }

    // H_log = (f * H - grad * grad^T) / f^2
    let mut lh = vec![vec![0i64; nv]; nv];
    for i in 0..nv {
        for j in i..nv {
            let v = md(md(f_val * h[i][j] - grad[i] * grad[j]) * inv_f2);
            lh[i][j] = v;
            lh[j][i] = v;
        }
    }
    Some(lh)
}

// Exact Log-Hessian of padded z^p * Perm_n(X) (computed DIRECTLY from raw F, grad F, H(F) to verify exact decoupling!)
fn log_hessian_padded_perm_n(x_z: &[i64], n: usize, pad_p: usize) -> Option<Vec<Vec<i64>>> {
    let n2 = n * n;
    let nv = n2 + 1;
    let z = x_z[n2];
    if md(z) == 0 { return None; }
    let zp = mod_pow(z, pad_p as i64);
    let zp1 = if pad_p >= 1 { md((pad_p as i64) * mod_pow(z, (pad_p - 1) as i64)) } else { 0 };
    let zp2 = if pad_p >= 2 { md((pad_p as i64) * ((pad_p - 1) as i64) * mod_pow(z, (pad_p - 2) as i64)) } else { 0 };

    let mut xmat = vec![vec![0i64; n]; n];
    for r in 0..n { for c in 0..n { xmat[r][c] = x_z[r * n + c]; } }
    let f_inner = perm_ryser(&xmat);
    let f_tot = md(zp * f_inner);
    if f_tot == 0 { return None; }
    let inv_f = inv(f_tot);
    let inv_f2 = md(inv_f * inv_f);

    let mut g_in = vec![0i64; n2];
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
            g_in[r1 * n + c1] = perm_ryser(&sub1);
        }
    }
    let mut h_in = vec![vec![0i64; n2]; n2];
    let mut sub2 = vec![vec![0i64; n - 2]; n - 2];
    for r1 in 0..n {
        for c1 in 0..n {
            let i1 = r1 * n + c1;
            for r2 in 0..n {
                if r2 == r1 { continue; }
                for c2 in 0..n {
                    if c2 == c1 { continue; }
                    let i2 = r2 * n + c2;
                    if i2 < i1 { continue; }
                    let mut ri = 0;
                    for r in 0..n {
                        if r == r1 || r == r2 { continue; }
                        let mut ci = 0;
                        for c in 0..n {
                            if c == c1 || c == c2 { continue; }
                            sub2[ri][ci] = xmat[r][c];
                            ci += 1;
                        }
                        ri += 1;
                    }
                    let val = if n == 2 { 1 } else { perm_ryser(&sub2) };
                    h_in[i1][i2] = val; h_in[i2][i1] = val;
                }
            }
        }
    }
    let mut grad = vec![0i64; nv];
    for i in 0..n2 { grad[i] = md(zp * g_in[i]); }
    grad[n2] = md(zp1 * f_inner);

    let mut h = vec![vec![0i64; nv]; nv];
    for i in 0..n2 {
        for j in 0..n2 { h[i][j] = md(zp * h_in[i][j]); }
        h[i][n2] = md(zp1 * g_in[i]);
        h[n2][i] = h[i][n2];
    }
    h[n2][n2] = md(zp2 * f_inner);

    let mut lh = vec![vec![0i64; nv]; nv];
    for i in 0..nv {
        for j in i..nv {
            let v = md(md(f_tot * h[i][j] - grad[i] * grad[j]) * inv_f2);
            lh[i][j] = v;
            lh[j][i] = v;
        }
    }
    Some(lh)
}

// Exact Jacobi Log-Hessian of det(A_0 + sum x_i A_i):
//   H_log(det M)_{ij} = -tr(M^{-1} A_i M^{-1} A_j)   (rank-1 tr(M_i)tr(M_j) cancels identically!)
fn log_hessian_det_linear_slice(a0: &[Vec<i64>], ai: &[Vec<Vec<i64>>], x: &[i64]) -> Option<Vec<Vec<i64>>> {
    let m = a0.len();
    let nv = ai.len();
    let mut mat = a0.to_vec();
    for v in 0..nv {
        let xv = x[v];
        if xv == 0 { continue; }
        for r in 0..m {
            for c in 0..m { mat[r][c] = md(mat[r][c] + xv * ai[v][r][c]); }
        }
    }
    let m_inv = mat_inv_f101(&mat)?;
    let mut ms = Vec::with_capacity(nv);
    for v in 0..nv { ms.push(mat_mul(&m_inv, &ai[v])); }

    let mut lh = vec![vec![0i64; nv]; nv];
    for i in 0..nv {
        for j in i..nv {
            let mut tr_ij = 0i64;
            for r in 0..m {
                for c in 0..m { tr_ij = md(tr_ij + ms[i][r][c] * ms[j][c][r]); }
            }
            let val = md(-tr_ij);
            lh[i][j] = val;
            lh[j][i] = val;
        }
    }
    Some(lh)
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

struct LogHessStats {
    hrk: usize,
    crk: usize,
    cnull: usize,
    span_dim: usize,
    span_max: usize,
    v5: usize,
    p5: usize,
    v6: usize,
    p6: usize,
    p3_5: usize,
    p3_6: usize,
}

fn analyze_log_hessians(hs: &[Vec<Vec<i64>>], nv: usize, seed: u64) -> LogHessStats {
    let hrk = rank_f101(hs[0].clone(), nv);
    let mut crk = 0usize;
    if hrk == nv {
        if let Some(h0_inv) = mat_inv_f101(&hs[0]) {
            let m1 = mat_mul(&h0_inv, &hs[1]);
            let m2 = mat_mul(&h0_inv, &hs[2]);
            crk = rank_f101(mat_comm(&m1, &m2), nv);
        }
    }
    let cnull = nv.saturating_sub(crk);

    // Exact linear span dim <H_log(x)> inside Sym^2(F^nv)
    let span_max = nv * (nv + 1) / 2;
    let n_span = hs.len().min(span_max + 25);
    let mut srows = Vec::with_capacity(n_span);
    for h in &hs[0..n_span] {
        let mut r = Vec::with_capacity(span_max);
        for i in 0..nv { for j in i..nv { r.push(h[i][j]); } }
        srows.push(r);
    }
    let span_dim = rank_f101(srows, span_max);

    let mut rng = Rng::new(seed);
    let make_proj = |d: usize, rng: &mut Rng| -> (Vec<Vec<i64>>, Vec<Vec<i64>>) {
        let mut pmat = vec![vec![0i64; nv]; d];
        for i in 0..d { for j in 0..nv { pmat[i][j] = rng.f101(); } }
        let mut pt = vec![vec![0i64; d]; nv];
        for i in 0..d { for j in 0..nv { pt[j][i] = pmat[i][j]; } }
        (pmat, pt)
    };

    let eval_quad = |d: usize, rng: &mut Rng| -> (usize, usize) {
        let (pmat, pt) = make_proj(d, rng);
        let d_sym = d * (d + 1) / 2;
        let ver_cols = d_sym * (d_sym + 1) / 2;
        let mut lp = Vec::new();
        for i in 0..d { for j in (i+1)..d { lp.push((i, j)); } }
        let ld = lp.len();
        let plk_cols = ld * (ld + 1) / 2;
        let nu = hs.len().min(ver_cols + 30);
        let mut vrows = Vec::with_capacity(nu);
        let mut prows = Vec::with_capacity(nu);
        for h in &hs[0..nu] {
            let b = mat_mul(&mat_mul(&pmat, h), &pt);
            let mut bf = Vec::with_capacity(d_sym);
            for i in 0..d { for j in i..d { bf.push(b[i][j]); } }
            let mut vr = Vec::with_capacity(ver_cols);
            for a in 0..d_sym { let ba = bf[a]; for c in a..d_sym { vr.push(md(ba * bf[c])); } }
            vrows.push(vr);
            let mut pr = Vec::with_capacity(plk_cols);
            for p1 in 0..ld {
                let (i1, i2) = lp[p1];
                for p2 in p1..ld {
                    let (j1, j2) = lp[p2];
                    pr.push(md(b[i1][j1] * b[i2][j2] - b[i1][j2] * b[i2][j1]));
                }
            }
            prows.push(pr);
        }
        (rank_f101(vrows, ver_cols), rank_f101(prows, plk_cols))
    };

    let eval_plk3 = |d: usize, rng: &mut Rng| -> usize {
        let (pmat, pt) = make_proj(d, rng);
        let mut tr = Vec::new();
        for i in 0..d { for j in (i+1)..d { for k in (j+1)..d { tr.push([i, j, k]); } } }
        let td = tr.len();
        let cols = td * (td + 1) / 2;
        let nu = hs.len().min(cols + 30);
        let mut rows = Vec::with_capacity(nu);
        for h in &hs[0..nu] {
            let b = mat_mul(&mat_mul(&pmat, h), &pt);
            let mut row = Vec::with_capacity(cols);
            for t1 in 0..td {
                let r = tr[t1];
                for t2 in t1..td { row.push(det3_f101(&b, r, tr[t2])); }
            }
            rows.push(row);
        }
        rank_f101(rows, cols)
    };

    let (v5, p5) = eval_quad(5, &mut rng);
    let (v6, p6) = eval_quad(6, &mut rng);
    let p3_5 = eval_plk3(5, &mut rng);
    let p3_6 = eval_plk3(6, &mut rng);

    LogHessStats { hrk, crk, cnull, span_dim, span_max, v5, p5, v6, p6, p3_5, p3_6 }
}

fn sample_det_log_hessians(nv: usize, m: usize, affine: bool, n_samples: usize, seed: u64) -> Vec<Vec<Vec<i64>>> {
    let mut rng = Rng::new(seed);
    let mut a0 = vec![vec![0i64; m]; m];
    if affine { for r in 0..m { for c in 0..m { a0[r][c] = rng.f101(); } } }
    let mut ai = vec![vec![vec![0i64; m]; m]; nv];
    for v in 0..nv { for r in 0..m { for c in 0..m { ai[v][r][c] = rng.f101(); } } }
    let mut hs = Vec::with_capacity(n_samples);
    while hs.len() < n_samples {
        let x: Vec<i64> = (0..nv).map(|_| rng.nz()).collect();
        if let Some(h) = log_hessian_det_linear_slice(&a0, &ai, &x) { hs.push(h); }
    }
    hs
}

// =========================================================================
// PART B: JOINT (J_4, J_5) CORANK-2 SCHUR-COMPLEMENT COUPLING (EXACT AD!)
// =========================================================================

// Exact matrix automatic differentiation for Corank-2 (J_4, J_5) over F_101:
//   J_4(x) = det(B(x) C(x))
//   J_5(x) = tr(D(x)) * det(B(x) C(x)) - tr(adj(B(x) C(x)) * B(x) D(x) C(x))
// d_mode: 0 = full general D_{rxr}(x), 1 = diagonal D_{rxr}(x), 2 = rank-1 D = u(x) v(x)^T? (linear: tr(D)+sparse)
struct Corank2SchurPencil {
    nv: usize,
    r: usize,
    // b_v[v][2][r], c_v[v][r][2], d_v[v][r][r]
    b_v: Vec<Vec<Vec<i64>>>,
    c_v: Vec<Vec<Vec<i64>>>,
    d_v: Vec<Vec<Vec<i64>>>,
    tr_d_v: Vec<i64>,
}

impl Corank2SchurPencil {
    fn random(nv: usize, m: usize, srk: usize, diag_d: bool, seed: u64) -> Self {
        let mut rng = Rng::new(seed);
        let r = m.saturating_sub(2).max(2);
        let k_eff = srk.min(nv).max(1);
        let mut basis = vec![vec![0i64; nv]; k_eff];
        if k_eff == nv { for i in 0..nv { basis[i][i] = 1; } }
        else { for i in 0..k_eff { for j in 0..nv { basis[i][j] = rng.f101(); } } }
        let mk_lin = |rng: &mut Rng| -> Vec<i64> {
            let mut out = vec![0i64; nv];
            for bi in 0..k_eff {
                let coef = rng.f101();
                if coef == 0 { continue; }
                for v in 0..nv { out[v] = md(out[v] + coef * basis[bi][v]); }
            }
            out
        };
        let mut b_v = vec![vec![vec![0i64; r]; 2]; nv];
        let mut c_v = vec![vec![vec![0i64; 2]; r]; nv];
        let mut d_v = vec![vec![vec![0i64; r]; r]; nv];
        for a in 0..2 { for j in 0..r { let l = mk_lin(&mut rng); for v in 0..nv { b_v[v][a][j] = l[v]; } } }
        for j in 0..r { for b in 0..2 { let l = mk_lin(&mut rng); for v in 0..nv { c_v[v][j][b] = l[v]; } } }
        for i in 0..r {
            for j in 0..r {
                if diag_d && i != j { continue; }
                let l = mk_lin(&mut rng);
                for v in 0..nv { d_v[v][i][j] = l[v]; }
            }
        }
        let mut tr_d_v = vec![0i64; nv];
        for v in 0..nv {
            let mut t = 0i64;
            for i in 0..r { t = md(t + d_v[v][i][i]); }
            tr_d_v[v] = t;
        }
        Self { nv, r, b_v, c_v, d_v, tr_d_v }
    }

    // Exact (grad J_4(x), grad J_5(x)) at x in F_101^nv!
    fn grad_j4_j5(&self, x: &[i64]) -> (Vec<i64>, Vec<i64>) {
        let nv = self.nv;
        let r = self.r;
        let mut b = vec![vec![0i64; r]; 2];
        let mut c = vec![vec![0i64; 2]; r];
        let mut d = vec![vec![0i64; r]; r];
        let mut tr_d = 0i64;
        for v in 0..nv {
            let xv = x[v];
            if xv == 0 { continue; }
            tr_d = md(tr_d + xv * self.tr_d_v[v]);
            for a in 0..2 { for j in 0..r { b[a][j] = md(b[a][j] + xv * self.b_v[v][a][j]); } }
            for j in 0..r { for k in 0..2 { c[j][k] = md(c[j][k] + xv * self.c_v[v][j][k]); } }
            for i in 0..r { for j in 0..r { d[i][j] = md(d[i][j] + xv * self.d_v[v][i][j]); } }
        }
        // Q = B C (2x2), DC = D C (rx2), BD = B D (2xr), R = B D C (2x2)
        let q = mat_mul(&b, &c);
        let dc = mat_mul(&d, &c);
        let bd = mat_mul(&b, &d);
        let rmat = mat_mul(&bd, &c);

        let det_q = md(q[0][0] * q[1][1] - q[0][1] * q[1][0]);
        let adj_q = [[q[1][1], md(-q[0][1])], [md(-q[1][0]), q[0][0]]];

        let mut g4 = vec![0i64; nv];
        let mut g5 = vec![0i64; nv];
        for v in 0..nv {
            // Q_v = B_v C + B C_v (2x2)
            let mut qv = [[0i64; 2]; 2];
            for a in 0..2 {
                for k in 0..2 {
                    let mut acc = 0i64;
                    for j in 0..r {
                        acc += self.b_v[v][a][j] * c[j][k] + b[a][j] * self.c_v[v][j][k];
                    }
                    qv[a][k] = md(acc);
                }
            }
            // d_v J_4 = tr(adj(Q) * Q_v)
            let dj4 = md(
                adj_q[0][0] * qv[0][0] + adj_q[0][1] * qv[1][0] +
                adj_q[1][0] * qv[0][1] + adj_q[1][1] * qv[1][1]
            );
            g4[v] = dj4;

            // R_v = B_v (D C) + B D_v C + (B D) C_v (2x2)
            // First compute D_v * C (r x 2)
            let mut dvc = vec![[0i64; 2]; r];
            for i in 0..r {
                let mut s0 = 0i64; let mut s1 = 0i64;
                for j in 0..r {
                    let dvij = self.d_v[v][i][j];
                    if dvij != 0 {
                        s0 += dvij * c[j][0];
                        s1 += dvij * c[j][1];
                    }
                }
                dvc[i][0] = md(s0); dvc[i][1] = md(s1);
            }
            let mut rv = [[0i64; 2]; 2];
            for a in 0..2 {
                for k in 0..2 {
                    let mut acc = 0i64;
                    for j in 0..r {
                        acc += self.b_v[v][a][j] * dc[j][k]
                             + b[a][j] * dvc[j][k]
                             + bd[a][j] * self.c_v[v][j][k];
                    }
                    rv[a][k] = md(acc);
                }
            }
            // adj(Q_v)
            let adj_qv = [[qv[1][1], md(-qv[0][1])], [md(-qv[1][0]), qv[0][0]]];
            let tr_adjqv_r = md(
                adj_qv[0][0] * rmat[0][0] + adj_qv[0][1] * rmat[1][0] +
                adj_qv[1][0] * rmat[0][1] + adj_qv[1][1] * rmat[1][1]
            );
            let tr_adjq_rv = md(
                adj_q[0][0] * rv[0][0] + adj_q[0][1] * rv[1][0] +
                adj_q[1][0] * rv[0][1] + adj_q[1][1] * rv[1][1]
            );
            g5[v] = md(self.tr_d_v[v] * det_q + tr_d * dj4 - tr_adjqv_r - tr_adjq_rv);
        }
        (g4, g5)
    }
}

// Generic exact (j4_stab, j4_orb, j5_stab, j5_orb, joint_stab, joint_orb) from gradient oracle!
fn joint_stabilizer_from_grads<F>(nv: usize, seed: u64, grad_fn: F) -> (usize, usize, usize, usize, usize, usize)
where
    F: Fn(&[i64]) -> (Vec<i64>, Vec<i64>),
{
    let n2 = nv * nv;
    let n_pts = n2 + 25;
    let mut rng = Rng::new(seed);
    let mut m4 = vec![vec![0i64; n_pts]; n2];
    let mut m5 = vec![vec![0i64; n_pts]; n2];
    let mut m45 = vec![vec![0i64; 2 * n_pts]; n2];

    for s in 0..n_pts {
        let x: Vec<i64> = (0..nv).map(|_| rng.nz()).collect();
        let (g4, g5) = grad_fn(&x);
        for i in 0..nv {
            let g4i = g4[i];
            let g5i = g5[i];
            let base = i * nv;
            for j in 0..nv {
                let v4 = md(x[j] * g4i);
                let v5 = md(x[j] * g5i);
                m4[base + j][s] = v4;
                m5[base + j][s] = v5;
                m45[base + j][s] = v4;
                m45[base + j][n_pts + s] = v5;
            }
        }
    }
    let orb4 = rank_f101(m4, n_pts);
    let orb5 = rank_f101(m5, n_pts);
    let orb45 = rank_f101(m45, 2 * n_pts);
    (n2 - orb4, orb4, n2 - orb5, orb5, n2 - orb45, orb45)
}

// Baseline 1: (1 + z) * Perm_4(X) in N=17 vars -> J_4 = Perm_4(X), J_5 = z * Perm_4(X)
fn grad_padded1_perm4(x_z: &[i64]) -> (Vec<i64>, Vec<i64>) {
    let z = x_z[16];
    let mut xmat = vec![vec![0i64; 4]; 4];
    for r in 0..4 { for c in 0..4 { xmat[r][c] = x_z[r * 4 + c]; } }
    let f = perm_ryser(&xmat);
    let mut g4 = vec![0i64; 17];
    let mut g5 = vec![0i64; 17];
    let mut sub = vec![vec![0i64; 3]; 3];
    for r1 in 0..4 {
        for c1 in 0..4 {
            let mut ri = 0;
            for r in 0..4 {
                if r == r1 { continue; }
                let mut ci = 0;
                for c in 0..4 {
                    if c == c1 { continue; }
                    sub[ri][ci] = xmat[r][c];
                    ci += 1;
                }
                ri += 1;
            }
            let dv = perm_ryser(&sub);
            g4[r1 * 4 + c1] = dv;
            g5[r1 * 4 + c1] = md(z * dv);
        }
    }
    g5[16] = f;
    (g4, g5)
}

// Baseline 2: Perm_5(E_{55} + X) in N=24 vars (entry (4,4) is 1, other 24 entries are variables!):
//   J_4 = Perm_4(X_{0..4, 0..4}),  J_5 = Perm_5(X with X_{4,4}=0)
fn grad_perm5_at_e55(x24: &[i64]) -> (Vec<i64>, Vec<i64>) {
    let mut mat = vec![vec![0i64; 5]; 5];
    let mut idx = 0;
    let mut pos = vec![(0usize, 0usize); 24];
    for r in 0..5 {
        for c in 0..5 {
            if r == 4 && c == 4 { continue; }
            mat[r][c] = x24[idx];
            pos[idx] = (r, c);
            idx += 1;
        }
    }
    let mut x4 = vec![vec![0i64; 4]; 4];
    for r in 0..4 { for c in 0..4 { x4[r][c] = mat[r][c]; } }
    let mut g4 = vec![0i64; 24];
    let mut g5 = vec![0i64; 24];
    let mut sub3 = vec![vec![0i64; 3]; 3];
    let mut sub4 = vec![vec![0i64; 4]; 4];
    for v in 0..24 {
        let (r1, c1) = pos[v];
        // dJ_4: nonzero only for r1 < 4 && c1 < 4
        if r1 < 4 && c1 < 4 {
            let mut ri = 0;
            for r in 0..4 {
                if r == r1 { continue; }
                let mut ci = 0;
                for c in 0..4 {
                    if c == c1 { continue; }
                    sub3[ri][ci] = x4[r][c];
                    ci += 1;
                }
                ri += 1;
            }
            g4[v] = perm_ryser(&sub3);
        }
        // dJ_5: Perm_4 of 5x5 matrix (with mat[4][4]=0) without row r1, col c1
        let mut ri = 0;
        for r in 0..5 {
            if r == r1 { continue; }
            let mut ci = 0;
            for c in 0..5 {
                if c == c1 { continue; }
                sub4[ri][ci] = mat[r][c];
                ci += 1;
            }
            ri += 1;
        }
        g5[v] = perm_ryser(&sub4);
    }
    (g4, g5)
}

fn main() {
    let args: Vec<String> = env::args().collect();

    // Active CLI query mode for Holiday /v2/unified/epistemic:
    //   --query-r3 <m> <srk_or_diag> [mode=joint20|joint20diag|joint17|logdet10] [seed=777]
    if args.len() >= 4 && args[1] == "--query-r3" {
        let m: usize = args[2].parse().unwrap_or(6).clamp(4, 14);
        let srk: usize = args[3].parse().unwrap_or(16).clamp(6, 24);
        let mode = args.get(4).map(|s| s.as_str()).unwrap_or("joint20diag");
        let seed: u64 = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(777);

        if mode == "logdet10" {
            let hs = sample_det_log_hessians(10, m, srk % 2 == 1, 270, seed);
            let st = analyze_log_hessians(&hs, 10, seed + 101);
            println!(
                "{{\"mode\":\"logdet10\",\"m\":{},\"param\":{},\"log_hrk\":{},\"log_crk\":{},\"log_cnull\":{},\"log_span\":{},\"log_v5\":{},\"log_v6\":{},\"log_p6\":{},\"log_p3_6\":{}}}",
                m, srk, st.hrk, st.crk, st.cnull, st.span_dim, st.v5, st.v6, st.p6, st.p3_6
            );
            return;
        }
        let nv = if mode == "joint17" { 17 } else { 20 };
        let diag_d = mode == "joint20diag";
        let pencil = Corank2SchurPencil::random(nv, m, srk.min(nv), diag_d, seed);
        let (s4, o4, s5, o5, s45, o45) = joint_stabilizer_from_grads(nv, seed + 19, |x| pencil.grad_j4_j5(x));
        println!(
            "{{\"mode\":\"{}\",\"m\":{},\"r\":{},\"slice_rank\":{},\"n_vars\":{},\"j4_stab\":{},\"j4_orb\":{},\"j5_stab\":{},\"j5_orb\":{},\"joint_stab\":{},\"joint_orb\":{}}}",
            mode, m, m - 2, srk.min(nv), nv, s4, o4, s5, o5, s45, o45
        );
        return;
    }

    let t0 = Instant::now();
    println!("=== ROUND 3: PADDING-DECOUPLED LOG-HESSIAN GEOMETRY & JOINT (J_4, J_5) CORANK-2 COUPLING (F_101) ===");

    // ---------------------------------------------------------------------
    // PART A: EXACT PADDING-DECOUPLED LOG-HESSIAN GEOMETRY
    // ---------------------------------------------------------------------
    println!("\n--- PART A: EXACT LOG-HESSIAN H_log(f) = (f*H - g*g^T)/f^2 (ZERO JET TRUNCATION!) ---");
    println!("Model                       |  N |  m | hrk | crk | cnull |  span/max | v5/120 | p5/50 | v6/231 | p6/105 | p3_5/50 | p3_6/175");
    let n_samp = 270usize;

    let print_lh = |label: &str, nv: usize, m: usize, st: &LogHessStats, extra: &str| {
        println!(
            "{:27} | {:2} | {:2} | {:3} | {:3} | {:5} | {:4}/{:4} | {:6} | {:5} | {:6} | {:6} | {:7} | {:8}{}",
            label, nv, m, st.hrk, st.crk, st.cnull, st.span_dim, st.span_max, st.v5, st.p5, st.v6, st.p6, st.p3_5, st.p3_6, extra
        );
    };

    // A1: Perm_3 vs Det_3 (N=9)
    {
        let mut rng = Rng::new(3003);
        let mut hs_p = Vec::new();
        while hs_p.len() < n_samp {
            let x: Vec<i64> = (0..9).map(|_| rng.nz()).collect();
            if let Some(h) = log_hessian_perm_n(&x, 3) { hs_p.push(h); }
        }
        let st_p = analyze_log_hessians(&hs_p, 9, 4003);
        print_lh("Perm_3 (Log-Hess)", 9, 3, &st_p, "");

        let a0 = vec![vec![0i64; 3]; 3];
        let mut ai = vec![vec![vec![0i64; 3]; 3]; 9];
        for r in 0..3 { for c in 0..3 { ai[r*3+c][r][c] = 1; } }
        let mut hs_d = Vec::new();
        while hs_d.len() < n_samp {
            let x: Vec<i64> = (0..9).map(|_| rng.nz()).collect();
            if let Some(h) = log_hessian_det_linear_slice(&a0, &ai, &x) { hs_d.push(h); }
        }
        let st_d = analyze_log_hessians(&hs_d, 9, 4003);
        print_lh("Det_3  (Log-Hess)", 9, 3, &st_d, "");
    }

    // A2: z^4 * Perm_3 vs exact Grenet 7x7 Det_7 (N=10): verify 100% Log-Hessian match AND exact X-z zero block!
    {
        let (ga0, gai) = build_grenet_7x7();
        let mut rng = Rng::new(7777);
        let mut hs_pad = Vec::with_capacity(n_samp);
        let mut hs_gr = Vec::with_capacity(n_samp);
        let mut exact_eq = 0usize;
        let mut xz_zero_ok = 0usize;
        while hs_gr.len() < n_samp {
            let x: Vec<i64> = (0..10).map(|_| rng.nz()).collect();
            if let Some(hg) = log_hessian_det_linear_slice(&ga0, &gai, &x) {
                if let Some(hp) = log_hessian_padded_perm_n(&x, 3, 4) {
                    if hg == hp { exact_eq += 1; }
                    let mut xz_all_zero = true;
                    for i in 0..9 { if hg[i][9] != 0 || hg[9][i] != 0 { xz_all_zero = false; } }
                    if xz_all_zero { xz_zero_ok += 1; }
                    hs_pad.push(hp);
                    hs_gr.push(hg);
                }
            }
        }
        let st1 = analyze_log_hessians(&hs_pad, 10, 4010);
        let st2 = analyze_log_hessians(&hs_gr, 10, 4010);
        print_lh("z^4 * Perm_3 (N=10)", 10, 7, &st1, "");
        print_lh("Grenet 7x7 Det_7 (N=10)", 10, 7, &st2, &format!("  (eq {}/{}, Xz=0: {}/{})", exact_eq, n_samp, xz_zero_ok, n_samp));
    }

    // A3: Homog & Affine GenLin Det_m (N=10, m=4,5,6,7,8,10)
    for &affine in &[false, true] {
        let tag = if affine { "aff" } else { "hom" };
        for &m in &[4usize, 5, 6, 7, 8, 10] {
            let hs = sample_det_log_hessians(10, m, affine, n_samp, 5000 + (m as u64)*31 + if affine { 500 } else { 0 });
            let st = analyze_log_hessians(&hs, 10, 4010);
            print_lh(&format!("GenLin Det_{} ({}, N=10)", m, tag), 10, m, &st, "");
        }
    }

    // A4: Perm_4 vs Det_4 (N=16) and z^p * Perm_4 (p=2,4,8, N=17) vs GenLin Det_m (N=16, m=4..16)
    {
        let mut rng = Rng::new(3004);
        let mut hs_p = Vec::new();
        while hs_p.len() < n_samp {
            let x: Vec<i64> = (0..16).map(|_| rng.nz()).collect();
            if let Some(h) = log_hessian_perm_n(&x, 4) { hs_p.push(h); }
        }
        let st_p = analyze_log_hessians(&hs_p, 16, 4016);
        print_lh("Perm_4 (Log-Hess)", 16, 4, &st_p, "");

        let a0 = vec![vec![0i64; 4]; 4];
        let mut ai = vec![vec![vec![0i64; 4]; 4]; 16];
        for r in 0..4 { for c in 0..4 { ai[r*4+c][r][c] = 1; } }
        let mut hs_d = Vec::new();
        while hs_d.len() < n_samp {
            let x: Vec<i64> = (0..16).map(|_| rng.nz()).collect();
            if let Some(h) = log_hessian_det_linear_slice(&a0, &ai, &x) { hs_d.push(h); }
        }
        let st_d = analyze_log_hessians(&hs_d, 16, 4016);
        print_lh("Det_4  (Log-Hess)", 16, 4, &st_d, "");

        for &pad_p in &[2usize, 4, 8] {
            let mut hs_pad = Vec::new();
            let mut xz_zero = 0usize;
            while hs_pad.len() < n_samp {
                let x: Vec<i64> = (0..17).map(|_| rng.nz()).collect();
                if let Some(h) = log_hessian_padded_perm_n(&x, 4, pad_p) {
                    if (0..16).all(|i| h[i][16] == 0) { xz_zero += 1; }
                    hs_pad.push(h);
                }
            }
            let st_pad = analyze_log_hessians(&hs_pad, 17, 4017);
            print_lh(&format!("z^{} * Perm_4 (N=17)", pad_p), 17, 4 + pad_p, &st_pad, &format!("  (Xz=0: {}/{})", xz_zero, n_samp));
        }
    }

    for &m in &[4usize, 5, 6, 7, 8, 10, 12, 16] {
        let hs = sample_det_log_hessians(16, m, false, n_samp, 6000 + (m as u64)*37);
        let st = analyze_log_hessians(&hs, 16, 4016);
        print_lh(&format!("GenLin Det_{} (hom, N=16)", m), 16, m, &st, "");
    }

    // A5: Perm_5 vs Det_5 (N=25) vs GenLin Det_m (N=25: m=5, 6, 8, 10, 12)
    {
        let n_samp25 = 350usize; // > C(26,2)=325 so exact span_dim is measured!
        let mut rng = Rng::new(3005);
        let mut hs_p = Vec::new();
        while hs_p.len() < n_samp25 {
            let x: Vec<i64> = (0..25).map(|_| rng.nz()).collect();
            if let Some(h) = log_hessian_perm_n(&x, 5) { hs_p.push(h); }
        }
        let st_p = analyze_log_hessians(&hs_p, 25, 4025);
        print_lh("Perm_5 (Log-Hess)", 25, 5, &st_p, "");

        let a0 = vec![vec![0i64; 5]; 5];
        let mut ai = vec![vec![vec![0i64; 5]; 5]; 25];
        for r in 0..5 { for c in 0..5 { ai[r*5+c][r][c] = 1; } }
        let mut hs_d = Vec::new();
        while hs_d.len() < n_samp25 {
            let x: Vec<i64> = (0..25).map(|_| rng.nz()).collect();
            if let Some(h) = log_hessian_det_linear_slice(&a0, &ai, &x) { hs_d.push(h); }
        }
        let st_d = analyze_log_hessians(&hs_d, 25, 4025);
        print_lh("Det_5  (Log-Hess)", 25, 5, &st_d, "");

        for &m in &[5usize, 6, 8, 10, 12] {
            let hs = sample_det_log_hessians(25, m, false, n_samp25, 7000 + (m as u64)*41);
            let st = analyze_log_hessians(&hs, 25, 4025);
            print_lh(&format!("GenLin Det_{} (hom, N=25)", m), 25, m, &st, "");
        }
    }

    // ---------------------------------------------------------------------
    // PART B: JOINT (J_4, J_5) CORANK-2 SCHUR-COMPLEMENT COUPLING
    // ---------------------------------------------------------------------
    println!("\n--- PART B: JOINT (J_4, J_5) CORANK-2 SCHUR-COMPLEMENT STABILIZER & ORBIT DIM ---");
    println!("Model                       |  N |  m | r | srk | j4_stab | j4_orb | j5_stab | j5_orb | jnt_stab | jnt_orb");

    // Baselines
    {
        let (s4, o4, s5, o5, s45, o45) = joint_stabilizer_from_grads(17, 8001, grad_padded1_perm4);
        println!("{:27} | {:2} | {:2} | - |  17 | {:7} | {:6} | {:7} | {:6} | {:8} | {:7}",
                 "(1+z)*Perm_4 (N=17)", 17, 5, s4, o4, s5, o5, s45, o45);

        let (s4, o4, s5, o5, s45, o45) = joint_stabilizer_from_grads(24, 8002, grad_perm5_at_e55);
        println!("{:27} | {:2} | {:2} | - |  24 | {:7} | {:6} | {:7} | {:6} | {:8} | {:7}",
                 "Perm_5(E55+X) (N=24)", 24, 5, s4, o4, s5, o5, s45, o45);
    }

    // Corank-2 (J_4, J_5) with GENERAL D_{rxr} AND DIAGONAL D_{rxr} across N=17, 20, 24!
    for &(nv, m, srk, diag_d, label) in &[
        (17usize, 4usize, 17usize, false, "C2-GenD  Det_4 (N=17)"),
        (17, 5, 17, false, "C2-GenD  Det_5 (N=17)"),
        (17, 6, 17, false, "C2-GenD  Det_6 (N=17)"),
        (17, 7, 17, false, "C2-GenD  Det_7 (N=17)"),
        (17, 8, 17, false, "C2-GenD  Det_8 (N=17)"),
        (20, 4, 20, false, "C2-GenD  Det_4 (N=20)"),
        (20, 5, 20, false, "C2-GenD  Det_5 (N=20)"),
        (20, 6, 20, false, "C2-GenD  Det_6 (N=20)"),
        (20, 7, 20, false, "C2-GenD  Det_7 (N=20)"),
        (20, 8, 20, false, "C2-GenD  Det_8 (N=20)"),
        (20, 4, 20, true,  "C2-DiagD Det_4 (N=20)"),
        (20, 5, 20, true,  "C2-DiagD Det_5 (N=20)"),
        (20, 6, 20, true,  "C2-DiagD Det_6 (N=20)"),
        (20, 7, 20, true,  "C2-DiagD Det_7 (N=20)"),
        (20, 8, 20, true,  "C2-DiagD Det_8 (N=20)"),
        (24, 4, 24, false, "C2-GenD  Det_4 (N=24)"),
        (24, 5, 24, false, "C2-GenD  Det_5 (N=24)"),
        (24, 6, 24, false, "C2-GenD  Det_6 (N=24)"),
        (24, 7, 24, false, "C2-GenD  Det_7 (N=24)"),
        (24, 8, 24, false, "C2-GenD  Det_8 (N=24)"),
        (24, 10, 24, false,"C2-GenD  Det_10(N=24)"),
        (24, 4, 24, true,  "C2-DiagD Det_4 (N=24)"),
        (24, 5, 24, true,  "C2-DiagD Det_5 (N=24)"),
        (24, 6, 24, true,  "C2-DiagD Det_6 (N=24)"),
        (24, 7, 24, true,  "C2-DiagD Det_7 (N=24)"),
        (24, 8, 24, true,  "C2-DiagD Det_8 (N=24)"),
    ] {
        let seed = 85000 + (nv as u64)*97 + (m as u64)*31 + if diag_d { 777 } else { 0 };
        let pencil = Corank2SchurPencil::random(nv, m, srk, diag_d, seed);
        let (s4, o4, s5, o5, s45, o45) = joint_stabilizer_from_grads(nv, seed + 13, |x| pencil.grad_j4_j5(x));
        println!("{:27} | {:2} | {:2} | {:1} | {:3} | {:7} | {:6} | {:7} | {:6} | {:8} | {:7}",
                 label, nv, m, m - 2, srk, s4, o4, s5, o5, s45, o45);
    }

    println!("\nDone in {:.2}s", t0.elapsed().as_secs_f64());
}
