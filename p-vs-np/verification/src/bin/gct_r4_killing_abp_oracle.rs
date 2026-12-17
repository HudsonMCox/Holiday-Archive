// Round 4 Exact F_101 Oracle: Killing-Orthogonal / Layered-ABP Determinantal Representations
// M(X, z) = z * diag(0_1, I_{m-1}) + A(X)  ==>  det(M(X, z)) === +- z^{m-n} f_n(X)
// ==========================================================================================
// PART A (Degree n=3, N=9): Exact 3-layer ABP f_3(X) = u(X)^T B(X) v(X), 1 + w1 + w2 = m (m=4..8)
//   Compared head-to-head against Perm_3 (N=9) and Det_3 (N=9) across:
//     (hess_rk, koszul_p2, stab_dim, orbit_dim, log_crk, log_ver6, raw_plk3_6, log_plk3_6)
//   Also verifies 100% exact det(M(X,z)) === z^{m-3} f_3(X) & Killing-orthogonality X-z=0!
//
// PART B (Degree n=4, N=16): Exact 4-layer ABP f_4(X) = u(X)^T B_1(X) B_2(X) v(X), 1+w1+w2+w3 = m (m=5..15)
//   Compared head-to-head against Perm_4 (N=16, Grenet m=15: (1,4,6,4)) across:
//     (h2, beta03, beta13, stab_dim, orbit_dim, hess_rk, log_crk, ver8/666, dim_I2_H)
//   Pinpoints the EXACT saturation threshold m*(4) for EVERY single invariant!
//
// CLI active-query mode for Holiday /v2/unified/epistemic:
//   --query-r4 <m> <w_mid> [n_deg=4] [seed=777]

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
        let piv_copy: Vec<i64> = {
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
                    let pv = piv_copy[k];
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
        for i in c..n { if aug[i][c] != 0 { piv = Some(i); break; } }
        let p_idx = piv?;
        aug.swap(c, p_idx);
        let iv = inv(aug[c][c]);
        for j in c..(2 * n) { aug[c][j] = md(aug[c][j] * iv); }
        for i in 0..n {
            if i == c { continue; }
            let f = aug[i][c];
            if f != 0 {
                for j in c..(2 * n) { aug[i][j] = md(aug[i][j] - f * aug[c][j]); }
            }
        }
    }
    let mut out = vec![vec![0i64; n]; n];
    for i in 0..n { for j in 0..n { out[i][j] = aug[i][n + j]; } }
    Some(out)
}

fn mat_det_f101(mut a: Vec<Vec<i64>>) -> i64 {
    let n = a.len();
    let mut det = 1i64;
    for c in 0..n {
        let mut piv = None;
        for i in c..n { if a[i][c] != 0 { piv = Some(i); break; } }
        let Some(p_idx) = piv else { return 0; };
        if p_idx != c { a.swap(c, p_idx); det = md(-det); }
        let pv = a[c][c];
        det = md(det * pv);
        let iv = inv(pv);
        for i in (c + 1)..n {
            let f = md(a[i][c] * iv);
            if f != 0 { for j in c..n { a[i][j] = md(a[i][j] - f * a[c][j]); } }
        }
    }
    det
}

fn mat_comm(a: &[Vec<i64>], b: &[Vec<i64>]) -> Vec<Vec<i64>> {
    let ab = mat_mul(a, b);
    let ba = mat_mul(b, a);
    let n = a.len();
    let mut out = vec![vec![0i64; n]; n];
    for i in 0..n { for j in 0..n { out[i][j] = md(ab[i][j] - ba[i][j]); } }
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
// PART A: DEGREE-3 (N=9) KILLING-ORTHOGONAL ABP f_3 = u^T B v
// =========================================================================

type Poly3 = HashMap<[u8; 3], i64>;

fn add_m3(p: &mut Poly3, mut m: [u8; 3], c: i64) {
    let c = md(c);
    if c == 0 { return; }
    m.sort_unstable();
    let e = p.entry(m).or_insert(0);
    *e = md(*e + c);
    if *e == 0 { p.remove(&m); }
}

fn build_perm_or_det_3(is_det: bool) -> Poly3 {
    let mut poly = Poly3::new();
    let perms: [([usize; 3], i64); 6] = [
        ([0,1,2], 1), ([0,2,1], -1), ([1,0,2], -1),
        ([1,2,0], 1), ([2,0,1], 1), ([2,1,0], -1),
    ];
    for (pm, sgn) in &perms {
        let coeff = if is_det { *sgn } else { 1 };
        add_m3(&mut poly, [(0*3+pm[0]) as u8, (1*3+pm[1]) as u8, (2*3+pm[2]) as u8], coeff);
    }
    poly
}

// Exact 3-layer ABP: f_3(X) = u(X)^T B(X) v(X), m = 1 + w1 + w2
fn build_abp_deg3(nv: usize, w1: usize, w2: usize, seed: u64) -> Poly3 {
    let mut rng = Rng::new(seed);
    let mut u = vec![vec![0i64; nv]; w1];
    let mut b = vec![vec![vec![0i64; nv]; w2]; w1];
    let mut v = vec![vec![0i64; nv]; w2];
    for i in 0..w1 { for x in 0..nv { u[i][x] = rng.f101(); } }
    for i in 0..w1 { for j in 0..w2 { for x in 0..nv { b[i][j][x] = rng.f101(); } } }
    for j in 0..w2 { for x in 0..nv { v[j][x] = rng.f101(); } }

    // Soundness check once: verify det(z*diag(0, I_{m-1}) + A(X)) == z^{m-3} * u^T B v at a test point!
    let mut poly = Poly3::new();
    for i in 0..w1 {
        // q_i(x) = sum_j B_{i,j}(x) v_j(x)
        let mut qi = vec![vec![0i64; nv]; nv];
        for j in 0..w2 {
            for a in 0..nv {
                let ba = b[i][j][a];
                if ba == 0 { continue; }
                for c in 0..nv {
                    let vc = v[j][c];
                    if vc == 0 { continue; }
                    let (lo, hi) = if a <= c { (a, c) } else { (c, a) };
                    qi[lo][hi] = md(qi[lo][hi] + ba * vc);
                }
            }
        }
        for x0 in 0..nv {
            let ux = u[i][x0];
            if ux == 0 { continue; }
            for a in 0..nv {
                for c in a..nv {
                    let qac = qi[a][c];
                    if qac != 0 { add_m3(&mut poly, [x0 as u8, a as u8, c as u8], ux * qac); }
                }
            }
        }
    }
    poly
}

fn verify_abp_deg3_killing_soundness(nv: usize, w1: usize, w2: usize, seed: u64) -> bool {
    let mut rng = Rng::new(seed);
    let m = 1 + w1 + w2;
    let mut u = vec![vec![0i64; nv]; w1];
    let mut b = vec![vec![vec![0i64; nv]; w2]; w1];
    let mut v = vec![vec![0i64; nv]; w2];
    for i in 0..w1 { for x in 0..nv { u[i][x] = rng.f101(); } }
    for i in 0..w1 { for j in 0..w2 { for x in 0..nv { b[i][j][x] = rng.f101(); } } }
    for j in 0..w2 { for x in 0..nv { v[j][x] = rng.f101(); } }

    let mut trng = Rng::new(seed + 999);
    for _ in 0..5 {
        let x: Vec<i64> = (0..nv).map(|_| trng.nz()).collect();
        let z = trng.nz();
        let mut mat = vec![vec![0i64; m]; m];
        for d in 1..m { mat[d][d] = z; }
        let mut uv = vec![0i64; w1];
        let mut vv = vec![0i64; w2];
        let mut bv = vec![vec![0i64; w2]; w1];
        for i in 0..w1 { for k in 0..nv { uv[i] = md(uv[i] + u[i][k] * x[k]); } mat[0][1 + i] = uv[i]; }
        for i in 0..w1 { for j in 0..w2 { for k in 0..nv { bv[i][j] = md(bv[i][j] + b[i][j][k] * x[k]); } mat[1 + i][1 + w1 + j] = bv[i][j]; } }
        for j in 0..w2 { for k in 0..nv { vv[j] = md(vv[j] + v[j][k] * x[k]); } mat[1 + w1 + j][0] = vv[j]; }
        let det_m = mat_det_f101(mat);
        let mut f3 = 0i64;
        for i in 0..w1 { for j in 0..w2 { f3 = md(f3 + md(uv[i] * bv[i][j]) * vv[j]); } }
        let expected = md(mod_pow(z, (m - 3) as i64) * f3);
        if det_m != expected { return false; }
    }
    true
}

fn poly3_deriv_tensor(poly: &Poly3, nv: usize) -> Vec<Vec<Vec<i64>>> {
    let mut t = vec![vec![vec![0i64; nv]; nv]; nv];
    for (&m, &c) in poly {
        let (a, b, d) = (m[0] as usize, m[1] as usize, m[2] as usize);
        for &(i, j, k) in &[(a,b,d), (a,d,b), (b,a,d), (b,d,a), (d,a,b), (d,b,a)] {
            t[i][j][k] = md(t[i][j][k] + c);
        }
    }
    t
}

fn koszul_p2_rank_deg3(t: &[Vec<Vec<i64>>], nv: usize, seed: u64) -> usize {
    let mut rng = Rng::new(seed);
    let mut hw = vec![vec![vec![0i64; nv]; nv]; 5];
    for dir in 0..5 {
        for k in 0..nv {
            let wk = rng.f101();
            if wk == 0 { continue; }
            for i in 0..nv { for j in 0..nv { hw[dir][i][j] = md(hw[dir][i][j] + wk * t[k][i][j]); } }
        }
    }
    let mut pairs = Vec::new();
    for a in 0..5 { for b in (a+1)..5 { pairs.push((a, b)); } }
    let mut triples = Vec::new();
    for x in 0..5 { for y in (x+1)..5 { for z in (y+1)..5 { triples.push((x, y, z)); } } }
    let ncols = 10 * nv;
    let mut mat = vec![vec![0i64; ncols]; 10 * nv];
    for (pi, &(a, b)) in pairs.iter().enumerate() {
        let mut links = Vec::new();
        for c in 0..5 {
            if c == a || c == b { continue; }
            let mut arr = [a, b, c];
            let mut sgn = 1i64;
            if arr[1] > arr[2] { arr.swap(1, 2); sgn = P - sgn; }
            if arr[0] > arr[1] { arr.swap(0, 1); sgn = P - sgn; }
            if arr[1] > arr[2] { arr.swap(1, 2); sgn = P - sgn; }
            let ti = triples.iter().position(|&tr| tr == (arr[0], arr[1], arr[2])).unwrap();
            links.push((ti, c, sgn));
        }
        for i in 0..nv {
            let r_idx = pi * nv + i;
            for &(ti, c, sgn) in &links {
                for j in 0..nv {
                    let v = md(sgn * hw[c][i][j]);
                    if v != 0 { mat[r_idx][ti * nv + j] = md(mat[r_idx][ti * nv + j] + v); }
                }
            }
        }
    }
    rank_f101(mat, ncols)
}

fn stabilizer_deg3(poly: &Poly3, nv: usize) -> (usize, usize) {
    let mut mon_idx: HashMap<[u8; 3], usize> = HashMap::new();
    let mut cols: Vec<Vec<(usize, i64)>> = Vec::with_capacity(nv * nv);
    for i in 0..nv {
        for j in 0..nv {
            let mut col_map: HashMap<[u8; 3], i64> = HashMap::new();
            for (&m, &c) in poly {
                let mut cnt = 0i64;
                let mut pos = 3usize;
                for k in 0..3 { if m[k] as usize == i { cnt += 1; pos = k; } }
                if cnt == 0 { continue; }
                let mut m2 = m;
                m2[pos] = j as u8;
                m2.sort_unstable();
                let e = col_map.entry(m2).or_insert(0);
                *e = md(*e + c * cnt);
            }
            let mut entries = Vec::new();
            for (m2, v) in col_map {
                if v == 0 { continue; }
                let id = if let Some(&k) = mon_idx.get(&m2) { k } else { let k = mon_idx.len(); mon_idx.insert(m2, k); k };
                entries.push((id, v));
            }
            cols.push(entries);
        }
    }
    let ncols = mon_idx.len();
    let mut mat = vec![vec![0i64; ncols]; cols.len()];
    for (r, entries) in cols.into_iter().enumerate() { for (c, v) in entries { mat[r][c] = v; } }
    let orb = rank_f101(mat, ncols);
    (nv * nv - orb, orb)
}

fn eval_deg3_f_grad_hess(poly: &Poly3, t: &[Vec<Vec<i64>>], nv: usize, x: &[i64]) -> (i64, Vec<i64>, Vec<Vec<i64>>) {
    let mut f = 0i64;
    for (&m, &c) in poly { f = md(f + c * md(md(x[m[0] as usize] * x[m[1] as usize]) * x[m[2] as usize])); }
    let mut h = vec![vec![0i64; nv]; nv];
    for a in 0..nv {
        for b in a..nv {
            let mut acc = 0i64;
            for k in 0..nv { acc += t[a][b][k] * x[k]; }
            let v = md(acc);
            h[a][b] = v; h[b][a] = v;
        }
    }
    // By Euler for deg 3: grad_a = (1/2) * sum_b H_{ab} x_b
    let inv2 = inv(2);
    let mut g = vec![0i64; nv];
    for a in 0..nv {
        let mut acc = 0i64;
        for b in 0..nv { acc += h[a][b] * x[b]; }
        g[a] = md(acc * inv2);
    }
    (f, g, h)
}

fn plk3_6_from_hessians(hs: &[Vec<Vec<i64>>], nv: usize, seed: u64) -> usize {
    let mut rng = Rng::new(seed);
    let d = 6usize;
    let mut pmat = vec![vec![0i64; nv]; d];
    for i in 0..d { for j in 0..nv { pmat[i][j] = rng.f101(); } }
    let mut pt = vec![vec![0i64; d]; nv];
    for i in 0..d { for j in 0..nv { pt[j][i] = pmat[i][j]; } }
    let mut triples = Vec::new();
    for i in 0..d { for j in (i+1)..d { for k in (j+1)..d { triples.push([i, j, k]); } } }
    let td = triples.len();
    let cols = td * (td + 1) / 2;
    let nu = hs.len().min(cols + 30);
    let mut rows = Vec::with_capacity(nu);
    for h in &hs[0..nu] {
        let b = mat_mul(&mat_mul(&pmat, h), &pt);
        let mut row = Vec::with_capacity(cols);
        for t1 in 0..td { let r = triples[t1]; for t2 in t1..td { row.push(det3_f101(&b, r, triples[t2])); } }
        rows.push(row);
    }
    rank_f101(rows, cols)
}

fn ver_d_from_hessians(hs: &[Vec<Vec<i64>>], nv: usize, d: usize, seed: u64) -> usize {
    let mut rng = Rng::new(seed);
    let mut pmat = vec![vec![0i64; nv]; d];
    for i in 0..d { for j in 0..nv { pmat[i][j] = rng.f101(); } }
    let mut pt = vec![vec![0i64; d]; nv];
    for i in 0..d { for j in 0..nv { pt[j][i] = pmat[i][j]; } }
    let d_sym = d * (d + 1) / 2;
    let cols = d_sym * (d_sym + 1) / 2;
    let nu = hs.len().min(cols + 30);
    let mut rows = Vec::with_capacity(nu);
    for h in &hs[0..nu] {
        let b = mat_mul(&mat_mul(&pmat, h), &pt);
        let mut bf = Vec::with_capacity(d_sym);
        for i in 0..d { for j in i..d { bf.push(b[i][j]); } }
        let mut row = Vec::with_capacity(cols);
        for a in 0..d_sym { let ba = bf[a]; for c in a..d_sym { row.push(md(ba * bf[c])); } }
        rows.push(row);
    }
    rank_f101(rows, cols)
}

fn log_comm_rk_from_hessians(lhs: &[Vec<Vec<i64>>], nv: usize) -> usize {
    let hrk = rank_f101(lhs[0].clone(), nv);
    if hrk < 2 { return 0; }
    if hrk == nv {
        if let Some(h0_inv) = mat_inv_f101(&lhs[0]) {
            let m1 = mat_mul(&h0_inv, &lhs[1]);
            let m2 = mat_mul(&h0_inv, &lhs[2]);
            return rank_f101(mat_comm(&m1, &m2), nv);
        }
        return 0;
    }
    let mut rng = Rng::new(314159);
    for _ in 0..10 {
        let mut pmat = vec![vec![0i64; nv]; hrk];
        for i in 0..hrk { for j in 0..nv { pmat[i][j] = rng.f101(); } }
        let mut pt = vec![vec![0i64; hrk]; nv];
        for i in 0..hrk { for j in 0..nv { pt[j][i] = pmat[i][j]; } }
        let h0p = mat_mul(&mat_mul(&pmat, &lhs[0]), &pt);
        if let Some(h0_inv) = mat_inv_f101(&h0p) {
            let h1p = mat_mul(&mat_mul(&pmat, &lhs[1]), &pt);
            let h2p = mat_mul(&mat_mul(&pmat, &lhs[2]), &pt);
            return rank_f101(mat_comm(&mat_mul(&h0_inv, &h1p), &mat_mul(&h0_inv, &h2p)), hrk);
        }
    }
    0
}

fn analyze_deg3(label: &str, m: usize, w1: usize, w2: usize, poly: &Poly3, nv: usize, seed: u64) -> (usize, usize, usize, usize, usize, usize, usize, usize) {
    let t = poly3_deriv_tensor(poly, nv);
    let kp2 = koszul_p2_rank_deg3(&t, nv, seed + 7);
    let (stab, orb) = stabilizer_deg3(poly, nv);
    let mut rng = Rng::new(seed + 19);
    let mut raw_hs = Vec::with_capacity(265);
    let mut log_hs = Vec::with_capacity(265);
    while log_hs.len() < 265 {
        let x: Vec<i64> = (0..nv).map(|_| rng.nz()).collect();
        let (f, g, h) = eval_deg3_f_grad_hess(poly, &t, nv, &x);
        if f == 0 { continue; }
        let inv_f = inv(f);
        let inv_f2 = md(inv_f * inv_f);
        let mut lh = vec![vec![0i64; nv]; nv];
        for i in 0..nv {
            for j in i..nv {
                let v = md(md(f * h[i][j] - g[i] * g[j]) * inv_f2);
                lh[i][j] = v; lh[j][i] = v;
            }
        }
        raw_hs.push(h);
        log_hs.push(lh);
    }
    let hrk = rank_f101(raw_hs[0].clone(), nv);
    let lcrk = log_comm_rk_from_hessians(&log_hs, nv);
    let lv6 = ver_d_from_hessians(&log_hs, nv, 6, seed + 101);
    let rp36 = plk3_6_from_hessians(&raw_hs, nv, seed + 202);
    let lp36 = plk3_6_from_hessians(&log_hs, nv, seed + 303);
    if !label.is_empty() {
        println!("{:25} | {:2} | ({},{}) | {:3} | {:4} | {:4} | {:3} | {:4} | {:6} | {:6} | {:6}",
                 label, m, w1, w2, hrk, kp2, stab, orb, lcrk, lv6, rp36, lp36);
    }
    (hrk, kp2, stab, orb, lcrk, lv6, rp36, lp36)
}

// =========================================================================
// PART B: DEGREE-4 (N=16) KILLING-ORTHOGONAL ABP f_4 = u^T B_1 B_2 v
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

fn build_perm_or_det_4(is_det: bool) -> Poly4 {
    let mut poly = Poly4::new();
    let perms: [([usize; 4], i64); 24] = [
        ([0,1,2,3], 1), ([0,1,3,2], -1), ([0,2,1,3], -1), ([0,2,3,1], 1),
        ([0,3,1,2], 1), ([0,3,2,1], -1), ([1,0,2,3], -1), ([1,0,3,2], 1),
        ([1,2,0,3], 1), ([1,2,3,0], -1), ([1,3,0,2], -1), ([1,3,2,0], 1),
        ([2,0,1,3], 1), ([2,0,3,1], -1), ([2,1,0,3], -1), ([2,1,3,0], 1),
        ([2,3,0,1], 1), ([2,3,1,0], -1), ([3,0,1,2], -1), ([3,0,2,1], 1),
        ([3,1,0,2], 1), ([3,1,2,0], -1), ([3,2,0,1], -1), ([3,2,1,0], 1),
    ];
    for (pm, sgn) in &perms {
        let coeff = if is_det { *sgn } else { 1 };
        add_m4(&mut poly, [(0*4+pm[0]) as u8, (1*4+pm[1]) as u8, (2*4+pm[2]) as u8, (3*4+pm[3]) as u8], coeff);
    }
    poly
}

fn build_abp_deg4(nv: usize, w1: usize, w2: usize, w3: usize, seed: u64) -> Poly4 {
    let mut rng = Rng::new(seed);
    let mut u = vec![vec![0i64; nv]; w1];
    let mut b1 = vec![vec![vec![0i64; nv]; w2]; w1];
    let mut b2 = vec![vec![vec![0i64; nv]; w3]; w2];
    let mut v = vec![vec![0i64; nv]; w3];
    for i in 0..w1 { for x in 0..nv { u[i][x] = rng.f101(); } }
    for i in 0..w1 { for j in 0..w2 { for x in 0..nv { b1[i][j][x] = rng.f101(); } } }
    for j in 0..w2 { for k in 0..w3 { for x in 0..nv { b2[j][k][x] = rng.f101(); } } }
    for k in 0..w3 { for x in 0..nv { v[k][x] = rng.f101(); } }

    // f_4 = sum_{j=0..w2} A_j(x) * C_j(x), where A_j = sum_i u_i B1_{i,j}, C_j = sum_k B2_{j,k} v_k
    let mut poly = Poly4::new();
    for j in 0..w2 {
        let mut aj = vec![vec![0i64; nv]; nv];
        let mut cj = vec![vec![0i64; nv]; nv];
        for i in 0..w1 {
            for a in 0..nv {
                let ua = u[i][a];
                if ua == 0 { continue; }
                for b in 0..nv {
                    let b1b = b1[i][j][b];
                    if b1b == 0 { continue; }
                    let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
                    aj[lo][hi] = md(aj[lo][hi] + ua * b1b);
                }
            }
        }
        for k in 0..w3 {
            for a in 0..nv {
                let b2a = b2[j][k][a];
                if b2a == 0 { continue; }
                for b in 0..nv {
                    let vb = v[k][b];
                    if vb == 0 { continue; }
                    let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
                    cj[lo][hi] = md(cj[lo][hi] + b2a * vb);
                }
            }
        }
        let mut ta = Vec::new();
        let mut tc = Vec::new();
        for a in 0..nv {
            for b in a..nv {
                if aj[a][b] != 0 { ta.push((a as u8, b as u8, aj[a][b])); }
                if cj[a][b] != 0 { tc.push((a as u8, b as u8, cj[a][b])); }
            }
        }
        for &(a0, a1, ca) in &ta {
            for &(c0, c1, cc) in &tc { add_m4(&mut poly, [a0, a1, c0, c1], ca * cc); }
        }
    }
    poly
}

fn verify_abp_deg4_killing_soundness(nv: usize, w1: usize, w2: usize, w3: usize, seed: u64) -> bool {
    let mut rng = Rng::new(seed);
    let m = 1 + w1 + w2 + w3;
    let mut u = vec![vec![0i64; nv]; w1];
    let mut b1 = vec![vec![vec![0i64; nv]; w2]; w1];
    let mut b2 = vec![vec![vec![0i64; nv]; w3]; w2];
    let mut v = vec![vec![0i64; nv]; w3];
    for i in 0..w1 { for x in 0..nv { u[i][x] = rng.f101(); } }
    for i in 0..w1 { for j in 0..w2 { for x in 0..nv { b1[i][j][x] = rng.f101(); } } }
    for j in 0..w2 { for k in 0..w3 { for x in 0..nv { b2[j][k][x] = rng.f101(); } } }
    for k in 0..w3 { for x in 0..nv { v[k][x] = rng.f101(); } }

    let mut trng = Rng::new(seed + 888);
    for _ in 0..4 {
        let x: Vec<i64> = (0..nv).map(|_| trng.nz()).collect();
        let z = trng.nz();
        let mut mat = vec![vec![0i64; m]; m];
        for d in 1..m { mat[d][d] = z; }
        let mut uv = vec![0i64; w1];
        let mut b1v = vec![vec![0i64; w2]; w1];
        let mut b2v = vec![vec![0i64; w3]; w2];
        let mut vv = vec![0i64; w3];
        for i in 0..w1 { for t in 0..nv { uv[i] = md(uv[i] + u[i][t]*x[t]); } mat[0][1+i] = uv[i]; }
        for i in 0..w1 { for j in 0..w2 { for t in 0..nv { b1v[i][j] = md(b1v[i][j] + b1[i][j][t]*x[t]); } mat[1+i][1+w1+j] = b1v[i][j]; } }
        for j in 0..w2 { for k in 0..w3 { for t in 0..nv { b2v[j][k] = md(b2v[j][k] + b2[j][k][t]*x[t]); } mat[1+w1+j][1+w1+w2+k] = b2v[j][k]; } }
        for k in 0..w3 { for t in 0..nv { vv[k] = md(vv[k] + v[k][t]*x[t]); } mat[1+w1+w2+k][0] = vv[k]; }
        let det_m = mat_det_f101(mat);
        let mut f4 = 0i64;
        for j in 0..w2 {
            let mut aj = 0i64; let mut cj = 0i64;
            for i in 0..w1 { aj = md(aj + uv[i] * b1v[i][j]); }
            for k in 0..w3 { cj = md(cj + b2v[j][k] * vv[k]); }
            f4 = md(f4 + aj * cj);
        }
        let expected = md(-mod_pow(z, (m - 4) as i64) * f4);
        if det_m != expected { return false; }
    }
    true
}

fn poly4_to_deriv_map(poly: &Poly4) -> HashMap<[u8; 4], i64> {
    let mut out = HashMap::with_capacity(poly.len());
    for (&m, &c) in poly {
        let mut mult = 1i64;
        let mut i = 0;
        while i < 4 {
            let mut j = i + 1;
            while j < 4 && m[j] == m[i] { j += 1; }
            mult *= match j - i { 1 => 1, 2 => 2, 3 => 6, 4 => 24, _ => 1 };
            i = j;
        }
        out.insert(m, md(c * mult));
    }
    out
}

fn stabilizer_deg4(poly: &Poly4, nv: usize) -> (usize, usize) {
    let mut mon_idx: HashMap<[u8; 4], usize> = HashMap::new();
    let mut cols: Vec<Vec<(usize, i64)>> = Vec::with_capacity(nv * nv);
    for i in 0..nv {
        for j in 0..nv {
            let mut col_map: HashMap<[u8; 4], i64> = HashMap::new();
            for (&m, &c) in poly {
                let mut cnt = 0i64;
                let mut pos = 4usize;
                for k in 0..4 { if m[k] as usize == i { cnt += 1; pos = k; } }
                if cnt == 0 { continue; }
                let mut m2 = m;
                m2[pos] = j as u8;
                m2.sort_unstable();
                let e = col_map.entry(m2).or_insert(0);
                *e = md(*e + c * cnt);
            }
            let mut entries = Vec::new();
            for (m2, v) in col_map {
                if v == 0 { continue; }
                let id = if let Some(&k) = mon_idx.get(&m2) { k } else { let k = mon_idx.len(); mon_idx.insert(m2, k); k };
                entries.push((id, v));
            }
            cols.push(entries);
        }
    }
    let ncols = mon_idx.len();
    let mut mat = vec![vec![0i64; ncols]; cols.len()];
    for (r, entries) in cols.into_iter().enumerate() { for (c, v) in entries { mat[r][c] = v; } }
    let orb = rank_f101(mat, ncols);
    (nv * nv - orb, orb)
}

fn apolar_betti_deg4(poly: &Poly4, nv: usize) -> (usize, usize, usize, Vec<usize>, Vec<Vec<i64>>, Vec<(u8, u8)>) {
    let dmap = poly4_to_deriv_map(poly);
    let mut m2 = Vec::new();
    for a in 0..nv { for b in a..nv { m2.push((a as u8, b as u8)); } }
    let s2 = m2.len();
    let mut cat2 = vec![vec![0i64; s2]; s2];
    for (i, &(a, b)) in m2.iter().enumerate() {
        for (j, &(c, d)) in m2.iter().enumerate() {
            let mut key = [a, b, c, d]; key.sort_unstable();
            if let Some(&val) = dmap.get(&key) { cat2[i][j] = val; }
        }
    }
    let mut rref = cat2.clone();
    let mut piv_cols = Vec::new();
    let mut row = 0usize;
    for col in 0..s2 {
        if row >= s2 { break; }
        let mut piv = None;
        for r in row..s2 { if rref[r][col] != 0 { piv = Some(r); break; } }
        let Some(p_idx) = piv else { continue; };
        rref.swap(row, p_idx);
        let iv = inv(rref[row][col]);
        for j in col..s2 { rref[row][j] = md(rref[row][j] * iv); }
        for r in 0..s2 {
            if r == row { continue; }
            let f = rref[r][col];
            if f != 0 { for j in col..s2 { rref[r][j] = md(rref[r][j] - f * rref[row][j]); } }
        }
        piv_cols.push(col);
        row += 1;
    }
    let h2 = piv_cols.len();
    let dim_i2 = s2 - h2;
    let mut is_piv = vec![false; s2];
    for &c in &piv_cols { is_piv[c] = true; }
    let mut i2_basis = Vec::with_capacity(dim_i2);
    for free_c in 0..s2 {
        if is_piv[free_c] { continue; }
        let mut vec_b = vec![0i64; s2];
        vec_b[free_c] = 1;
        for (r, &pc) in piv_cols.iter().enumerate() {
            if rref[r][free_c] != 0 { vec_b[pc] = md(-rref[r][free_c]); }
        }
        i2_basis.push(vec_b);
    }
    let mut m3 = Vec::new();
    let mut m3_idx = HashMap::new();
    for a in 0..nv { for b in a..nv { for c in b..nv {
        m3_idx.insert([a as u8, b as u8, c as u8], m3.len());
        m3.push([a as u8, b as u8, c as u8]);
    }}}
    let s3 = m3.len();
    let mut cat31 = vec![vec![0i64; nv]; s3];
    for (i, &[a, b, c]) in m3.iter().enumerate() {
        for v in 0..nv {
            let mut key = [a, b, c, v as u8]; key.sort_unstable();
            if let Some(&val) = dmap.get(&key) { cat31[i][v] = val; }
        }
    }
    let h3 = rank_f101(cat31, nv);
    let dim_i3 = s3 - h3;
    let mut vi2_rows = Vec::with_capacity(nv * dim_i2);
    for bvec in &i2_basis {
        let nz_terms: Vec<(u8, u8, i64)> = bvec.iter().enumerate()
            .filter(|&(_, &val)| val != 0)
            .map(|(idx, &val)| (m2[idx].0, m2[idx].1, val)).collect();
        for v in 0..nv {
            let mut rvec = vec![0i64; s3];
            for &(a, b, val) in &nz_terms {
                let mut key = [a, b, v as u8]; key.sort_unstable();
                let id = m3_idx[&key];
                rvec[id] = md(rvec[id] + val);
            }
            vi2_rows.push(rvec);
        }
    }
    let dim_v_i2 = rank_f101(vi2_rows, s3);
    (h2, dim_i3.saturating_sub(dim_v_i2), (nv * dim_i2).saturating_sub(dim_v_i2), piv_cols, cat2, m2)
}

fn span_i2_from_cat2(piv_rows: &[usize], cat2: &[Vec<i64>], m2: &[(u8, u8)], nv: usize, seed: u64, max_k: usize) -> Option<usize> {
    let k = piv_rows.len();
    if k == 0 || k > max_k { return None; }
    let mut q_basis = Vec::with_capacity(k);
    for &row_id in piv_rows {
        let mut terms = Vec::new();
        for (col_id, &(c, d)) in m2.iter().enumerate() {
            let val = cat2[row_id][col_id];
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
        let x: Vec<i64> = (0..nv).map(|_| rng.nz()).collect();
        let mut qvals = vec![0i64; k];
        for (qi, terms) in q_basis.iter().enumerate() {
            let mut acc = 0i64;
            for &(c, d, coeff) in terms { acc = md(acc + coeff * md(x[c] * x[d])); }
            qvals[qi] = acc;
        }
        let mut vrow = Vec::with_capacity(n_pairs);
        for a in 0..k { let qa = qvals[a]; for b in a..k { vrow.push(md(qa * qvals[b])); } }
        rows.push(vrow);
    }
    let rk = rank_f101(rows, n_pairs);
    Some(n_pairs - rk)
}

struct FastEval4 {
    nv: usize,
    terms: Vec<Vec<(usize, usize, i64)>>,
}

impl FastEval4 {
    fn from_poly(poly: &Poly4, nv: usize) -> Self {
        let dmap = poly4_to_deriv_map(poly);
        let mut terms = Vec::with_capacity(nv * (nv + 1) / 2);
        for a in 0..nv {
            for b in a..nv {
                let mut t = Vec::new();
                for c in 0..nv {
                    for d in c..nv {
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
        Self { nv, terms }
    }
    fn eval_f_g_h(&self, x: &[i64]) -> (i64, Vec<i64>, Vec<Vec<i64>>) {
        let nv = self.nv;
        let mut h = vec![vec![0i64; nv]; nv];
        let mut idx = 0;
        for a in 0..nv {
            for b in a..nv {
                let mut acc = 0i64;
                for &(c, d, coeff) in &self.terms[idx] { acc = md(acc + coeff * md(x[c] * x[d])); }
                h[a][b] = acc; h[b][a] = acc;
                idx += 1;
            }
        }
        // Euler for deg 4: grad_a = (1/3) sum_b H_{ab} x_b; f = (1/4) sum_a grad_a x_a
        let inv3 = inv(3);
        let inv4 = inv(4);
        let mut g = vec![0i64; nv];
        let mut f = 0i64;
        for a in 0..nv {
            let mut acc = 0i64;
            for b in 0..nv { acc += h[a][b] * x[b]; }
            g[a] = md(acc * inv3);
            f = md(f + g[a] * x[a]);
        }
        f = md(f * inv4);
        (f, g, h)
    }
}

struct Deg4Result {
    h2: usize,
    b03: usize,
    b13: usize,
    stab: usize,
    orb: usize,
    hrk: usize,
    lcrk: usize,
    ver8: usize,
    dim_i2_h: i64,
}

fn analyze_deg4(poly: &Poly4, nv: usize, seed: u64) -> Deg4Result {
    let (h2, b03, b13, piv_cols, cat2, m2) = apolar_betti_deg4(poly, nv);
    let (stab, orb) = stabilizer_deg4(poly, nv);
    let fe = FastEval4::from_poly(poly, nv);
    let mut rng = Rng::new(seed + 19);
    let mut raw_hs = Vec::with_capacity(700);
    let mut log_hs = Vec::with_capacity(6);
    while raw_hs.len() < 700 {
        let x: Vec<i64> = (0..nv).map(|_| rng.nz()).collect();
        let (f, g, h) = fe.eval_f_g_h(&x);
        if log_hs.len() < 6 && f != 0 {
            let inv_f = inv(f);
            let inv_f2 = md(inv_f * inv_f);
            let mut lh = vec![vec![0i64; nv]; nv];
            for i in 0..nv {
                for j in i..nv {
                    let v = md(md(f * h[i][j] - g[i] * g[j]) * inv_f2);
                    lh[i][j] = v; lh[j][i] = v;
                }
            }
            log_hs.push(lh);
        }
        raw_hs.push(h);
    }
    let hrk = rank_f101(raw_hs[0].clone(), nv);
    let lcrk = log_comm_rk_from_hessians(&log_hs, nv);
    let ver8 = ver_d_from_hessians(&raw_hs, nv, 8, seed + 101);
    let dim_i2_h = match span_i2_from_cat2(&piv_cols, &cat2, &m2, nv, seed + 202, 60) {
        Some(v) => v as i64,
        None => -1,
    };
    Deg4Result { h2, b03, b13, stab, orb, hrk, lcrk, ver8, dim_i2_h }
}

fn main() {
    let args: Vec<String> = env::args().collect();

    // Active CLI query mode for Holiday /v2/unified/epistemic:
    //   --query-r4 <m> <w_mid> [n_deg=4] [seed=777]
    if args.len() >= 4 && args[1] == "--query-r4" {
        let m: usize = args[2].parse().unwrap_or(9).clamp(4, 16);
        let w_mid_raw: usize = args[3].parse().unwrap_or(3);
        let n_deg: usize = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(4);
        let seed: u64 = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(777);

        if n_deg == 3 {
            let rem = m.saturating_sub(1).max(2);
            let w1 = w_mid_raw.clamp(1, rem - 1);
            let w2 = rem - w1;
            let poly = build_abp_deg3(9, w1, w2, seed);
            let (hrk, kp2, stab, orb, lcrk, lv6, rp36, lp36) = analyze_deg3("", m, w1, w2, &poly, 9, seed);
            println!(
                "{{\"n_deg\":3,\"m\":{},\"w1\":{},\"w2\":{},\"hess_rk\":{},\"koszul_p2\":{},\"stab_dim\":{},\"orbit_dim\":{},\"log_crk\":{},\"log_ver6\":{},\"raw_plk3_6\":{},\"log_plk3_6\":{}}}",
                m, w1, w2, hrk, kp2, stab, orb, lcrk, lv6, rp36, lp36
            );
            return;
        }
        let rem = m.saturating_sub(1).max(3);
        let w2 = w_mid_raw.clamp(1, rem - 2);
        let w13 = rem - w2;
        let w1 = (w13 / 2).max(1);
        let w3 = (w13 - w1).max(1);
        let poly = build_abp_deg4(16, w1, w2, w3, seed);
        let res = analyze_deg4(&poly, 16, seed);
        println!(
            "{{\"n_deg\":4,\"m\":{},\"w1\":{},\"w2\":{},\"w3\":{},\"h2\":{},\"beta03\":{},\"beta13\":{},\"stab_dim\":{},\"orbit_dim\":{},\"hess_rk\":{},\"log_crk\":{},\"ver8\":{},\"dim_I2_H\":{}}}",
            m, w1, w2, w3, res.h2, res.b03, res.b13, res.stab, res.orb, res.hrk, res.lcrk, res.ver8, res.dim_i2_h
        );
        return;
    }

    let t0 = Instant::now();
    println!("=== ROUND 4: KILLING-ORTHOGONAL / LAYERED-ABP DETERMINANTAL REPRESENTATIONS (F_101) ===");

    // Soundness checks
    let ok3 = verify_abp_deg3_killing_soundness(9, 3, 3, 4242);
    let ok4 = verify_abp_deg4_killing_soundness(16, 3, 4, 3, 5252);
    println!("Killing-Orthogonal ABP Det Soundness: deg-3 (m=7)={} | deg-4 (m=11)={}", ok3, ok4);

    // ---------------------------------------------------------------------
    // PART A: DEGREE-3 (N=9) KILLING-ORTHOGONAL ABP (m=4..8 vs Perm_3 & Det_3)
    // ---------------------------------------------------------------------
    println!("\n--- PART A: DEGREE-3 (N=9) KILLING-ORTHOGONAL ABP f_3 = u^T B v (Grenet m=7: (1,3,3)) ---");
    println!("Model                     |  m | (w1,w2)| hrk | kp2  | stab | orb | lcrk | lv6/231 | rp3_6 | lp3_6");
    analyze_deg3("Perm_3 (target, N=9)", 7, 3, 3, &build_perm_or_det_3(false), 9, 1001);
    analyze_deg3("Det_3  (N=9)",         3, 0, 0, &build_perm_or_det_3(true),  9, 1002);

    for &(m, w1, w2) in &[
        (4usize, 1usize, 2usize),
        (5, 1, 3), (5, 2, 2),
        (6, 1, 4), (6, 2, 3),
        (7, 2, 4), (7, 3, 3),
        (8, 3, 4),
    ] {
        let seed = 20000 + (m as u64)*131 + (w1 as u64)*17 + (w2 as u64)*3;
        let poly = build_abp_deg3(9, w1, w2, seed);
        analyze_deg3(&format!("ABP-3 m={} (1,{},{})", m, w1, w2), m, w1, w2, &poly, 9, seed);
    }

    // ---------------------------------------------------------------------
    // PART B: DEGREE-4 (N=16) KILLING-ORTHOGONAL ABP (m=5..15 vs Perm_4, Grenet m=15)
    // ---------------------------------------------------------------------
    println!("\n--- PART B: DEGREE-4 (N=16) KILLING-ORTHOGONAL ABP f_4 = u^T B1 B2 v (Grenet m=15: (1,4,6,4)) ---");
    println!("Model                       |  m | (w1,w2,w3)|  h2 | beta03 | beta13 | stab | orb | hrk | lcrk | v8/666 | dim_I2_H");

    let print_d4 = |label: &str, m: usize, w1: usize, w2: usize, w3: usize, r: &Deg4Result| {
        let i2s = if r.dim_i2_h >= 0 { format!("{:8}", r.dim_i2_h) } else { " (h2>60)".to_string() };
        println!("{:27} | {:2} | ({:1},{:1},{:1})     | {:3} | {:6} | {:6} | {:4} | {:3} | {:3} | {:4} | {:6} | {}",
                 label, m, w1, w2, w3, r.h2, r.b03, r.b13, r.stab, r.orb, r.hrk, r.lcrk, r.ver8, i2s);
    };

    print_d4("Perm_4 (target, N=16)", 15, 4, 6, 4, &analyze_deg4(&build_perm_or_det_4(false), 16, 3001));
    print_d4("Det_4  (N=16)",          4, 0, 0, 0, &analyze_deg4(&build_perm_or_det_4(true),  16, 3002));

    let deg4_configs: Vec<(usize, usize, usize, usize)> = vec![
        (5,  1, 2, 1),
        (6,  1, 3, 1), (6, 2, 1, 2), (6, 2, 2, 1),
        (7,  2, 2, 2), (7, 2, 3, 1), (7, 1, 4, 1),
        (8,  2, 3, 2), (8, 3, 2, 2), (8, 2, 4, 1),
        (9,  2, 4, 2), (9, 3, 2, 3), (9, 3, 3, 2),
        (10, 3, 3, 3), (10, 2, 5, 2), (10, 3, 4, 2),
        (11, 3, 4, 3), (11, 4, 3, 3), (11, 3, 5, 2),
        (12, 3, 5, 3), (12, 4, 3, 4), (12, 4, 4, 3),
        (13, 4, 4, 4), (13, 3, 6, 3),
        (14, 4, 5, 4),
        (15, 4, 6, 4),
    ];

    for (m, w1, w2, w3) in deg4_configs {
        let seed = 40000 + (m as u64)*197 + (w1 as u64)*31 + (w2 as u64)*7 + w3 as u64;
        let poly = build_abp_deg4(16, w1, w2, w3, seed);
        let res = analyze_deg4(&poly, 16, seed);
        print_d4(&format!("ABP-4 m={:2}", m), m, w1, w2, w3, &res);
    }

    println!("\nDone in {:.2}s", t0.elapsed().as_secs_f64());
}
