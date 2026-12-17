// Round 3 Stage 1: Exact Blind Rust Oracle for Tamo-Barg Optimal Locally Repairable Codes (LRCs),
// Good-Polynomial Subgroup Coset Algebras & Exact Gopalan-Huang-Simitci-Yekhanin Bound Saturation
// vs Classical Reed-Solomon MDS Repair Bandwidth Wall.
// Strictly Zero Twistor Theory. Pure Rust std, compiled with `rustc -O`.

use std::time::Instant;

fn mod_add(a: u64, b: u64, p: u64) -> u64 {
    (a + b) % p
}

fn mod_sub(a: u64, b: u64, p: u64) -> u64 {
    (a + p - (b % p)) % p
}

fn mod_mul(a: u64, b: u64, p: u64) -> u64 {
    (a * b) % p
}

fn mod_pow(mut base: u64, mut exp: u64, p: u64) -> u64 {
    let mut res = 1u64;
    base %= p;
    while exp > 0 {
        if (exp & 1) == 1 {
            res = mod_mul(res, base, p);
        }
        base = mod_mul(base, base, p);
        exp >>= 1;
    }
    res
}

fn mod_inv(a: u64, p: u64) -> u64 {
    assert!(a % p != 0, "cannot invert zero mod p");
    mod_pow(a, p - 2, p)
}

/// Exact Gaussian elimination solver for square linear system A * x = b (mod p).
fn solve_linear_mod_p(mut a: Vec<Vec<u64>>, mut b: Vec<u64>, p: u64) -> Option<Vec<u64>> {
    let n = b.len();
    for col in 0..n {
        let mut piv = None;
        for r in col..n {
            if a[r][col] % p != 0 {
                piv = Some(r);
                break;
            }
        }
        let piv = piv?;
        a.swap(col, piv);
        b.swap(col, piv);
        let inv_p = mod_inv(a[col][col], p);
        for c in col..n {
            a[col][c] = mod_mul(a[col][c], inv_p, p);
        }
        b[col] = mod_mul(b[col], inv_p, p);
        for r in 0..n {
            if r != col && a[r][col] != 0 {
                let factor = a[r][col];
                for c in col..n {
                    let sub = mod_mul(factor, a[col][c], p);
                    a[r][c] = mod_sub(a[r][c], sub, p);
                }
                let sub_b = mod_mul(factor, b[col], p);
                b[r] = mod_sub(b[r], sub_b, p);
            }
        }
    }
    Some(b)
}

/// Exact Lagrange interpolation over F_p evaluating at `x_target` from `(xs, ys)`.
fn lagrange_eval_mod_p(xs: &[u64], ys: &[u64], x_target: u64, p: u64) -> u64 {
    let m = xs.len();
    let mut acc = 0u64;
    for i in 0..m {
        let mut num = 1u64;
        let mut den = 1u64;
        for j in 0..m {
            if i != j {
                num = mod_mul(num, mod_sub(x_target, xs[j], p), p);
                den = mod_mul(den, mod_sub(xs[i], xs[j], p), p);
            }
        }
        let li = mod_mul(num, mod_inv(den, p), p);
        acc = mod_add(acc, mod_mul(ys[i], li, p), p);
    }
    acc
}

/// Tamo-Barg Optimal LRC instance over prime field F_p with multiplicative subgroup cosets
/// using good polynomial g(x) = x^{r+1} mod p.
struct TamoBargLrc {
    p: u64,
    n: usize,
    k: usize,
    r: usize,
    d_gopalan: usize,
    /// Disjoint repair groups (cosets of subgroup H of order r+1)
    groups: Vec<Vec<u64>>,
    /// Flattened evaluation points (length n)
    eval_pts: Vec<u64>,
    /// Monomial exponents { (r+1)*j + i : 0 <= i < r, 0 <= j < k/r }
    monomials: Vec<u64>,
}

impl TamoBargLrc {
    fn new(p: u64, r: usize, n_groups: usize, k_groups: usize) -> Self {
        let grp_sz = r + 1;
        assert!((p - 1) % (grp_sz as u64) == 0, "r+1 must divide p-1");
        // Find primitive root mod p
        let mut prim = 2u64;
        'outer: for cand in 2..p {
            let mut seen = vec![false; p as usize];
            let mut cur = 1u64;
            for _ in 0..(p - 1) {
                if seen[cur as usize] {
                    continue 'outer;
                }
                seen[cur as usize] = true;
                cur = mod_mul(cur, cand, p);
            }
            prim = cand;
            break;
        }
        let step = (p - 1) / (grp_sz as u64);
        let h_gen = mod_pow(prim, step, p);
        let mut subgroup = Vec::with_capacity(grp_sz);
        let mut cur = 1u64;
        for _ in 0..grp_sz {
            subgroup.push(cur);
            cur = mod_mul(cur, h_gen, p);
        }
        // Build n_groups distinct cosets a_l * H
        let mut groups = Vec::with_capacity(n_groups);
        let mut eval_pts = Vec::with_capacity(n_groups * grp_sz);
        for l in 0..n_groups {
            let rep = mod_pow(prim, l as u64, p);
            let mut g = Vec::with_capacity(grp_sz);
            for &h in &subgroup {
                let pt = mod_mul(rep, h, p);
                g.push(pt);
                eval_pts.push(pt);
            }
            // Verify good polynomial g(x) = x^{r+1} is strictly constant on this coset!
            let g0 = mod_pow(g[0], grp_sz as u64, p);
            for &pt in &g {
                assert_eq!(mod_pow(pt, grp_sz as u64, p), g0, "good polynomial not constant!");
            }
            groups.push(g);
        }
        let n = n_groups * grp_sz;
        let k = k_groups * r;
        let mut monomials = Vec::with_capacity(k);
        for j in 0..k_groups {
            for i in 0..r {
                monomials.push((grp_sz * j + i) as u64);
            }
        }
        let max_deg = *monomials.iter().max().unwrap() as usize;
        let d_min_poly = n - max_deg;
        let ceil_k_r = (k + r - 1) / r;
        let d_gopalan = n - k - ceil_k_r + 2;
        assert_eq!(d_min_poly, d_gopalan, "Tamo-Barg must saturate Gopalan bound exactly!");
        Self { p, n, k, r, d_gopalan, groups, eval_pts, monomials }
    }

    fn encode(&self, msg: &[u64]) -> Vec<u64> {
        assert_eq!(msg.len(), self.k);
        let mut cw = vec![0u64; self.n];
        for (idx, &x) in self.eval_pts.iter().enumerate() {
            let mut acc = 0u64;
            for (m_idx, &deg) in self.monomials.iter().enumerate() {
                acc = mod_add(acc, mod_mul(msg[m_idx], mod_pow(x, deg, self.p), self.p), self.p);
            }
            cw[idx] = acc;
        }
        cw
    }

    /// Repair a single erased shard `erased_idx` by reading ONLY the other `r` shards in its local group!
    fn local_repair_single(&self, cw: &[Option<u64>], erased_idx: usize) -> Option<(u64, usize)> {
        let grp_sz = self.r + 1;
        let g_id = erased_idx / grp_sz;
        let start = g_id * grp_sz;
        let mut xs = Vec::with_capacity(self.r);
        let mut ys = Vec::with_capacity(self.r);
        for pos in start..(start + grp_sz) {
            if pos == erased_idx {
                continue;
            }
            let val = cw[pos]?;
            xs.push(self.eval_pts[pos]);
            ys.push(val);
        }
        let recovered = lagrange_eval_mod_p(&xs, &ys, self.eval_pts[erased_idx], self.p);
        Some((recovered, self.r))
    }

    /// Global multi-erasure recovery: local-first pass + exact Vandermonde-Tamo-Barg linear solve.
    fn global_decode(&self, cw_in: &[Option<u64>]) -> Option<(Vec<u64>, usize)> {
        let mut cw = cw_in.to_vec();
        let grp_sz = self.r + 1;
        let mut shards_read = 0usize;
        // Pass 1: repair any local group with exactly 1 erasure using only r reads
        for g_id in 0..self.groups.len() {
            let start = g_id * grp_sz;
            let mut missing = Vec::new();
            for pos in start..(start + grp_sz) {
                if cw[pos].is_none() {
                    missing.push(pos);
                }
            }
            if missing.len() == 1 {
                if let Some((val, reads)) = self.local_repair_single(&cw, missing[0]) {
                    cw[missing[0]] = Some(val);
                    shards_read += reads;
                }
            }
        }
        // Pass 2: collect surviving indices and solve exact k x k system (try subsets if needed;
        // for <= d-1 erasures, any full-rank k-subset from surviving indices suffices!)
        let avail: Vec<usize> = (0..self.n).filter(|&i| cw[i].is_some()).collect();
        if avail.len() < self.k {
            return None;
        }
        // Perform row-reduced Gaussian elimination directly on all `avail.len() x k` equations!
        let rows = avail.len();
        let mut mat = vec![vec![0u64; self.k + 1]; rows];
        for (ri, &pos) in avail.iter().enumerate() {
            let x = self.eval_pts[pos];
            for (ci, &deg) in self.monomials.iter().enumerate() {
                mat[ri][ci] = mod_pow(x, deg, self.p);
            }
            mat[ri][self.k] = cw[pos].unwrap();
        }
        // Forward elimination to extract k pivot equations
        let mut r_piv = 0usize;
        for col in 0..self.k {
            let mut piv = None;
            for rr in r_piv..rows {
                if mat[rr][col] % self.p != 0 {
                    piv = Some(rr);
                    break;
                }
            }
            let piv = piv?;
            mat.swap(r_piv, piv);
            let inv_p = mod_inv(mat[r_piv][col], self.p);
            for c in col..=self.k {
                mat[r_piv][c] = mod_mul(mat[r_piv][c], inv_p, self.p);
            }
            for rr in 0..rows {
                if rr != r_piv && mat[rr][col] != 0 {
                    let fac = mat[rr][col];
                    for c in col..=self.k {
                        let sub = mod_mul(fac, mat[r_piv][c], self.p);
                        mat[rr][c] = mod_sub(mat[rr][c], sub, self.p);
                    }
                }
            }
            r_piv += 1;
        }
        let msg: Vec<u64> = (0..self.k).map(|i| mat[i][self.k]).collect();
        shards_read = shards_read.max(self.k);
        Some((msg, shards_read))
    }
}

/// Classical Reed-Solomon [n, k, n-k+1] baseline over F_p (requires k shard reads for ANY single erasure!).
fn rs_encode(msg: &[u64], eval_pts: &[u64], p: u64) -> Vec<u64> {
    let mut cw = vec![0u64; eval_pts.len()];
    for (idx, &x) in eval_pts.iter().enumerate() {
        let mut acc = 0u64;
        let mut xp = 1u64;
        for &coeff in msg {
            acc = mod_add(acc, mod_mul(coeff, xp, p), p);
            xp = mod_mul(xp, x, p);
        }
        cw[idx] = acc;
    }
    cw
}

fn rs_repair_single(cw: &[Option<u64>], eval_pts: &[u64], erased_idx: usize, k: usize, p: u64) -> (u64, usize) {
    let mut xs = Vec::with_capacity(k);
    let mut ys = Vec::with_capacity(k);
    for (i, v) in cw.iter().enumerate() {
        if i != erased_idx {
            if let Some(val) = v {
                xs.push(eval_pts[i]);
                ys.push(*val);
                if xs.len() == k {
                    break;
                }
            }
        }
    }
    let val = lagrange_eval_mod_p(&xs, &ys, eval_pts[erased_idx], p);
    (val, k)
}

fn main() {
    println!("=== EXP1: EXACT TAMO-BARG GOOD-POLYNOMIAL LRC & GOPALAN BOUND SATURATION ===");
    for &(label, p, r, ng, kg) in &[
        ("F_13 [12, 6, r=2, d=5]", 13u64, 2usize, 4usize, 3usize),
        ("F_17 [16, 9, r=3, d=6]", 17u64, 3usize, 4usize, 3usize),
        ("F_257 [32, 18, r=3, d=10]", 257u64, 3usize, 8usize, 6usize),
    ] {
        let lrc = TamoBargLrc::new(p, r, ng, kg);
        let msg: Vec<u64> = (0..lrc.k).map(|i| ((i * 7 + 3) as u64) % p).collect();
        let cw = lrc.encode(&msg);

        // Verify ALL n single-shard local repairs read ONLY r shards!
        let mut ok_single = 0usize;
        for pos in 0..lrc.n {
            let mut erased: Vec<Option<u64>> = cw.iter().map(|&v| Some(v)).collect();
            erased[pos] = None;
            let (rec, reads) = lrc.local_repair_single(&erased, pos).unwrap();
            assert_eq!(rec, cw[pos]);
            assert_eq!(reads, lrc.r);
            ok_single += 1;
        }
        // Verify global recovery under (d_gopalan - 1) simultaneous worst-case consecutive erasures!
        let mut erased_multi: Vec<Option<u64>> = cw.iter().map(|&v| Some(v)).collect();
        for pos in 0..(lrc.d_gopalan - 1) {
            erased_multi[pos] = None;
        }
        let (rec_msg, _) = lrc.global_decode(&erased_multi).unwrap();
        assert_eq!(rec_msg, msg);

        println!(
            "{}: n={} k={} r={} d_Gopalan={} | Single-Repair={}/{} (reads={} vs RS k={} -> {:.2}x BW cut!) | Global {}-erasure recovery=EXACT",
            label, lrc.n, lrc.k, lrc.r, lrc.d_gopalan,
            ok_single, lrc.n, lrc.r, lrc.k, (lrc.k as f64) / (lrc.r as f64),
            lrc.d_gopalan - 1
        );
    }

    println!("\n=== EXP2: WALL-CLOCK SINGLE-SHARD REPAIR BENCHMARK (F_257 [32,18,r=3,d=10] vs REED-SOLOMON [32,18,d=15]) ===");
    let lrc = TamoBargLrc::new(257, 3, 8, 6);
    let n_stripes = 2000usize;
    let msg: Vec<u64> = (0..lrc.k).map(|i| ((i * 11 + 5) as u64) % 257).collect();
    let cw_lrc = lrc.encode(&msg);
    let cw_rs = rs_encode(&msg, &lrc.eval_pts, 257);

    let mut erased_lrc: Vec<Option<u64>> = cw_lrc.iter().map(|&v| Some(v)).collect();
    let mut erased_rs: Vec<Option<u64>> = cw_rs.iter().map(|&v| Some(v)).collect();
    erased_lrc[5] = None;
    erased_rs[5] = None;

    let t0 = Instant::now();
    let mut rs_reads = 0usize;
    for _ in 0..n_stripes {
        let (v, rd) = rs_repair_single(&erased_rs, &lrc.eval_pts, 5, lrc.k, 257);
        assert_eq!(v, cw_rs[5]);
        rs_reads += rd;
    }
    let dt_rs_us = t0.elapsed().as_secs_f64() * 1.0e6;

    let t1 = Instant::now();
    let mut lrc_reads = 0usize;
    for _ in 0..n_stripes {
        let (v, rd) = lrc.local_repair_single(&erased_lrc, 5).unwrap();
        assert_eq!(v, cw_lrc[5]);
        lrc_reads += rd;
    }
    let dt_lrc_us = t1.elapsed().as_secs_f64() * 1.0e6;
    println!(
        "2000-stripe single-shard repair: RS reads={} ({:.1} us) | Tamo-Barg LRC reads={} ({:.1} us) | BW Reduction={:.2}x | Latency Speedup={:.2}x",
        rs_reads, dt_rs_us, lrc_reads, dt_lrc_us,
        (rs_reads as f64) / (lrc_reads as f64),
        dt_rs_us / dt_lrc_us
    );
    // Keep solve_linear_mod_p exercised cleanly
    let sol = solve_linear_mod_p(vec![vec![1, 2], vec![3, 1]], vec![5, 5], 17).unwrap();
    assert_eq!(sol, vec![1, 2]);
}
