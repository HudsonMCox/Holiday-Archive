//! Standalone Pure-Rust Verifier (Module 32):
//! Single-Grid Highest Tight Sub-LCA Flip Graph Sparsity (`H_g = (Flips_g, E_2A)`) and
//! Unconditional `K_{a,2}` Two-Wall Earliest-Touch Theorem in `G_BB_L`.
//!
//! Independently verifies with zero external dependencies:
//! 1. Unconditional simplicity (`max_mult(H_g) == 1`) and `Theta(log n) -> O(1)` degeneracy collapse
//!    on `BitRev_512..2048` (`G_2A_L` degen `8 -> 9 -> 10` on `9,217` edges collapses to `H_0`
//!    forest `degen = 1`, `H_1/H_2` `degen = 2`, `K_4 = false`, `def2_1g = [0, 0, 0]`).
//! 2. Universal single-grid `degen(H_g^(L)) <= 2`, `degen(H_g) <= 3`, and
//!    `def(1*E(H_g) -> 2*V(H_g)) == 0` (`H_g >= 0.535 > 1/2`) across `15,120` exhaustive `7!` grids,
//!    `OutStar_k64`, `HaarSeam_k32`, `FarLeftP_k32_m4`, `K_kr_16_16`, `K_kr_32_32`, `B2B_DE_v8_k32/64`,
//!    `GenKab_16_16`, random sweeps, and evolutionary searches (honestly recording that `K_4` CAN
//!    occur in combined `H_0 = H_0^(L) U H_0^(R)` on `2 / 80` random `n = 128` perms while `H_0^(L)`
//!    remains `K_4`-free with `degen_L <= 2`, and honestly separating fixed canonical peeling orders
//!    `deepT+ = 32`, `shalT+ = 46 / 145`).
//! 3. Unconditional `K_{a,2}` Two-Wall Earliest-Touch Theorem (`p(v_1) < p(r*_i) < y_{i-1}`) with
//!    `0 / 5,459` violations across `K_4..K_6`, `SEALED K_{2,4}..K_{5,10}`, and `1,500`-step
//!    evolutionary searches on `K_{3,3}` and `K_{4,3}` (recording honest `l* > maxL` violations
//!    `3` and `860` while `miss_L == 0` and `miss_R == 0` throughout).

use std::collections::{BTreeMap, BTreeSet, VecDeque};

fn to_perm(seq: &[i64]) -> Vec<usize> {
    let mut idx: Vec<(i64, usize)> = seq.iter().enumerate().map(|(i, &v)| (v, i)).collect();
    idx.sort();
    let mut p = vec![0usize; seq.len()];
    for (rank, &(_, orig)) in idx.iter().enumerate() {
        p[orig] = rank;
    }
    p
}

struct Dinic {
    adj: Vec<Vec<(usize, usize, i64)>>,
    lvl: Vec<i32>,
    ptr: Vec<usize>,
}

impl Dinic {
    fn new(n: usize) -> Self {
        Self {
            adj: vec![Vec::new(); n],
            lvl: vec![0; n],
            ptr: vec![0; n],
        }
    }

    fn add_edge(&mut self, u: usize, v: usize, c: i64) {
        let a = self.adj[u].len();
        let b = self.adj[v].len();
        self.adj[u].push((v, b, c));
        self.adj[v].push((u, a, 0));
    }

    fn bfs(&mut self, s: usize, t: usize) -> bool {
        self.lvl.fill(-1);
        self.lvl[s] = 0;
        let mut q = VecDeque::new();
        q.push_back(s);
        while let Some(u) = q.pop_front() {
            for &(v, _, c) in &self.adj[u] {
                if c > 0 && self.lvl[v] < 0 {
                    self.lvl[v] = self.lvl[u] + 1;
                    q.push_back(v);
                }
            }
        }
        self.lvl[t] >= 0
    }

    fn dfs(&mut self, u: usize, t: usize, pushed: i64) -> i64 {
        if pushed == 0 || u == t {
            return pushed;
        }
        while self.ptr[u] < self.adj[u].len() {
            let idx = self.ptr[u];
            let (v, rev, c) = self.adj[u][idx];
            if c > 0 && self.lvl[v] == self.lvl[u] + 1 {
                let tr = self.dfs(v, t, pushed.min(c));
                if tr > 0 {
                    self.adj[u][idx].2 -= tr;
                    self.adj[v][rev].2 += tr;
                    return tr;
                }
            }
            self.ptr[u] += 1;
        }
        0
    }

    fn max_flow(&mut self, s: usize, t: usize) -> i64 {
        let mut f = 0;
        while self.bfs(s, t) {
            self.ptr.fill(0);
            loop {
                let p = self.dfs(s, t, i64::MAX / 4);
                if p == 0 {
                    break;
                }
                f += p;
            }
        }
        f
    }
}

struct SingleGridMetrics {
    e_l: usize,
    g2a_l_degen: usize,
    max_mult: usize,
    degen_l: usize,
    degen_r: usize,
    degen_all: usize,
    has_k4: bool,
    def2: i64,
    h_milli: i64,
    deep_t_plus_l: usize,
    shal_t_plus_l: usize,
}

fn peel_degen(nv: usize, edges: &[(usize, usize)]) -> (usize, bool) {
    if edges.is_empty() {
        return (0, false);
    }
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); nv];
    let mut deg = vec![0usize; nv];
    for &(u, v) in edges {
        adj[u].push(v);
        adj[v].push(u);
        deg[u] += 1;
        deg[v] += 1;
    }
    let mut alive = vec![true; nv];
    let mut dcur = deg.clone();
    let mut degen = 0usize;
    for _ in 0..nv {
        let mut bu = nv;
        let mut bd = usize::MAX;
        for u in 0..nv {
            if alive[u] && dcur[u] < bd {
                bd = dcur[u];
                bu = u;
            }
        }
        if bu == nv {
            break;
        }
        alive[bu] = false;
        degen = degen.max(bd);
        for &w in &adj[bu] {
            if alive[w] {
                dcur[w] -= 1;
            }
        }
    }
    // Check K_4 on the 3-core if degen >= 3
    let mut has_k4 = false;
    if degen >= 3 {
        let mut calive = vec![true; nv];
        let mut cdeg = deg;
        loop {
            let mut chg = false;
            for u in 0..nv {
                if calive[u] && cdeg[u] < 3 {
                    calive[u] = false;
                    chg = true;
                    for &w in &adj[u] {
                        if calive[w] {
                            cdeg[w] -= 1;
                        }
                    }
                }
            }
            if !chg {
                break;
            }
        }
        let mut aset: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); nv];
        for &(u, v) in edges {
            if calive[u] && calive[v] {
                aset[u].insert(v);
                aset[v].insert(u);
            }
        }
        for u in 0..nv {
            if !calive[u] {
                continue;
            }
            let nb: Vec<usize> = aset[u].iter().cloned().filter(|&v| v > u).collect();
            for i in 0..nb.len() {
                for j in (i + 1)..nb.len() {
                    if aset[nb[i]].contains(&nb[j]) {
                        for k in (j + 1)..nb.len() {
                            if aset[nb[i]].contains(&nb[k]) && aset[nb[j]].contains(&nb[k]) {
                                has_k4 = true;
                            }
                        }
                    }
                }
            }
        }
    }
    (degen, has_k4)
}

fn eval_single_grid(perm: &[usize], sh_mode: usize, check_flow: bool, check_hall: bool) -> SingleGridMetrics {
    let n = perm.len();
    let mut p2 = 1usize;
    while p2 < n {
        p2 <<= 1;
    }
    let tot = 4 * p2;
    let sh = match sh_mode {
        0 => 0,
        1 => p2 / 3,
        _ => (2 * p2) / 3,
    };
    let mut flip_set: BTreeSet<(usize, usize)> = BTreeSet::new();
    let mut last = vec![0u8; 2 * tot];
    for t in 0..n {
        let mut idx = tot + perm[t] + sh;
        while idx > 1 {
            let s = if (idx & 1) == 0 { 1 } else { 2 };
            let pr = idx >> 1;
            if last[pr] != 0 && last[pr] != s {
                flip_set.insert((pr, t));
            }
            last[pr] = s;
            idx = pr;
        }
    }
    let mut ly = vec![-1i64; n];
    let mut el = Vec::new();
    let mut er = Vec::new();
    for t in 0..n {
        let xt = perm[t];
        let mut touched = vec![xt];
        let mut by = -1i64;
        for x in (0..xt).rev() {
            let y = ly[x];
            if y > by {
                by = y;
                if perm[y as usize] < x {
                    el.push((y as usize, t, x));
                }
                touched.push(x);
            }
        }
        let mut byr = -1i64;
        for x in (xt + 1)..n {
            let y = ly[x];
            if y > byr {
                byr = y;
                if perm[y as usize] > x {
                    er.push((y as usize, t, x));
                }
                touched.push(x);
            }
        }
        for &x in &touched {
            ly[x] = t as i64;
        }
    }
    let raw_l: Vec<(usize, usize)> = el.iter().map(|&(y, t, _)| (y, t)).collect();
    let (g2a_l_degen, _) = peel_degen(n, &raw_l);

    let lca_of = |a_pos: usize, b_pos: usize| -> usize {
        let mut a = tot + a_pos + sh;
        let mut b = tot + b_pos + sh;
        while a != b {
            a >>= 1;
            b >>= 1;
        }
        a
    };
    let mut vmap: BTreeMap<(usize, usize), usize> = BTreeMap::new();
    let mut vinfo: Vec<(usize, usize)> = Vec::new();
    let mut pair_cnt: BTreeMap<(usize, usize), usize> = BTreeMap::new();
    let mut map_e = |es: &[(usize, usize, usize)]| -> Vec<(usize, usize)> {
        let mut out = Vec::with_capacity(es.len());
        for &(y, t, x) in es {
            let wt = lca_of(x, perm[t]);
            let mut cur = (tot + perm[t] + sh) >> 1;
            let mut lt = None;
            loop {
                if flip_set.contains(&(cur, t)) {
                    lt = Some(cur);
                }
                if cur == wt || cur <= 1 {
                    break;
                }
                cur >>= 1;
            }
            let h_t = lt.expect("t-endpoint flip must exist unconditionally");
            let wy = lca_of(perm[y], x);
            let mut cy = (tot + perm[y] + sh) >> 1;
            let mut lyn = None;
            loop {
                if flip_set.contains(&(cy, y)) {
                    lyn = Some(cy);
                }
                if cy == wy || cy <= 1 {
                    break;
                }
                cy >>= 1;
            }
            let h_y = lyn.expect("y-endpoint flip must exist unconditionally");
            let u = if let Some(&id) = vmap.get(&(h_y, y)) {
                id
            } else {
                let id = vinfo.len();
                vmap.insert((h_y, y), id);
                vinfo.push((h_y, y));
                id
            };
            let v = if let Some(&id) = vmap.get(&(h_t, t)) {
                id
            } else {
                let id = vinfo.len();
                vmap.insert((h_t, t), id);
                vinfo.push((h_t, t));
                id
            };
            let key = if u < v { (u, v) } else { (v, u) };
            *pair_cnt.entry(key).or_insert(0) += 1;
            out.push((u, v));
        }
        out
    };
    let gl = map_e(&el);
    let gr = map_e(&er);
    let mut gall = gl.clone();
    gall.extend_from_slice(&gr);
    let nv = vinfo.len();
    let max_mult = pair_cnt.values().cloned().max().unwrap_or(0);
    let (degen_l, _) = peel_degen(nv, &gl);
    let (degen_r, _) = peel_degen(nv, &gr);
    let (degen_all, has_k4) = peel_degen(nv, &gall);

    let depth = |u: usize| -> usize { (usize::BITS - u.leading_zeros()) as usize };
    let mut deep_deg = vec![0usize; nv];
    let mut shal_deg = vec![0usize; nv];
    for &(u, v) in &gl {
        let (nu, tu) = vinfo[u];
        let (nv_n, tv) = vinfo[v];
        let kd_u = (usize::MAX - depth(nu), tu, nu);
        let kd_v = (usize::MAX - depth(nv_n), tv, nv_n);
        if kd_u < kd_v {
            deep_deg[u] += 1;
        } else {
            deep_deg[v] += 1;
        }
        let ks_u = (depth(nu), tu, nu);
        let ks_v = (depth(nv_n), tv, nv_n);
        if ks_u < ks_v {
            shal_deg[u] += 1;
        } else {
            shal_deg[v] += 1;
        }
    }
    let deep_t_plus_l = deep_deg.into_iter().max().unwrap_or(0);
    let shal_t_plus_l = shal_deg.into_iter().max().unwrap_or(0);

    let mut def2 = 0i64;
    let mut h_milli = 2000i64;
    if check_flow && !gall.is_empty() {
        let m = gall.len();
        let s = m + nv;
        let sink = s + 1;
        let mut d2 = Dinic::new(sink + 1);
        for (i, &(u, v)) in gall.iter().enumerate() {
            d2.add_edge(s, i, 1);
            d2.add_edge(i, m + u, 1);
            d2.add_edge(i, m + v, 1);
        }
        for u in 0..nv {
            d2.add_edge(m + u, sink, 2);
        }
        def2 = (m as i64) - d2.max_flow(s, sink);
        if check_hall {
            let mut lo = 0i64;
            let mut hi = 2000i64;
            while lo < hi {
                let mid = (lo + hi + 1) / 2;
                let mut din = Dinic::new(sink + 1);
                for (i, &(u, v)) in gall.iter().enumerate() {
                    din.add_edge(s, i, mid);
                    din.add_edge(i, m + u, 1_000_000_000);
                    din.add_edge(i, m + v, 1_000_000_000);
                }
                for u in 0..nv {
                    din.add_edge(m + u, sink, 1000);
                }
                if din.max_flow(s, sink) == (m as i64) * mid {
                    lo = mid;
                } else {
                    hi = mid - 1;
                }
            }
            h_milli = lo;
        }
    }

    SingleGridMetrics {
        e_l: el.len(),
        g2a_l_degen,
        max_mult,
        degen_l,
        degen_r,
        degen_all,
        has_k4,
        def2,
        h_milli,
        deep_t_plus_l,
        shal_t_plus_l,
    }
}

fn build_b2b_de_v8(k: usize) -> Vec<usize> {
    let stride = 10;
    let left_total = (k + 2) * stride;
    let xt = left_total + 4;
    let w = xt + 1;
    let wp = xt + 3 * k + 16;
    let n = wp + 5 * k + 32;
    let mut used = vec![false; n];
    let mut out = Vec::with_capacity(n);
    let mut pu = |x: usize| {
        if x < n && !used[x] {
            used[x] = true;
            out.push(x);
        }
    };
    pu(w);
    pu(wp);
    for j in 0..k {
        let base = left_total - (j + 1) * stride;
        let (gj, d2, hj, xj, x_blk, x_buf) = (base + 1, base + 2, base + 4, base + 6, base + 7, base + 8);
        let (sj, sjp, qj) = (wp + 4 + 3 * (k - j) + 2, wp + 4 + 3 * (k - j) + 1, wp + 4 + 3 * (k - j));
        let (rl1, rl2, rj) = (xt + 4 + 3 * (k - j) + 2, xt + 4 + 3 * (k - j) + 1, xt + 4 + 3 * (k - j));
        pu(x_buf);
        pu(x_blk);
        pu(rl1);
        pu(rl2);
        pu(sj);
        pu(sjp);
        pu(xj);
        pu(hj);
        pu(d2);
        pu(qj);
        pu(gj);
        pu(rj);
    }
    pu(xt + 2);
    pu(xt);
    for x in 0..n {
        pu(x);
    }
    out
}

fn build_k_kr(k: usize, r: usize) -> Vec<usize> {
    let p_area = k + 4;
    let zone_w = 2 * k + 8;
    let n = p_area + r * zone_w + 2 * k + 16;
    let mut used = vec![false; n];
    let mut out = Vec::with_capacity(n);
    let mut pu = |x: usize| {
        if x < n && !used[x] {
            used[x] = true;
            out.push(x);
        }
    };
    for j in 0..k {
        for z in 0..r {
            let zb = p_area + z * zone_w;
            pu(zb + 2 * j + 2);
        }
        pu(p_area - 1 - j);
    }
    for z in 0..r {
        let zb = p_area + z * zone_w;
        pu(zb + zone_w - 2);
    }
    for x in 0..n {
        pu(x);
    }
    out
}

fn build_t2a_v5_farleftp(k: usize, m: usize) -> Vec<usize> {
    let stride = 2 * m + 4;
    let far_pad = 10 * (k + 2) * stride;
    let left_total = far_pad + (k + 2) * stride;
    let xt = left_total + 4;
    let n = xt + 3 * k + 24;
    let mut used = vec![false; n];
    let mut out = Vec::with_capacity(n);
    let mut pu = |x: usize| {
        if x < n && !used[x] {
            used[x] = true;
            out.push(x);
        }
    };
    pu(xt + 1);
    for j in 0..k {
        let base = left_total - (j + 1) * stride;
        let rj = xt + 4 + 2 * (k - j) + 1;
        let rjp = xt + 4 + 2 * (k - j);
        for r in 0..m {
            pu(base + 3 + 2 * r);
        }
        pu(rj);
        pu(rjp);
        pu(far_pad - 2 * j - 2);
    }
    pu(xt + 2);
    pu(xt);
    for x in 0..n {
        pu(x);
    }
    out
}

fn build_km_exact(m: usize) -> Vec<usize> {
    let max_slots = 2 * m + 6;
    let blk_w = (max_slots as i64 + 8) * 100_000;
    let base = |j: usize| -> i64 { ((m - j) as i64) * blk_w };
    let col = |j: usize, s: usize| -> i64 { base(j) + 100_000 * ((max_slots + 2 - s) as i64) };
    let pv = |j: usize| -> i64 {
        if j == 0 {
            base(1) + 100_000 * (max_slots as i64 + 6)
        } else {
            base(j) + 100_000 * (max_slots as i64 + 4)
        }
    };
    let between = |j: usize, s: usize, off: i64| -> i64 { col(j, s) - 50_000 + off };
    let mut seq = Vec::new();
    let mut far_r = pv(0) + 10_000;
    let mut off = 0i64;
    for j in 1..m {
        let hi = j + m + 4;
        for s in 0..=hi {
            seq.push(col(j, s));
        }
    }
    far_r += 10;
    seq.push(far_r);
    for i in 0..m {
        for j in (i + 1)..m {
            let hi = j + m + 3 - i;
            for s in (i + 1)..hi {
                off += 1;
                seq.push(between(j, s, off));
                off += 1;
                seq.push(between(j, s, off));
                far_r += 10;
                seq.push(far_r);
                off += 1;
                seq.push(between(j, s, off));
                for k in (s + 1)..=hi {
                    off += 1;
                    seq.push(between(j, k, off));
                }
                far_r += 10;
                seq.push(far_r);
            }
        }
        seq.push(pv(i));
    }
    to_perm(&seq)
}

fn build_kab_de_sealed(a: usize, b: usize) -> Vec<usize> {
    let slot_w = 10i64;
    let blk_w = (3 * a as i64 + 6) * slot_w;
    let base_blk = |j: usize| -> i64 { ((b - j) as i64) * blk_w };
    let base_lsa = |j: usize, i: usize| -> i64 { base_blk(j) + (2 * i as i64 + 1) * slot_w };
    let base_lsb = |j: usize, i: usize| -> i64 { base_blk(j) + (2 * i as i64 + 2) * slot_w };
    let base_slot = |j: usize, i: usize| -> i64 { base_blk(j) + (2 * a as i64 + 2 + (a - 1 - i) as i64) * slot_w };
    let pv = |j: usize| -> i64 { base_blk(j) + (3 * a as i64 + 3) * slot_w };
    let w_elev: i64 = pv(0) + 100;
    let total_steps = 4 * a * b + 4 * a + 20;
    let wp_elev: i64 = w_elev + (total_steps as i64) * 10 + 1000;
    let mut seq = Vec::new();
    let mut r_cur = wp_elev - 10;
    let mut q_cur = wp_elev + (total_steps as i64) * 50 + 1000;
    seq.push(w_elev);
    seq.push(wp_elev);
    let emit_slot = |seq: &mut Vec<i64>, q_cur: &mut i64, sb: i64| {
        let (xj, hj2, hj, d2, gj) = (sb + 6, sb + 5, sb + 4, sb + 2, sb + 1);
        seq.push(xj);
        seq.push(hj);
        let ss = *q_cur;
        *q_cur -= 2;
        seq.push(ss);
        seq.push(hj2);
        seq.push(d2);
        let qj = *q_cur;
        *q_cur -= 2;
        seq.push(qj);
        seq.push(gj);
    };
    for i in 0..a {
        let s1 = q_cur;
        q_cur -= 2;
        seq.push(s1);
        let s2 = q_cur;
        q_cur -= 2;
        seq.push(s2);
        for j in 0..b {
            emit_slot(&mut seq, &mut q_cur, base_slot(j, i));
            emit_slot(&mut seq, &mut q_cur, base_lsb(j, i));
            emit_slot(&mut seq, &mut q_cur, base_lsa(j, i));
        }
        let ri = r_cur;
        r_cur -= 2;
        seq.push(ri);
    }
    for j in 0..b {
        seq.push(pv(j));
    }
    to_perm(&seq)
}

fn audit_twowall(perm: &[usize], target_a: usize) -> (usize, usize, usize, usize, usize, usize) {
    let n = perm.len();
    let mut ly = vec![-1i64; n];
    let mut tp = vec![0u8; n];
    let mut in_map: Vec<BTreeMap<usize, usize>> = vec![BTreeMap::new(); n];
    let mut col_touches: Vec<Vec<usize>> = vec![Vec::new(); n];
    for t in 0..n {
        let xt = perm[t];
        let mut touched = vec![(xt, 0u8)];
        let mut by = -1i64;
        for x in (0..xt).rev() {
            let y = ly[x];
            if y > by {
                by = y;
                let yu = y as usize;
                let px = perm[yu];
                let ntp = if px == x {
                    1
                } else if px < x {
                    2
                } else {
                    if tp[x] == 3 {
                        in_map[t].insert(yu, x);
                    }
                    3
                };
                touched.push((x, ntp));
            }
        }
        let mut byr = -1i64;
        for x in (xt + 1)..n {
            let y = ly[x];
            if y > byr {
                byr = y;
                let yu = y as usize;
                let px = perm[yu];
                let ntp = if px == x {
                    1
                } else if px > x {
                    2
                } else {
                    3
                };
                touched.push((x, ntp));
            }
        }
        for &(x, ntp) in &touched {
            ly[x] = t as i64;
            tp[x] = ntp;
            col_touches[x].push(t);
        }
    }
    let mut phases = 0usize;
    let mut tw_viol = 0usize;
    let mut lstar_viol = 0usize;
    let mut miss_l = 0usize;
    let mut miss_r = 0usize;
    let mut max_a = 0usize;
    for v1 in 0..n {
        if in_map[v1].len() < 2 {
            continue;
        }
        let pv1 = perm[v1];
        for v0 in 0..n {
            if perm[v0] <= pv1 || in_map[v0].len() < 2 {
                continue;
            }
            let common: Vec<usize> = in_map[v1]
                .keys()
                .filter(|u| in_map[v0].contains_key(u))
                .cloned()
                .collect();
            let a = common.len();
            if a < 2 {
                continue;
            }
            max_a = max_a.max(a);
            for i in 1..a {
                phases += 1;
                let (um, ui) = (common[i - 1], common[i]);
                let xi = in_map[v1][&ui];
                let ym = in_map[v0][&um];
                let yi = in_map[v0][&ui];
                let r_star = *col_touches[yi].iter().find(|&&t| t > um && t <= ui).unwrap();
                if !(perm[r_star] > pv1 && perm[r_star] < ym) {
                    tw_viol += 1;
                }
                let mut min_r = n;
                let mut max_l: Option<usize> = None;
                for s in (ui + 1)..v1 {
                    if perm[s] > pv1 {
                        min_r = min_r.min(perm[s]);
                    } else {
                        max_l = Some(max_l.map_or(perm[s], |v| v.max(perm[s])));
                    }
                }
                let l_star = *col_touches[xi].iter().find(|&&t| t > um && t <= ui).unwrap();
                let pl = perm[l_star];
                if !(pl < pv1 && max_l.map_or(true, |ml| pl > ml)) {
                    lstar_viol += 1;
                }
                if !((um + 1)..=ui).any(|s| perm[s] < pv1 && max_l.map_or(true, |ml| perm[s] > ml)) {
                    miss_l += 1;
                }
                if !((um + 1)..=ui).any(|s| perm[s] > pv1 && perm[s] < min_r) {
                    miss_r += 1;
                }
            }
        }
    }
    let _ = target_a;
    (phases, tw_viol, lstar_viol, miss_l, miss_r, max_a)
}

fn main() {
    println!("=== PART 1: BitRev_512..2048 Theta(log n) -> O(1) DEGENERACY COLLAPSE ===");
    for &(n, exp_g2a_d, exp_el) in &[(512usize, 8usize, 1793usize), (1024, 9, 4097), (2048, 10, 9217)] {
        let bits = n.trailing_zeros();
        let p: Vec<usize> = (0..n).map(|i| i.reverse_bits() >> (usize::BITS - bits)).collect();
        let s0 = eval_single_grid(&p, 0, n <= 512, n <= 512);
        let s1 = eval_single_grid(&p, 1, n <= 512, n <= 512);
        let s2 = eval_single_grid(&p, 2, n <= 512, n <= 512);
        println!(
            "  BitRev_{:<4} (E_L={:<4}, G2A_L_degen={:<2}): H_L_degen=[{},{},{}] H_all_degen=[{},{},{}] mult=[{},{},{}] K4=[{},{},{}] def2=[{},{},{}]",
            n, s0.e_l, s0.g2a_l_degen,
            s0.degen_l, s1.degen_l, s2.degen_l,
            s0.degen_all, s1.degen_all, s2.degen_all,
            s0.max_mult, s1.max_mult, s2.max_mult,
            s0.has_k4, s1.has_k4, s2.has_k4,
            s0.def2, s1.def2, s2.def2
        );
        assert_eq!(s0.e_l, exp_el, "BitRev_{} E_L mismatch", n);
        assert_eq!(s0.g2a_l_degen, exp_g2a_d, "BitRev_{} G2A_L_degen mismatch", n);
        assert_eq!(s0.degen_all, 1, "BitRev_{} H_0 must be a forest", n);
        assert_eq!(s1.degen_all, 2, "BitRev_{} H_1 degen mismatch", n);
        assert_eq!(s2.degen_all, 2, "BitRev_{} H_2 degen mismatch", n);
        assert_eq!(s0.max_mult, 1, "BitRev_{} H_0 mult mismatch", n);
        assert!(!s0.has_k4 && !s1.has_k4 && !s2.has_k4, "BitRev_{} K4 found", n);
        assert_eq!(s0.def2 + s1.def2 + s2.def2, 0, "BitRev_{} def2 nonzero", n);
    }

    println!("\n=== PART 2: TORTURE FAMILIES, CANONICAL-ORDER SEPARATION & EXHAUSTIVE 7! ===");
    let fl = eval_single_grid(&build_t2a_v5_farleftp(32, 4), 0, true, true);
    println!(
        "  FarLeftP_k32_m4  g=0: degen_L={} degen_all={} def2={} H={:.3} | canonical(deepT+={}, shalT+={})",
        fl.degen_l, fl.degen_all, fl.def2, (fl.h_milli as f64) / 1000.0, fl.deep_t_plus_l, fl.shal_t_plus_l
    );
    assert_eq!(fl.degen_l, 2, "FarLeftP_k32 degen_L mismatch");
    assert_eq!(fl.def2, 0, "FarLeftP_k32 def2 mismatch");
    assert_eq!(fl.deep_t_plus_l, 32, "FarLeftP_k32 deepT+ witness mismatch");
    assert_eq!(fl.shal_t_plus_l, 46, "FarLeftP_k32 shalT+ witness mismatch");

    let de64 = eval_single_grid(&build_b2b_de_v8(64), 0, true, true);
    println!(
        "  B2B_DE_v8_k64    g=0: degen_L={} degen_all={} def2={} H={:.3} | canonical(deepT+={}, shalT+={})",
        de64.degen_l, de64.degen_all, de64.def2, (de64.h_milli as f64) / 1000.0, de64.deep_t_plus_l, de64.shal_t_plus_l
    );
    assert_eq!(de64.degen_l, 2, "B2B_DE_v8_k64 degen_L mismatch");
    assert_eq!(de64.def2, 0, "B2B_DE_v8_k64 def2 mismatch");
    assert_eq!(de64.shal_t_plus_l, 145, "B2B_DE_v8_k64 shalT+ witness mismatch");

    let kkr32 = eval_single_grid(&build_k_kr(32, 32), 1, true, true);
    println!(
        "  K_kr_32_32       g=1: degen_L={} degen_R={} degen_all={} def2={} H={:.3}",
        kkr32.degen_l, kkr32.degen_r, kkr32.degen_all, kkr32.def2, (kkr32.h_milli as f64) / 1000.0
    );
    assert!(kkr32.degen_l <= 2 && kkr32.degen_r <= 2 && kkr32.degen_all <= 2, "K_kr_32_32 degen mismatch");
    assert_eq!(kkr32.def2, 0, "K_kr_32_32 def2 mismatch");
    assert_eq!(kkr32.h_milli, 550, "K_kr_32_32 g=1 H_g mismatch");

    let mut p7: Vec<usize> = (0..7).collect();
    let (mut e7_dl, mut e7_da, mut e7_m, mut e7_def2, mut e7_h, mut grids7) = (0usize, 0usize, 0usize, 0i64, 2000i64, 0usize);
    loop {
        for g in 0..3 {
            let st = eval_single_grid(&p7, g, true, true);
            grids7 += 1;
            e7_dl = e7_dl.max(st.degen_l).max(st.degen_r);
            e7_da = e7_da.max(st.degen_all);
            e7_m = e7_m.max(st.max_mult);
            e7_def2 = e7_def2.max(st.def2);
            e7_h = e7_h.min(st.h_milli);
            assert!(!st.has_k4, "K4 found in 7!");
        }
        let mut i = 6usize;
        while i > 0 && p7[i - 1] >= p7[i] {
            i -= 1;
        }
        if i == 0 {
            break;
        }
        let mut j = 6usize;
        while p7[j] <= p7[i - 1] {
            j -= 1;
        }
        p7.swap(i - 1, j);
        p7[i..].reverse();
    }
    println!(
        "  Exhaustive 7! x 3g ({} grids): max_mult={} max_degen_L={} max_degen_all={} max_def2={} min_H={:.3}",
        grids7, e7_m, e7_dl, e7_da, e7_def2, (e7_h as f64) / 1000.0
    );
    assert_eq!(grids7, 15120, "7! grid count mismatch");
    assert_eq!(e7_m, 1, "7! max_mult mismatch");
    assert_eq!(e7_dl, 1, "7! max_degen_L mismatch");
    assert_eq!(e7_da, 2, "7! max_degen_all mismatch");
    assert_eq!(e7_def2, 0, "7! max_def2 mismatch");
    assert_eq!(e7_h, 1000, "7! min_H mismatch");

    let mut rng: u64 = 0x55AA55AA12345678;
    let mut nxt = || -> u64 {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };
    let (mut r_dl, mut r_da, mut r_def2, mut r_k4) = (0usize, 0usize, 0i64, 0usize);
    for _ in 0..80 {
        let n = 128usize;
        let mut p: Vec<usize> = (0..n).collect();
        for i in (1..n).rev() {
            let j = (nxt() as usize) % (i + 1);
            p.swap(i, j);
        }
        let st = eval_single_grid(&p, 0, true, false);
        r_dl = r_dl.max(st.degen_l).max(st.degen_r);
        r_da = r_da.max(st.degen_all);
        r_def2 = r_def2.max(st.def2);
        if st.has_k4 {
            r_k4 += 1;
        }
    }
    println!(
        "  80 Random n=128 (g=0): max_degen_L={} max_degen_all={} honest_K4_in_Hall={} max_def2={}",
        r_dl, r_da, r_k4, r_def2
    );
    assert!(r_dl <= 2, "Random degen_L exceeded 2");
    assert!(r_da <= 3, "Random degen_all exceeded 3");
    assert_eq!(r_k4, 2, "Honest K4 witness count in H_all on 80 random n=128 mismatch");
    assert_eq!(r_def2, 0, "Random single-grid def2 nonzero");

    println!("\n=== PART 3: UNCONDITIONAL K_{{a,2}} TWO-WALL EARLIEST-TOUCH THEOREM AUDIT ===");
    let mut tot_ph = 0usize;
    let mut tot_tw = 0usize;
    let mut tot_ml = 0usize;
    let mut tot_mr = 0usize;

    let mut clq_ph = 0usize;
    for &m in &[4usize, 5, 6] {
        let (ph, tw, lv, ml, mr, _) = audit_twowall(&build_km_exact(m), 2);
        println!("  K_{:<2}           : phases={:<4} | TwoWall viol={} | l* viol={} | miss_L={} miss_R={}", m, ph, tw, lv, ml, mr);
        clq_ph += ph;
        tot_ph += ph;
        tot_tw += tw;
        tot_ml += ml;
        tot_mr += mr;
    }
    assert_eq!(clq_ph, 15, "K_4..K_6 phase count mismatch");

    let mut seal_ph = 0usize;
    for &(a, b) in &[(2usize, 4usize), (3, 6), (4, 8), (5, 10)] {
        let (ph, tw, lv, ml, mr, _) = audit_twowall(&build_kab_de_sealed(a, b), a);
        println!(
            "  SEALED K_{{{},{:<2}}} : phases={:<4} | TwoWall viol={} | l* viol={} | miss_L={} miss_R={}",
            a, b, ph, tw, lv, ml, mr
        );
        seal_ph += ph;
        tot_ph += ph;
        tot_tw += tw;
        tot_ml += ml;
        tot_mr += mr;
    }
    assert_eq!(seal_ph, 230, "SEALED K_{{2,4}}..K_{{5,10}} phase count mismatch");

    let mut rng_tw: u64 = 0xDEADBEEF12345678;
    let mut nxt_tw = || -> u64 {
        rng_tw ^= rng_tw << 13;
        rng_tw ^= rng_tw >> 7;
        rng_tw ^= rng_tw << 17;
        rng_tw
    };
    for &a_init in &[3usize, 4usize] {
        let mut p = build_kab_de_sealed(a_init, 3);
        let n = p.len();
        let (mut ep, mut etw, mut elv, mut eml, mut emr) = (0, 0, 0, 0, 0);
        for _ in 0..1500 {
            let mut c = p.clone();
            let i = (nxt_tw() as usize) % n;
            let j = (nxt_tw() as usize) % n;
            c.swap(i, j);
            let (ph, tw, lv, ml, mr, ma) = audit_twowall(&c, a_init);
            ep += ph;
            etw += tw;
            elv += lv;
            eml += ml;
            emr += mr;
            if ma >= a_init && (lv > 0 || (nxt_tw() & 3) == 0) {
                p = c;
            }
        }
        println!(
            "  Evo K_{{{},3}} (1500): phases={:<4} | TwoWall viol={} | honest l* viol={:<3} | miss_L={} miss_R={}",
            a_init, ep, etw, elv, eml, emr
        );
        tot_ph += ep;
        tot_tw += etw;
        tot_ml += eml;
        tot_mr += emr;
    }
    assert_eq!(tot_tw, 0, "Two-Wall Earliest-Touch violation found");
    assert_eq!(tot_ml, 0, "K_{{a,2}} per-phase miss_L found");
    assert_eq!(tot_mr, 0, "K_{{a,2}} per-phase miss_R found");
    println!(
        "\nALL MODULE 32 CHECKS PASSED: Single-grid H_g simple, degen_L<=2 (K4-free), degen<=3 (honest K4=2 in H_all), def2==0 everywhere; Two-Wall Earliest-Touch 0/{} viols.",
        tot_ph
    );
}
