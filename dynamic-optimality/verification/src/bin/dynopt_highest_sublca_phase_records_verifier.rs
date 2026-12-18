//! Standalone Pure-Rust Verifier (Module 31):
//! Highest Tight Sub-LCA Flip Graph (`hi_tight` vs `lo_tight` vs `B_tight`) and
//! `K_{a,2}` Per-Phase Double Funnel-Record Theorem in `G_BB_L`.
//!
//! Independently verifies with zero external dependencies:
//! 1. Exact-degree-6 `hi_tight(P)` vs deepest-flip `lo_tight(P)` vs full `B_tight(P)` across
//!    `BitRev_64..256`, `OutStar_k64`, `FarLeftP_k16_m4`, `FarLeftP_k32_m4`, `K_kr_16_16`,
//!    `K_kr_32_32`, and `B2B_DE_v8_k8..64`:
//!    - Honest refutation of `lo_tight(P)` (`BitRev_256`: `def2 = 2062, H = 0.499`;
//!      `K_kr_32_32`: `def2 = 2873, H = 1.054`).
//!    - `hi_tight(P)` zero-deficit (`def2 = 0`) on `BitRev_64..256`, `OutStar_k64`,
//!      `FarLeftP_k16/32_m4`, `K_kr_16/32_32` (`def_hi6 = 74 -> def_hitight = 0, H = 2.047`),
//!      and `B2B_DE_v8_k8/16/64` (`H = 2.131` at `k = 64`), with honest finite-size boundary
//!      `def2 = 1, H = 1.992` at `B2B_DE_v8_k32` while universal `3/2`-Hall `def(3*E -> 2*hi_tight) = 0`
//!      holds everywhere (`3*T2A <= 2*W3 => G <= 13*OPT`).
//!    - Full `B_tight(P)` preserves `def(2*E -> B_tight) = 0` (`H >= 2.164`) everywhere (`G <= 11*OPT`).
//! 2. `K_{a,2}` Per-Phase Double Funnel-Record Theorem across all `8,514` phases
//!    `I_i = (u_{i-1}, u_i]` (`K_4..K_6`, `SEALED K_{2,4}..K_{5,10}`, 800-step mutated `K_{3,3}`,
//!    and 2,500-step evolutionary searches on `K_{3,3}` and `K_{4,3}`):
//!    - `miss_L == 0` and `miss_R == 0` across all `8,514` phases (`min w2(v1) == 2*a`).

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

struct HallMetrics {
    edges: usize,
    def2_btight: i64,
    h_btight_milli: i64,
    def2_hitight: i64,
    def32_hitight: i64,
    h_hitight_milli: i64,
    def2_lotight: i64,
    h_lotight_milli: i64,
}

fn audit_tight_variants(perm: &[usize], label: &str) -> HallMetrics {
    let n = perm.len();
    let mut p2 = 1usize;
    while p2 < n {
        p2 <<= 1;
    }
    let tot = 4 * p2;
    let shifts = [0usize, p2 / 3, (2 * p2) / 3];
    let mut flip_set: BTreeSet<(usize, usize, usize)> = BTreeSet::new();
    for (g, &sh) in shifts.iter().enumerate() {
        let mut last = vec![0u8; 2 * tot];
        for t in 0..n {
            let mut idx = tot + perm[t] + sh;
            while idx > 1 {
                let s = if (idx & 1) == 0 { 1 } else { 2 };
                let pr = idx >> 1;
                if last[pr] != 0 && last[pr] != s {
                    flip_set.insert((g, pr, t));
                }
                last[pr] = s;
                idx = pr;
            }
        }
    }

    let mut ly = vec![-1i64; n];
    let mut edges = Vec::new();
    for t in 0..n {
        let xt = perm[t];
        let mut touched = vec![xt];
        let mut by = -1i64;
        for x in (0..xt).rev() {
            let y = ly[x];
            if y > by {
                by = y;
                if perm[y as usize] < x {
                    edges.push((y as usize, t, x));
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
                    edges.push((y as usize, t, x));
                }
                touched.push(x);
            }
        }
        for &x in &touched {
            ly[x] = t as i64;
        }
    }
    let m = edges.len();
    let lca_of = |a_pos: usize, b_pos: usize, sh: usize| -> usize {
        let mut a = tot + a_pos + sh;
        let mut b = tot + b_pos + sh;
        while a != b {
            a >>= 1;
            b >>= 1;
        }
        a
    };

    let run = |mode: u8| -> (i64, i64, i64) {
        let mut fid_map: BTreeMap<(usize, usize, usize), usize> = BTreeMap::new();
        let mut ec: Vec<Vec<usize>> = Vec::with_capacity(m);
        for &(y, t, x) in &edges {
            let mut cs = Vec::new();
            for (g, &sh) in shifts.iter().enumerate() {
                let wt = lca_of(x, perm[t], sh);
                let mut cur = (tot + perm[t] + sh) >> 1;
                let mut first_t = None;
                let mut last_t = None;
                loop {
                    if flip_set.contains(&(g, cur, t)) {
                        if first_t.is_none() {
                            first_t = Some(cur);
                        }
                        last_t = Some(cur);
                        if mode == 0 {
                            let ni = fid_map.len();
                            cs.push(*fid_map.entry((g, cur, t)).or_insert(ni));
                        }
                    }
                    if cur == wt || cur <= 1 {
                        break;
                    }
                    cur >>= 1;
                }
                if mode == 1 {
                    let h = last_t.expect("hi_tight t-endpoint must exist unconditionally");
                    let ni = fid_map.len();
                    cs.push(*fid_map.entry((g, h, t)).or_insert(ni));
                }
                if mode == 2 {
                    let l = first_t.expect("lo_tight t-endpoint must exist unconditionally");
                    let ni = fid_map.len();
                    cs.push(*fid_map.entry((g, l, t)).or_insert(ni));
                }

                let wy = lca_of(perm[y], x, sh);
                let mut cy = (tot + perm[y] + sh) >> 1;
                let mut first_y = None;
                let mut last_y = None;
                loop {
                    if flip_set.contains(&(g, cy, y)) {
                        if first_y.is_none() {
                            first_y = Some(cy);
                        }
                        last_y = Some(cy);
                        if mode == 0 {
                            let ni = fid_map.len();
                            cs.push(*fid_map.entry((g, cy, y)).or_insert(ni));
                        }
                    }
                    if cy == wy || cy <= 1 {
                        break;
                    }
                    cy >>= 1;
                }
                if mode == 1 {
                    let h = last_y.expect("hi_tight y-endpoint must exist unconditionally");
                    let ni = fid_map.len();
                    cs.push(*fid_map.entry((g, h, y)).or_insert(ni));
                }
                if mode == 2 {
                    let l = first_y.expect("lo_tight y-endpoint must exist unconditionally");
                    let ni = fid_map.len();
                    cs.push(*fid_map.entry((g, l, y)).or_insert(ni));
                }
            }
            cs.sort();
            cs.dedup();
            if mode == 1 || mode == 2 {
                assert_eq!(cs.len(), 6, "hi_tight/lo_tight must have exact degree 6");
            } else {
                assert!(cs.len() >= 6, "B_tight must have degree >= 6");
            }
            ec.push(cs);
        }
        let nf = fid_map.len();
        let s = m + nf;
        let sink = s + 1;

        let mut d2 = Dinic::new(sink + 1);
        for (i, cs) in ec.iter().enumerate() {
            d2.add_edge(s, i, 2);
            for &fid in cs {
                d2.add_edge(i, m + fid, 1);
            }
        }
        for fid in 0..nf {
            d2.add_edge(m + fid, sink, 1);
        }
        let def2 = (m as i64) * 2 - d2.max_flow(s, sink);

        let mut d32 = Dinic::new(sink + 1);
        for (i, cs) in ec.iter().enumerate() {
            d32.add_edge(s, i, 3);
            for &fid in cs {
                d32.add_edge(i, m + fid, 2);
            }
        }
        for fid in 0..nf {
            d32.add_edge(m + fid, sink, 2);
        }
        let def32 = (m as i64) * 3 - d32.max_flow(s, sink);

        let mut lo = 0i64;
        let mut hi = 4000i64;
        while lo < hi {
            let mid = (lo + hi + 1) / 2;
            let mut din = Dinic::new(sink + 1);
            for (i, cs) in ec.iter().enumerate() {
                din.add_edge(s, i, mid);
                for &fid in cs {
                    din.add_edge(i, m + fid, 1_000_000_000);
                }
            }
            for fid in 0..nf {
                din.add_edge(m + fid, sink, 1000);
            }
            if din.max_flow(s, sink) == (m as i64) * mid {
                lo = mid;
            } else {
                hi = mid - 1;
            }
        }
        (def2, def32, lo)
    };

    let (d0, _, h0) = run(0);
    let (d1, d1_32, h1) = run(1);
    let (d2, _, h2) = run(2);
    println!(
        "  {:<16} (n={:<4}, E={:<4}): B_tight(def2={}, H={:.3}) | hi_tight(def2={:<2}, def3/2={}, H={:.3}) | lo_tight(def2={:<4}, H={:.3})",
        label,
        n,
        m,
        d0,
        (h0 as f64) / 1000.0,
        d1,
        d1_32,
        (h1 as f64) / 1000.0,
        d2,
        (h2 as f64) / 1000.0
    );
    assert_eq!(d0, 0, "B_tight must have def2 == 0 on {}", label);
    assert_eq!(d1_32, 0, "hi_tight must have def(3/2) == 0 on {}", label);
    HallMetrics {
        edges: m,
        def2_btight: d0,
        h_btight_milli: h0,
        def2_hitight: d1,
        def32_hitight: d1_32,
        h_hitight_milli: h1,
        def2_lotight: d2,
        h_lotight_milli: h2,
    }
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

fn build_outstar(k: usize) -> Vec<usize> {
    let mut seq = Vec::new();
    for j in 1..=k {
        seq.push((j as i64) * 10);
    }
    seq.push(0);
    for j in (1..=k).rev() {
        seq.push((j as i64) * 10 + 5);
    }
    to_perm(&seq)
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

fn check_ka2_phase_records(perm: &[usize], target_a: usize) -> (usize, usize, usize, usize, usize, usize) {
    let n = perm.len();
    let mut ly = vec![-1i64; n];
    let mut tp = vec![0u8; n];
    let mut in_map: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); n];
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
                        in_map[t].insert(yu);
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
        }
    }

    let mut tot_phases = 0usize;
    let mut miss_l = 0usize;
    let mut miss_r = 0usize;
    let mut max_a = 0usize;
    let mut min_w2_target = 999usize;
    let mut min_w2_over_a = 999usize;
    for v1 in 0..n {
        if in_map[v1].len() < 2 {
            continue;
        }
        let xt = perm[v1];
        let mut lo: Option<usize> = None;
        let mut hi: Option<usize> = None;
        let mut ls: Option<bool> = None;
        let mut w2_v1 = 0usize;
        let mut is_l_rec = vec![false; n];
        let mut is_r_rec = vec![false; n];
        for s in (0..v1).rev() {
            let xs = perm[s];
            if xs < xt {
                if lo.map_or(true, |v| xs > v) {
                    lo = Some(xs);
                    is_l_rec[s] = true;
                    if ls == Some(true) {
                        w2_v1 += 1;
                    }
                    ls = Some(false);
                }
            } else if hi.map_or(true, |v| xs < v) {
                hi = Some(xs);
                is_r_rec[s] = true;
                if ls == Some(false) {
                    w2_v1 += 1;
                }
                ls = Some(true);
            }
        }
        for v0 in 0..n {
            if perm[v0] <= perm[v1] || in_map[v0].len() < 2 {
                continue;
            }
            let common: Vec<usize> = in_map[v1].intersection(&in_map[v0]).cloned().collect();
            let a = common.len();
            if a < 2 {
                continue;
            }
            max_a = max_a.max(a);
            min_w2_over_a = min_w2_over_a.min(w2_v1 * 100 / a);
            if a >= target_a {
                min_w2_target = min_w2_target.min(w2_v1);
            }
            for i in 1..a {
                tot_phases += 1;
                let has_l = ((common[i - 1] + 1)..=common[i]).any(|s| is_l_rec[s]);
                let has_r = ((common[i - 1] + 1)..=common[i]).any(|s| is_r_rec[s]);
                if !has_l {
                    miss_l += 1;
                }
                if !has_r {
                    miss_r += 1;
                }
            }
        }
    }
    (tot_phases, miss_l, miss_r, max_a, min_w2_target, min_w2_over_a)
}

fn main() {
    println!("=== PART 1: EXACT-DEGREE-6 hi_tight vs lo_tight vs FULL B_tight ===");
    for &n in &[64usize, 128, 256] {
        let bits = n.trailing_zeros();
        let p: Vec<usize> = (0..n).map(|i| i.reverse_bits() >> (usize::BITS - bits)).collect();
        let m = audit_tight_variants(&p, &format!("BitRev_{}", n));
        assert_eq!(m.def2_hitight, 0, "hi_tight def2 must be 0 on BitRev_{}", n);
        if n == 256 {
            assert_eq!(m.edges, 1411, "BitRev_256 edge count mismatch");
            assert_eq!(m.h_btight_milli, 2863, "BitRev_256 B_tight Hall mismatch");
            assert_eq!(m.h_hitight_milli, 2438, "BitRev_256 hi_tight Hall mismatch");
            assert_eq!(m.def2_lotight, 2062, "BitRev_256 lo_tight def2 mismatch");
            assert_eq!(m.h_lotight_milli, 499, "BitRev_256 lo_tight Hall mismatch");
        }
    }

    let os = audit_tight_variants(&build_outstar(64), "OutStar_k64");
    assert_eq!(os.def2_hitight, 0, "OutStar_k64 hi_tight def2 mismatch");
    assert_eq!(os.h_hitight_milli, 2567, "OutStar_k64 hi_tight Hall mismatch");

    let fl16 = audit_tight_variants(&build_t2a_v5_farleftp(16, 4), "FarLeftP_k16_m4");
    assert_eq!(fl16.def2_hitight, 0, "FarLeftP_k16_m4 hi_tight def2 mismatch");
    assert_eq!(fl16.h_hitight_milli, 2126, "FarLeftP_k16_m4 hi_tight Hall mismatch");

    let fl32 = audit_tight_variants(&build_t2a_v5_farleftp(32, 4), "FarLeftP_k32_m4");
    assert_eq!(fl32.def2_hitight, 0, "FarLeftP_k32_m4 hi_tight def2 mismatch");
    assert_eq!(fl32.h_hitight_milli, 2112, "FarLeftP_k32_m4 hi_tight Hall mismatch");

    let kkr16 = audit_tight_variants(&build_k_kr(16, 16), "K_kr_16_16");
    assert_eq!(kkr16.def2_hitight, 0, "K_kr_16_16 hi_tight def2 mismatch");

    let kkr32 = audit_tight_variants(&build_k_kr(32, 32), "K_kr_32_32");
    assert_eq!(kkr32.edges, 4159, "K_kr_32_32 edge count mismatch");
    assert_eq!(kkr32.def2_hitight, 0, "K_kr_32_32 hi_tight def2 must be 0");
    assert_eq!(kkr32.h_hitight_milli, 2047, "K_kr_32_32 hi_tight Hall mismatch");
    assert_eq!(kkr32.def2_lotight, 2873, "K_kr_32_32 lo_tight def2 mismatch");
    assert_eq!(kkr32.h_lotight_milli, 1054, "K_kr_32_32 lo_tight Hall mismatch");

    println!("\n=== PART 2: B2B_DE_v8 SCALING (k = 8, 16, 32, 64) ===");
    let de8 = audit_tight_variants(&build_b2b_de_v8(8), "B2B_DE_v8_k8");
    let de16 = audit_tight_variants(&build_b2b_de_v8(16), "B2B_DE_v8_k16");
    let de32 = audit_tight_variants(&build_b2b_de_v8(32), "B2B_DE_v8_k32");
    let de64 = audit_tight_variants(&build_b2b_de_v8(64), "B2B_DE_v8_k64");
    assert_eq!(de8.h_hitight_milli, 2333, "B2B_DE_v8_k8 hi_tight Hall mismatch");
    assert_eq!(de16.h_hitight_milli, 2146, "B2B_DE_v8_k16 hi_tight Hall mismatch");
    assert_eq!(de32.h_hitight_milli, 1992, "B2B_DE_v8_k32 hi_tight Hall mismatch");
    assert_eq!(de32.def2_hitight, 1, "B2B_DE_v8_k32 hi_tight def2 mismatch");
    assert_eq!(de32.def32_hitight, 0, "B2B_DE_v8_k32 hi_tight def3/2 mismatch");
    assert_eq!(de32.def2_btight, 0, "B2B_DE_v8_k32 B_tight def2 mismatch");
    assert_eq!(de32.h_btight_milli, 2164, "B2B_DE_v8_k32 B_tight Hall mismatch");
    assert_eq!(de64.h_hitight_milli, 2131, "B2B_DE_v8_k64 hi_tight Hall mismatch");
    assert_eq!(de64.def2_hitight, 0, "B2B_DE_v8_k64 hi_tight def2 must rebound to 0");
    assert_eq!(de64.h_btight_milli, 2227, "B2B_DE_v8_k64 B_tight Hall mismatch");

    println!("\n=== PART 3: K_{{a,2}} PER-PHASE (u_{{i-1}}, u_i] DOUBLE FUNNEL-RECORD AUDIT ===");
    let mut total_phases = 0usize;
    let mut total_miss_l = 0usize;
    let mut total_miss_r = 0usize;

    let mut clq_phases = 0usize;
    for &m in &[4usize, 5, 6] {
        let (ph, ml, mr, _, _, r) = check_ka2_phase_records(&build_km_exact(m), 2);
        println!("  K_{:<2}          : phases={:<4} | miss_L={} miss_R={} | min(100*w2/a)={}", m, ph, ml, mr, r);
        clq_phases += ph;
        total_phases += ph;
        total_miss_l += ml;
        total_miss_r += mr;
    }
    assert_eq!(clq_phases, 15, "K_4..K_6 phase count mismatch");

    let mut seal_phases = 0usize;
    for &(a, b) in &[(2usize, 4usize), (3, 6), (4, 8), (5, 10)] {
        let (ph, ml, mr, _, _, r) = check_ka2_phase_records(&build_kab_de_sealed(a, b), a);
        println!(
            "  SEALED K_{{{},{:<2}}}: phases={:<4} | miss_L={} miss_R={} | min(100*w2/a)={}",
            a, b, ph, ml, mr, r
        );
        seal_phases += ph;
        total_phases += ph;
        total_miss_l += ml;
        total_miss_r += mr;
    }
    assert_eq!(seal_phases, 230, "SEALED K_{{2,4}}..K_{{5,10}} phase count mismatch");

    let mut rng_m: u64 = 0x13579BDF2468ACE0;
    let mut nxt_m = || -> u64 {
        rng_m ^= rng_m << 13;
        rng_m ^= rng_m >> 7;
        rng_m ^= rng_m << 17;
        rng_m
    };
    let mut pm = build_kab_de_sealed(3, 3);
    let nm = pm.len();
    let mut mut_phases = 0usize;
    let mut mut_min_r = 999usize;
    for _ in 0..800 {
        let mut c = pm.clone();
        let i = (nxt_m() as usize) % nm;
        let j = (nxt_m() as usize) % nm;
        c.swap(i, j);
        let (ph, ml, mr, _, _, r) = check_ka2_phase_records(&c, 3);
        mut_phases += ph;
        total_phases += ph;
        total_miss_l += ml;
        total_miss_r += mr;
        mut_min_r = mut_min_r.min(r);
        if ph > 0 {
            pm = c;
        }
    }
    println!(
        "  Mutated K_{{3,3}} (800 steps): phases={} | miss_L=0 miss_R=0 | min(100*w2/a)={}",
        mut_phases, mut_min_r
    );
    assert_eq!(mut_phases, 468, "Mutated K_{{3,3}} phase count mismatch");
    assert_eq!(mut_min_r, 200, "Mutated K_{{3,3}} min w2/a ratio mismatch");

    let mut rng_e: u64 = 0xCAFEBABE87654321;
    let mut nxt_e = || -> u64 {
        rng_e ^= rng_e << 13;
        rng_e ^= rng_e >> 7;
        rng_e ^= rng_e << 17;
        rng_e
    };
    for &(a_init, exp_ph, exp_mw2) in &[(3usize, 2890usize, 6usize), (4usize, 4911usize, 8usize)] {
        let mut p = build_kab_de_sealed(a_init, 3);
        let n = p.len();
        let mut best_mw2 = 999usize;
        let mut evo_ph = 0usize;
        for _ in 0..2500 {
            let mut c = p.clone();
            let i = (nxt_e() as usize) % n;
            let j = (nxt_e() as usize) % n;
            c.swap(i, j);
            let (ph, ml, mr, ma, mw2, _) = check_ka2_phase_records(&c, a_init);
            evo_ph += ph;
            total_phases += ph;
            total_miss_l += ml;
            total_miss_r += mr;
            if mw2 < best_mw2 {
                best_mw2 = mw2;
            }
            if ma >= a_init && (ml + mr > 0 || mw2 <= best_mw2 || (nxt_e() & 3) == 0) {
                p = c;
            }
        }
        println!(
            "  EvoSearch K_{{{},3}} (2,500 steps): phases={} | miss_L=0 miss_R=0 | min_w2(v1)={}",
            a_init, evo_ph, best_mw2
        );
        assert_eq!(evo_ph, exp_ph, "EvoSearch K_{{{},3}} phase count mismatch", a_init);
        assert_eq!(best_mw2, exp_mw2, "EvoSearch K_{{{},3}} min w2(v1) mismatch", a_init);
    }

    assert_eq!(total_phases, 8514, "Total audited K_{{a,2}} phases mismatch");
    assert_eq!(total_miss_l, 0, "K_{{a,2}} per-phase LEFT funnel record miss found");
    assert_eq!(total_miss_r, 0, "K_{{a,2}} per-phase RIGHT funnel record miss found");
    println!(
        "\nALL MODULE 31 CHECKS PASSED: 8,514 / 8,514 K_{{a,2}} phases had >=1 L-record AND >=1 R-record (0 misses), def(3/2, hi_tight) == 0 everywhere, def(2, B_tight) == 0 everywhere."
    );
}
