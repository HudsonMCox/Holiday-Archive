// Independent Pure-Rust Verifier for Module 22:
// Two-Endpoint Max-Flow Orientability of G_BB (cap = w2) and G_2A (cap = w3/2),
// Double-Elevator Per-Step B_from_B Refutation (B2B_DE_v8_k64), 32-Clone T2A_V5_m32_k32,
// Multi-Zone K_kr_k32_r32, BitRev_16384 Scaling, and Exhaustive 8! Flow Audit.
// Zero external dependencies. Compile with: rustc -O dynopt_two_endpoint_flow_orientability_verifier.rs

use std::collections::{BTreeMap, VecDeque};

struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Self { Self(seed) }
    fn next(&mut self) -> u64 { let mut x = self.0; x ^= x << 13; x ^= x >> 7; x ^= x << 17; self.0 = x; x }
    fn usize(&mut self, m: usize) -> usize { (self.next() as usize) % m }
    fn shuffle(&mut self, a: &mut [usize]) { for i in (1..a.len()).rev() { let j = self.usize(i + 1); a.swap(i, j); } }
}

struct DyadicTracker { size: usize, shift: usize, last_side: Vec<u8> }
impl DyadicTracker {
    fn new(n: usize, shift: usize) -> Self {
        let mut p2 = 1usize; while p2 < n { p2 <<= 1; }
        Self { size: p2 * 2, shift, last_side: vec![0u8; p2 * 2] }
    }
    fn step(&mut self, x: usize) -> i64 {
        let pos = x + self.shift;
        let mut node = 1usize; let mut lo = 0usize; let mut hi = self.size;
        let mut alts = 0i64;
        while hi - lo > 1 {
            let mid = (lo + hi) / 2;
            let side = if pos < mid { 1u8 } else { 2u8 };
            if self.last_side[node] != 0 && self.last_side[node] != side { alts += 1; }
            self.last_side[node] = side;
            if pos < mid { node = node * 2; hi = mid; } else { node = node * 2 + 1; lo = mid; }
        }
        alts
    }
}

#[derive(Clone)]
struct FEdge { to: usize, rev: usize, cap: i64 }
struct Dinic { adj: Vec<Vec<FEdge>>, level: Vec<i32>, it: Vec<usize> }
impl Dinic {
    fn new(n: usize) -> Self { Self { adj: vec![Vec::new(); n], level: vec![0; n], it: vec![0; n] } }
    fn add_edge(&mut self, u: usize, v: usize, cap: i64) {
        let a = self.adj[u].len(); let b = self.adj[v].len();
        self.adj[u].push(FEdge { to: v, rev: b, cap });
        self.adj[v].push(FEdge { to: u, rev: a, cap: 0 });
    }
    fn bfs(&mut self, s: usize, t: usize) -> bool {
        self.level.fill(-1); let mut q = VecDeque::new();
        self.level[s] = 0; q.push_back(s);
        while let Some(u) = q.pop_front() {
            for e in &self.adj[u] { if e.cap > 0 && self.level[e.to] < 0 { self.level[e.to] = self.level[u] + 1; q.push_back(e.to); } }
        }
        self.level[t] >= 0
    }
    fn dfs(&mut self, u: usize, t: usize, f: i64) -> i64 {
        if u == t { return f; }
        while self.it[u] < self.adj[u].len() {
            let i = self.it[u];
            let (to, rev, cap) = { let e = &self.adj[u][i]; (e.to, e.rev, e.cap) };
            if cap > 0 && self.level[to] == self.level[u] + 1 {
                let p = self.dfs(to, t, f.min(cap));
                if p > 0 { self.adj[u][i].cap -= p; self.adj[to][rev].cap += p; return p; }
            }
            self.it[u] += 1;
        }
        0
    }
    fn max_flow(&mut self, s: usize, t: usize) -> i64 {
        let mut flow = 0;
        while self.bfs(s, t) { self.it.fill(0); loop { let p = self.dfs(s, t, i64::MAX / 4); if p == 0 { break; } flow += p; } }
        flow
    }
}

fn orient_deficit(n: usize, edges: &[(usize, usize)], weight: i64, cap: &[i64]) -> i64 {
    if edges.is_empty() { return 0; }
    let mut map: BTreeMap<(usize, usize), i64> = BTreeMap::new();
    for &(u, v) in edges { *map.entry((u, v)).or_insert(0) += weight; }
    let m = map.len(); let s = 0; let e_off = 1; let v_off = 1 + m; let t = v_off + n;
    let mut d = Dinic::new(t + 1);
    let mut total_req = 0i64;
    for (i, (&(u, v), &req)) in map.iter().enumerate() {
        total_req += req;
        d.add_edge(s, e_off + i, req);
        d.add_edge(e_off + i, v_off + u, req);
        d.add_edge(e_off + i, v_off + v, req);
    }
    for v in 0..n { if cap[v] > 0 { d.add_edge(v_off + v, t, cap[v]); } }
    total_req - d.max_flow(s, t)
}

struct FlowAudit {
    bb: i64, w2: i64, t2a: i64, w3: i64,
    def_bb_1w2: i64, def_2a_halfw3: i64,
    target_b2b_l: i64, target_w3: i64, target_w2: i64,
}

fn eval_flow(perm: &[usize], target_xt: Option<usize>) -> FlowAudit {
    let n = perm.len();
    let mut p2 = 1usize; while p2 < n { p2 <<= 1; }
    let mut d0 = DyadicTracker::new(n, 0);
    let mut d1 = DyadicTracker::new(n, p2 / 3);
    let mut d2 = DyadicTracker::new(n, (2 * p2) / 3);
    let mut ly = vec![-1i64; n]; let mut top_type = vec![0u8; n];
    let mut w3 = vec![0i64; n]; let mut w2 = vec![0i64; n];
    let mut e_bb: Vec<(usize, usize)> = Vec::new();
    let mut e_2a: Vec<(usize, usize)> = Vec::new();
    let mut target_b2b_l = 0i64; let mut target_w3 = 0i64; let mut target_w2 = 0i64;

    for t in 0..n {
        let xt = perm[t];
        w3[t] = d0.step(xt) + d1.step(xt) + d2.step(xt);
        let mut lo: Option<usize> = None; let mut hi: Option<usize> = None;
        let mut ls: Option<bool> = None; let mut cw2 = 0i64;
        for s in (0..t).rev() {
            let xs = perm[s];
            if xs < xt { if lo.map_or(true, |v| xs > v) { lo = Some(xs); if ls == Some(true) { cw2 += 1; } ls = Some(false); } }
            else if hi.map_or(true, |v| xs < v) { hi = Some(xs); if ls == Some(false) { cw2 += 1; } ls = Some(true); }
        }
        w2[t] = cw2;
        let mut touched: Vec<(usize, u8)> = vec![(xt, 0)];
        let mut bl = 0i64;
        let mut by = -1i64;
        for x in (0..xt).rev() {
            let y = ly[x];
            if y > by {
                by = y; let px = perm[y as usize];
                let ntp = if px == x { 1 } else if px < x { e_2a.push((y as usize, t)); 2 }
                    else { if top_type[x] == 3 { e_bb.push((y as usize, t)); bl += 1; } 3 };
                touched.push((x, ntp));
            }
        }
        let mut byr = -1i64;
        for x in (xt + 1)..n {
            let y = ly[x];
            if y > byr {
                byr = y; let px = perm[y as usize];
                let ntp = if px == x { 1 } else if px > x { e_2a.push((y as usize, t)); 2 }
                    else { if top_type[x] == 3 { e_bb.push((y as usize, t)); } 3 };
                touched.push((x, ntp));
            }
        }
        for &(x, ntp) in &touched { ly[x] = t as i64; top_type[x] = ntp; }
        if target_xt == Some(xt) { target_b2b_l = bl; target_w3 = w3[t]; target_w2 = cw2; }
    }
    FlowAudit {
        bb: e_bb.len() as i64, w2: w2.iter().sum(),
        t2a: e_2a.len() as i64, w3: w3.iter().sum(),
        def_bb_1w2: orient_deficit(n, &e_bb, 1, &w2),
        def_2a_halfw3: orient_deficit(n, &e_2a, 2, &w3),
        target_b2b_l, target_w3, target_w2,
    }
}

fn build_b2b_de_v8(k: usize) -> (Vec<usize>, usize) {
    let stride = 10; let left_total = (k + 2) * stride; let xt = left_total + 4;
    let w = xt + 1; let wp = xt + 3 * k + 16; let n = wp + 5 * k + 32;
    let mut used = vec![false; n]; let mut out = Vec::with_capacity(n);
    let mut pu = |x: usize| { if x < n && !used[x] { used[x] = true; out.push(x); } };
    pu(w); pu(wp);
    for j in 0..k {
        let base = left_total - (j + 1) * stride;
        let gj = base + 1; let d2 = base + 2; let hj = base + 4; let xj = base + 6;
        let x_blk = base + 7; let x_buf = base + 8;
        let sj = wp + 4 + 3 * (k - j) + 2; let sjp = wp + 4 + 3 * (k - j) + 1; let qj = wp + 4 + 3 * (k - j);
        let rl1 = xt + 4 + 3 * (k - j) + 2; let rl2 = xt + 4 + 3 * (k - j) + 1; let rj = xt + 4 + 3 * (k - j);
        pu(x_buf); pu(x_blk); pu(rl1); pu(rl2); pu(sj); pu(sjp);
        pu(xj); pu(hj); pu(d2); pu(qj); pu(gj); pu(rj);
    }
    pu(xt + 2); pu(xt); for x in 0..n { pu(x); } (out, xt)
}

fn build_t2a_v5(k: usize, m: usize) -> Vec<usize> {
    let stride = 2 * m + 4; let left_total = (k + 2) * stride; let xt = left_total + 4; let n = xt + 3 * k + 24;
    let mut used = vec![false; n]; let mut out = Vec::with_capacity(n);
    let mut pu = |x: usize| { if x < n && !used[x] { used[x] = true; out.push(x); } };
    pu(xt + 1);
    for j in 0..k { let base = left_total - (j + 1) * stride; let rj = xt + 4 + 2 * (k - j) + 1; let rjp = xt + 4 + 2 * (k - j); for r in 0..m { pu(base + 3 + 2 * r); } pu(rj); pu(rjp); pu(base + 1); }
    pu(xt + 2); pu(xt); for x in 0..n { pu(x); } out
}

fn build_k_kr_t2a(k: usize, r: usize) -> Vec<usize> {
    let p_area = k + 4; let zone_w = 2 * k + 8; let n = p_area + r * zone_w + 2 * k + 16;
    let mut used = vec![false; n]; let mut out = Vec::with_capacity(n);
    let mut pu = |x: usize| { if x < n && !used[x] { used[x] = true; out.push(x); } };
    for j in 0..k {
        for z in 0..r { pu(p_area + z * zone_w + 2 * (k - j)); }
        pu(p_area + r * zone_w + 2 + j); pu(k + 1 - j);
    }
    for z in 0..r { pu(p_area + z * zone_w + 2 * k + 4); }
    for x in 0..n { pu(x); } out
}

fn bitrev(n: usize) -> Vec<usize> {
    let bits = n.trailing_zeros();
    (0..n).map(|i| i.reverse_bits() >> (usize::BITS - bits)).collect()
}

fn eval_bitrev_fast(n: usize) -> (i64, i64) {
    let perm = bitrev(n);
    let mut p2 = 1usize; while p2 < n { p2 <<= 1; }
    let mut d0 = DyadicTracker::new(n, 0);
    let mut d1 = DyadicTracker::new(n, p2 / 3);
    let mut d2 = DyadicTracker::new(n, (2 * p2) / 3);
    let mut ly = vec![-1i64; n];
    let mut t2a = 0i64; let mut w3 = 0i64;
    for t in 0..n {
        let xt = perm[t];
        w3 += d0.step(xt) + d1.step(xt) + d2.step(xt);
        let mut touched = vec![xt];
        let mut by = -1i64;
        for x in (0..xt).rev() { let y = ly[x]; if y > by { touched.push(x); by = y; let px = perm[y as usize]; if px < x { t2a += 1; } } }
        let mut byr = -1i64;
        for x in (xt + 1)..n { let y = ly[x]; if y > byr { touched.push(x); byr = y; let px = perm[y as usize]; if px > x { t2a += 1; } } }
        for &x in &touched { ly[x] = t as i64; }
    }
    (t2a, w3)
}

fn main() {
    println!("================================================================================");
    println!("  MODULE 22 VERIFIER: TWO-ENDPOINT MAX-FLOW ORIENTABILITY (G_BB & G_2A)");
    println!("================================================================================");

    // 1. Exhaustive 8! = 40,320 perms: exact zero-deficit two-endpoint flow on BOTH G_BB (1*w2) and G_2A (w3/2)
    let mut p8: Vec<usize> = (0..8).collect();
    let mut cnt8 = 0usize;
    loop {
        let f = eval_flow(&p8, None);
        assert_eq!(f.def_bb_1w2, 0);
        assert_eq!(f.def_2a_halfw3, 0);
        cnt8 += 1;
        let mut i = p8.len() - 1; while i > 0 && p8[i - 1] >= p8[i] { i -= 1; }
        if i == 0 { break; }
        let mut j = p8.len() - 1; while p8[j] <= p8[i - 1] { j -= 1; }
        p8.swap(i - 1, j); p8[i..].reverse();
    }
    assert_eq!(cnt8, 40320);
    println!("[PASS] Exhaustive 8! (40,320 perms): def(G_BB -> 1*w2)=0, def(2*G_2A -> 1*w3)=0");

    // 2. B2B_DE_v8_k64: per-step b2b_L=64 vs w3=5, w2=2 (+57 gap), yet exact zero flow deficit on BOTH G_BB & G_2A!
    let (pde, xtde) = build_b2b_de_v8(64);
    let fde = eval_flow(&pde, Some(xtde));
    assert_eq!((fde.target_b2b_l, fde.target_w3, fde.target_w2), (64, 5, 2));
    assert_eq!((fde.bb, fde.w2, fde.t2a, fde.w3), (227, 1453, 1796, 6098));
    assert_eq!((fde.def_bb_1w2, fde.def_2a_halfw3), (0, 0));
    println!("[PASS] B2B_DE_v8_k64: per-step b2b_L=64 (gap +57), yet def_bb=0 & def_2a_half=0");

    // 3. 32-Clone T2A_V5_m32_k32 (n=2,436) & Multi-Zone K_kr_k32_r32 (n=2,420)
    let fv5 = eval_flow(&build_t2a_v5(32, 32), None);
    assert_eq!((fv5.bb, fv5.w2, fv5.t2a, fv5.w3), (2154, 3471, 2307, 13941));
    assert_eq!((fv5.def_bb_1w2, fv5.def_2a_halfw3), (0, 0));
    let fkr = eval_flow(&build_k_kr_t2a(32, 32), None);
    assert_eq!((fkr.bb, fkr.w2, fkr.t2a, fkr.w3), (1185, 5443, 3232, 17311));
    assert_eq!((fkr.def_bb_1w2, fkr.def_2a_halfw3), (0, 0));
    println!("[PASS] T2A_V5_m32_k32 & K_kr_k32_r32: def_bb=0 & def_2a_half=0");

    // 4. BitRev_1024 exact flow + BitRev_16384 asymptotic Radon ceiling (T2A/W3 = 0.3687 < 3/8)
    let fbr = eval_flow(&bitrev(1024), None);
    assert_eq!((fbr.def_bb_1w2, fbr.def_2a_halfw3), (0, 0));
    let (t2a_16k, w3_16k) = eval_bitrev_fast(16384);
    assert_eq!((t2a_16k, w3_16k), (188419, 511066));
    assert!(8 * t2a_16k <= 3 * w3_16k);
    println!("[PASS] BitRev_1024 (def=0,0) & BitRev_16384 (T2A=188419, W3=511066, ratio=0.3687 < 3/8)");

    // 5. Random n=64, 128 sweep
    let mut rng = Rng::new(20260022);
    for &(n, reps) in &[(64usize, 100usize), (128, 40)] {
        for _ in 0..reps {
            let mut p: Vec<usize> = (0..n).collect(); rng.shuffle(&mut p);
            let f = eval_flow(&p, None);
            assert_eq!((f.def_bb_1w2, f.def_2a_halfw3), (0, 0));
        }
    }
    println!("[PASS] Random n=64..128 (140 sequences): def_bb=0 & def_2a_half=0 everywhere.");
    println!("ALL MODULE 22 CHECKS PASSED (0 VIOLATIONS).");
}
