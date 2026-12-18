// Independent Pure-Rust Verifier for Module 24:
// Unconditional Wilber-2 Multiplicity Law (t2B >= 2 => w2 >= 2), w2 = 1 Degree-2 Contraction,
// Euler Betti-Number Cycle-Excess Density on G_BB, Unconditional Three-Grid Base Floor (w3 >= 3),
// and Honest K_kr(k, r) 9LCA Flip-Collision Scaling Audit.
// Zero external dependencies; compiles cleanly under `rustc -O`.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

struct DyadicGrid {
    size: usize,
    shift: usize,
    last_side: Vec<u8>,
}

impl DyadicGrid {
    fn new(n: usize, shift: usize) -> Self {
        let mut p2 = 1usize;
        while p2 < n {
            p2 <<= 1;
        }
        Self {
            size: p2 * 2,
            shift,
            last_side: vec![0u8; p2 * 2],
        }
    }

    fn step_flips(&mut self, x: usize) -> Vec<usize> {
        let pos = x + self.shift;
        let mut node = 1usize;
        let mut lo = 0usize;
        let mut hi = self.size;
        let mut flips = Vec::new();
        while hi - lo > 1 {
            let mid = (lo + hi) / 2;
            let side = if pos < mid { 1u8 } else { 2u8 };
            if self.last_side[node] != 0 && self.last_side[node] != side {
                flips.push(node);
            }
            self.last_side[node] = side;
            if pos < mid {
                node *= 2;
                hi = mid;
            } else {
                node = node * 2 + 1;
                lo = mid;
            }
        }
        flips
    }
}

fn lca_node(size: usize, shift: usize, a: usize, b: usize) -> usize {
    let pa = a + shift;
    let pb = b + shift;
    let mut node = 1usize;
    let mut lo = 0usize;
    let mut hi = size;
    while hi - lo > 1 {
        let mid = (lo + hi) / 2;
        if (pa < mid) != (pb < mid) {
            return node;
        }
        if pa < mid {
            node *= 2;
            hi = mid;
        } else {
            node = node * 2 + 1;
            lo = mid;
        }
    }
    node
}

struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Self {
        Self(seed)
    }
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn shuffle(&mut self, a: &mut [usize]) {
        for i in (1..a.len()).rev() {
            let j = (self.next() as usize) % (i + 1);
            a.swap(i, j);
        }
    }
}

fn next_perm(a: &mut [usize]) -> bool {
    let n = a.len();
    if n < 2 {
        return false;
    }
    let mut i = n - 2;
    while a[i] >= a[i + 1] {
        if i == 0 {
            return false;
        }
        i -= 1;
    }
    let mut j = n - 1;
    while a[j] <= a[i] {
        j -= 1;
    }
    a.swap(i, j);
    a[i + 1..].reverse();
    true
}

struct Dinic {
    g: Vec<Vec<(usize, i64, usize)>>,
    lvl: Vec<i32>,
    ptr: Vec<usize>,
}

impl Dinic {
    fn new(n: usize) -> Self {
        Self {
            g: vec![Vec::new(); n],
            lvl: vec![0; n],
            ptr: vec![0; n],
        }
    }
    fn add(&mut self, u: usize, v: usize, c: i64) {
        let a = self.g[u].len();
        let b = self.g[v].len();
        self.g[u].push((v, c, b));
        self.g[v].push((u, 0, a));
    }
    fn bfs(&mut self, s: usize, t: usize) -> bool {
        self.lvl.fill(-1);
        self.lvl[s] = 0;
        let mut q = VecDeque::new();
        q.push_back(s);
        while let Some(u) = q.pop_front() {
            for &(v, c, _) in &self.g[u] {
                if c > 0 && self.lvl[v] < 0 {
                    self.lvl[v] = self.lvl[u] + 1;
                    q.push_back(v);
                }
            }
        }
        self.lvl[t] >= 0
    }
    fn dfs(&mut self, u: usize, t: usize, f: i64) -> i64 {
        if u == t || f == 0 {
            return f;
        }
        while self.ptr[u] < self.g[u].len() {
            let (v, c, rev) = self.g[u][self.ptr[u]];
            if c > 0 && self.lvl[v] == self.lvl[u] + 1 {
                let pushed = self.dfs(v, t, f.min(c));
                if pushed > 0 {
                    self.g[u][self.ptr[u]].1 -= pushed;
                    self.g[v][rev].1 += pushed;
                    return pushed;
                }
            }
            self.ptr[u] += 1;
        }
        0
    }
    fn max_flow(&mut self, s: usize, t: usize) -> i64 {
        let mut flow = 0;
        while self.bfs(s, t) {
            self.ptr.fill(0);
            loop {
                let p = self.dfs(s, t, i64::MAX / 4);
                if p == 0 {
                    break;
                }
                flow += p;
            }
        }
        flow
    }
}

struct Trace {
    n: usize,
    perm: Vec<usize>,
    w2: Vec<usize>,
    w3: Vec<usize>,
    flips: Vec<BTreeSet<(usize, usize)>>,
    grids_size: usize,
    shifts: [usize; 3],
    t2b_cnt: Vec<usize>,
    in_bb: Vec<usize>,
    out_bb: Vec<usize>,
    t2a_edges: Vec<(usize, usize, usize)>,
    b2b_edges: Vec<(usize, usize)>,
}

fn trace_perm(perm: &[usize]) -> Trace {
    let n = perm.len();
    let mut p2 = 1usize;
    while p2 < n {
        p2 <<= 1;
    }
    let shifts = [0, p2 / 3, (2 * p2) / 3];
    let mut gs = [
        DyadicGrid::new(n, shifts[0]),
        DyadicGrid::new(n, shifts[1]),
        DyadicGrid::new(n, shifts[2]),
    ];
    let mut ly = vec![-1i64; n];
    let mut tp = vec![0u8; n];
    let mut w2 = vec![0usize; n];
    let mut w3 = vec![0usize; n];
    let mut flips = vec![BTreeSet::new(); n];
    let mut t2b_cnt = vec![0usize; n];
    let mut in_bb = vec![0usize; n];
    let mut out_bb = vec![0usize; n];
    let mut t2a_edges = Vec::new();
    let mut b2b_edges = Vec::new();

    for t in 0..n {
        let xt = perm[t];
        for g in 0..3 {
            let fl = gs[g].step_flips(xt);
            w3[t] += fl.len();
            for node in fl {
                flips[t].insert((g, node));
            }
        }
        let mut lo: Option<usize> = None;
        let mut hi: Option<usize> = None;
        let mut ls: Option<bool> = None;
        let mut cw2 = 0usize;
        for s in (0..t).rev() {
            let xs = perm[s];
            if xs < xt {
                if lo.map_or(true, |v| xs > v) {
                    lo = Some(xs);
                    if ls == Some(true) {
                        cw2 += 1;
                    }
                    ls = Some(false);
                }
            } else if hi.map_or(true, |v| xs < v) {
                hi = Some(xs);
                if ls == Some(false) {
                    cw2 += 1;
                }
                ls = Some(true);
            }
        }
        w2[t] = cw2;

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
                    t2a_edges.push((x, yu, t));
                    2
                } else {
                    t2b_cnt[t] += 1;
                    if tp[x] == 3 {
                        in_bb[t] += 1;
                        out_bb[yu] += 1;
                        b2b_edges.push((yu, t));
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
                    t2a_edges.push((x, yu, t));
                    2
                } else {
                    t2b_cnt[t] += 1;
                    if tp[x] == 3 {
                        in_bb[t] += 1;
                        out_bb[yu] += 1;
                        b2b_edges.push((yu, t));
                    }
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

    Trace {
        n,
        perm: perm.to_vec(),
        w2,
        w3,
        flips,
        grids_size: p2 * 2,
        shifts,
        t2b_cnt,
        in_bb,
        out_bb,
        t2a_edges,
        b2b_edges,
    }
}

fn check_core_and_laws(tr: &Trace) -> (usize, usize, i64) {
    // 1. Unconditional w3(t) >= 3 for all t >= 1
    for t in 1..tr.n {
        assert!(tr.w3[t] >= 3, "w3({}) = {} < 3", t, tr.w3[t]);
    }
    // 2. Unconditional t2B(t) >= 2 => w2(t) >= 2, and w2(v) == 1 => deg_BB(v) <= 2
    for v in 0..tr.n {
        if tr.t2b_cnt[v] >= 2 {
            assert!(tr.w2[v] >= 2, "t2B({}) = {} but w2 = {}", v, tr.t2b_cnt[v], tr.w2[v]);
        }
        if tr.w2[v] == 1 {
            assert!(tr.in_bb[v] <= 1);
            assert!(tr.out_bb[v] <= 1);
            assert!(tr.in_bb[v] + tr.out_bb[v] <= 2);
        }
    }
    // 3. 2-core Euler Betti vs excess Wilber-2
    let mut adj = vec![BTreeSet::new(); tr.n];
    for &(y, t) in &tr.b2b_edges {
        adj[y].insert(t);
        adj[t].insert(y);
    }
    let mut deg: Vec<usize> = adj.iter().map(|s| s.len()).collect();
    let mut al: Vec<bool> = deg.iter().map(|&d| d > 0).collect();
    loop {
        let mut ch = false;
        for v in 0..tr.n {
            if al[v] && deg[v] <= 1 {
                al[v] = false;
                ch = true;
                for &u in &adj[v] {
                    if al[u] {
                        deg[u] -= 1;
                    }
                }
            }
        }
        if !ch {
            break;
        }
    }
    let core2: Vec<usize> = (0..tr.n).filter(|&v| al[v]).collect();
    if core2.is_empty() {
        return (0, 0, 0);
    }
    let mut min_w2 = usize::MAX;
    let mut e2 = 0usize;
    for &v in &core2 {
        min_w2 = min_w2.min(tr.w2[v]);
        for &u in &adj[v] {
            if u > v && al[u] {
                e2 += 1;
            }
        }
    }
    let mut vis = vec![false; tr.n];
    let mut comps = 0usize;
    for &v in &core2 {
        if !vis[v] {
            comps += 1;
            let mut st = vec![v];
            vis[v] = true;
            while let Some(x) = st.pop() {
                for &u in &adj[x] {
                    if al[u] && !vis[u] {
                        vis[u] = true;
                        st.push(u);
                    }
                }
            }
        }
    }
    let betti = (e2 as i64) - (core2.len() as i64) + (comps as i64);
    let excess: i64 = core2.iter().map(|&v| (tr.w2[v] as i64) - 1).sum();
    assert!(min_w2 >= 2, "w2=1 vertex in 2-core");
    assert!(betti <= excess, "betti {} > excess {}", betti, excess);
    (core2.len(), min_w2, betti - excess)
}

fn densest_bb_subgraph(tr: &Trace) -> (usize, usize, usize) {
    if tr.b2b_edges.is_empty() {
        return (0, 0, 0);
    }
    let scale = 10000i64;
    let mut lo = 0i64;
    let mut hi = 2 * scale;
    let mut best_s = Vec::new();
    for _ in 0..20 {
        let mid = (lo + hi) / 2;
        let m = tr.b2b_edges.len();
        let src = tr.n + m;
        let snk = src + 1;
        let mut d = Dinic::new(snk + 1);
        for (ei, &(y, t)) in tr.b2b_edges.iter().enumerate() {
            d.add(src, tr.n + ei, scale);
            d.add(tr.n + ei, y, scale * 10);
            d.add(tr.n + ei, t, scale * 10);
        }
        for v in 0..tr.n {
            if tr.w2[v] > 0 {
                d.add(v, snk, mid * (tr.w2[v] as i64));
            }
        }
        let flow = d.max_flow(src, snk);
        if (m as i64) * scale - flow > 0 {
            lo = mid;
            best_s = (0..tr.n).filter(|&v| d.lvl[v] >= 0).collect();
        } else {
            hi = mid;
        }
    }
    let sset: BTreeSet<usize> = best_s.into_iter().collect();
    let es = tr
        .b2b_edges
        .iter()
        .filter(|&&(y, t)| sset.contains(&y) && sset.contains(&t))
        .count();
    let ws: usize = sset.iter().map(|&v| tr.w2[v]).sum();
    (sset.len(), es, ws)
}

fn greedy_9lca_coll(tr: &Trace) -> usize {
    let mut flip_load: BTreeMap<(usize, usize, usize), usize> = BTreeMap::new();
    let mut row_load = vec![0usize; tr.n];
    for &(x, y, t) in &tr.t2a_edges {
        let py = tr.perm[y];
        let pt = tr.perm[t];
        let mut cands: BTreeSet<(usize, usize, usize)> = BTreeSet::new();
        for g in 0..3 {
            for &(a, b) in &[(py, pt), (x, pt), (py, x)] {
                let u = lca_node(tr.grids_size, tr.shifts[g], a, b);
                if tr.flips[t].contains(&(g, u)) {
                    cands.insert((t, g, u));
                }
                if tr.flips[y].contains(&(g, u)) {
                    cands.insert((y, g, u));
                }
            }
        }
        if !cands.is_empty() {
            let best = *cands
                .iter()
                .min_by_key(|k| {
                    let fl = flip_load.get(*k).copied().unwrap_or(0);
                    (fl, row_load[k.0] * 1000 / tr.w3[k.0].max(1))
                })
                .unwrap();
            *flip_load.entry(best).or_insert(0) += 1;
            row_load[best.0] += 1;
        }
    }
    flip_load.values().copied().max().unwrap_or(0)
}

fn bitrev(n: usize) -> Vec<usize> {
    let bits = n.trailing_zeros();
    (0..n)
        .map(|i| i.reverse_bits() >> (usize::BITS - bits))
        .collect()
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
        let gj = base + 1;
        let d2 = base + 2;
        let hj = base + 4;
        let xj = base + 6;
        let x_blk = base + 7;
        let x_buf = base + 8;
        let sj = wp + 4 + 3 * (k - j) + 2;
        let sjp = wp + 4 + 3 * (k - j) + 1;
        let qj = wp + 4 + 3 * (k - j);
        let rl1 = xt + 4 + 3 * (k - j) + 2;
        let rl2 = xt + 4 + 3 * (k - j) + 1;
        let rj = xt + 4 + 3 * (k - j);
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

fn build_b2b_funnel(k: usize) -> Vec<usize> {
    let n = 2 * k + 8;
    let mut used = vec![false; n];
    let mut out = Vec::with_capacity(n);
    let mut pu = |x: usize| {
        if x < n && !used[x] {
            used[x] = true;
            out.push(x);
        }
    };
    pu(0);
    for j in 0..k {
        pu(n - 1 - j);
    }
    for x in 0..n {
        pu(x);
    }
    out
}

fn build_k_kr_t2a(k: usize, r: usize) -> Vec<usize> {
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
            pu(p_area + z * zone_w + 2 * (k - j));
        }
        pu(p_area + r * zone_w + 2 + j);
        pu(k + 1 - j);
    }
    for z in 0..r {
        pu(p_area + z * zone_w + 2 * k + 4);
    }
    for x in 0..n {
        pu(x);
    }
    out
}

fn build_samedir(k: usize, m: usize) -> Vec<usize> {
    let stride = 6 * m + 8;
    let left_total = (k + 2) * stride;
    let xt = left_total + 4;
    let n = xt + 2 * k + 32;
    let mut used = vec![false; n];
    let mut out = Vec::with_capacity(n);
    let mut pu = |x: usize| {
        if x < n && !used[x] {
            used[x] = true;
            out.push(x);
        }
    };
    for j in 0..k {
        let base = left_total - (j + 1) * stride;
        for r in (0..m - 1).rev() {
            pu(base + 8 + 6 * r);
            pu(base + 7 + 6 * r);
            pu(base + 6 + 6 * r);
        }
        pu(xt + k + 10 + j);
    }
    pu(xt + 1);
    for j in 0..k {
        let base = left_total - (j + 1) * stride;
        for r in (0..m).rev() {
            pu(base + 4 + 6 * r);
        }
        pu(base + 1);
        pu(xt + 4 + k - j);
    }
    pu(xt + 2);
    pu(xt);
    for x in 0..n {
        pu(x);
    }
    out
}

fn main() {
    println!("==========================================================================================");
    println!("  MODULE 24 VERIFIER: WILBER-2 MULTIPLICITY, CYCLE-EXCESS DENSITY, & THREE-GRID FLOOR");
    println!("==========================================================================================");

    // 1. Exhaustive 8! = 40,320 check of w3 >= 3, t2B >= 2 => w2 >= 2, and w2 = 1 => deg_BB <= 2
    let mut p8: Vec<usize> = (0..8).collect();
    let mut cnt8 = 0usize;
    loop {
        let tr = trace_perm(&p8);
        check_core_and_laws(&tr);
        cnt8 += 1;
        if !next_perm(&mut p8) {
            break;
        }
    }
    assert_eq!(cnt8, 40320);
    println!(
        "[PASS] 1. Exhaustive 8! = 40,320: 0 violations of w3(t)>=3, t2B>=2=>w2>=2, w2=1=>deg_BB<=2"
    );

    // 2. K4_K22_W64 3-core Betti-excess & densest-subgraph tree verification
    let k4_witness: Vec<usize> = vec![
        0, 51, 42, 37, 35, 50, 27, 28, 29, 49, 21, 12, 11, 44, 7, 59, 43, 41, 31, 33, 5, 23, 48,
        30, 22, 63, 61, 57, 25, 24, 18, 17, 56, 16, 13, 55, 52, 4, 40, 8, 26, 3, 54, 14, 9, 62, 6,
        39, 2, 58, 60, 46, 38, 36, 53, 34, 20, 47, 32, 10, 1, 45, 19, 15,
    ];
    let tr_k4 = trace_perm(&k4_witness);
    let (cv, minw2, b_ex) = check_core_and_laws(&tr_k4);
    let (sv, se, sw) = densest_bb_subgraph(&tr_k4);
    assert!(cv >= 4 && minw2 >= 2 && b_ex < 0);
    assert!(se + 1 <= sw);
    println!(
        "[PASS] 2. K4_K22_W64: 2-core |V|={}, min_w2={}, betti-excess={}; densest S*=(|V|={}, |E|={}, W2={})",
        cv, minw2, b_ex, sv, se, sw
    );

    // 3. Exact densest G_BB subgraphs on BitRev_256, B2B_Funnel_k64, B2B_DE_v8_k64, SameDir_m4_k64
    for (name, p) in [
        ("BitRev_256", bitrev(256)),
        ("B2B_Funnel_k64", build_b2b_funnel(64)),
        ("B2B_DE_v8_k64", build_b2b_de_v8(64)),
        ("SameDir_m4_k64", build_samedir(64, 4)),
    ] {
        let tr = trace_perm(&p);
        check_core_and_laws(&tr);
        let (v, e, w) = densest_bb_subgraph(&tr);
        assert!(e + 1 <= w, "{} violated |E|+1 <= W2: {} vs {}", name, e, w);
        assert_eq!(e + 1, v, "{} densest subgraph was expected tree", name);
        assert_eq!(w, v, "{} densest subgraph had W2 = |V|", name);
    }
    println!(
        "[PASS] 3. BitRev_256, B2B_Funnel_k64, B2B_DE_v8_k64, SameDir_m4_k64: every densest G_BB S* is a tree with |E|=|V|-1, W2=|V|"
    );

    // 4. Honest K_kr(k, r) 9LCA flip-collision scaling audit
    let mut colls = Vec::new();
    for &(k, r) in &[(8usize, 8usize), (16, 16), (32, 32), (64, 32)] {
        let p = build_k_kr_t2a(k, r);
        let tr = trace_perm(&p);
        check_core_and_laws(&tr);
        colls.push(greedy_9lca_coll(&tr));
    }
    assert_eq!(colls, vec![1, 2, 3, 5]);
    println!(
        "[PASS] 4. Honest K_kr(k,r) 9LCA flip-collision scaling confirmed: coll9 = {:?} for (8,8)..(64,32)",
        colls
    );

    // 5. 500 seeded random permutations (n = 32, 64, 128)
    let mut rng = Rng::new(0x2026_0024_DEAD_BEEF);
    let mut cores_seen = 0usize;
    let mut max_b_ex = i64::MIN;
    for &(n, trials) in &[(32usize, 200usize), (64, 200), (128, 100)] {
        let mut p: Vec<usize> = (0..n).collect();
        for _ in 0..trials {
            rng.shuffle(&mut p);
            let tr = trace_perm(&p);
            let (cv, _, b_ex) = check_core_and_laws(&tr);
            if cv > 0 {
                cores_seen += 1;
                max_b_ex = max_b_ex.max(b_ex);
            }
        }
    }
    println!(
        "[PASS] 5. 500 Random (n=32..128): 0 violations of w3>=3, t2B>=2=>w2>=2, w2=1=>deg<=2; 2-cores seen={}, max(betti-ex)={}",
        cores_seen,
        if cores_seen > 0 { max_b_ex } else { 0 }
    );
    println!("==========================================================================================");
    println!("  ALL MODULE 24 VERIFICATION CHECKS PASSED (ZERO VIOLATIONS).");
    println!("==========================================================================================");
}
