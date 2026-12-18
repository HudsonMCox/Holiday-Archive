// Independent Pure-Rust Verifier for Module 23:
// Weighted Peeling Orientations, Unconditional G_BB Graph Simplicity,
// and Constructive Obstructions (Span-Shorter, K_4 3-Core / K_{2,2}, Double-Hourglass).
// Zero external dependencies; compiles cleanly under `rustc -O`.

use std::collections::{BTreeMap, BTreeSet};

struct DyadicTracker {
    size: usize,
    shift: usize,
    last_side: Vec<u8>,
}

impl DyadicTracker {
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

    fn step(&mut self, x: usize) -> usize {
        let pos = x + self.shift;
        let mut node = 1usize;
        let mut lo = 0usize;
        let mut hi = self.size;
        let mut alts = 0usize;
        while hi - lo > 1 {
            let mid = (lo + hi) / 2;
            let side = if pos < mid { 1u8 } else { 2u8 };
            if self.last_side[node] != 0 && self.last_side[node] != side {
                alts += 1;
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
        alts
    }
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

fn to_perm(seq: &[i64]) -> Vec<usize> {
    let mut idx: Vec<(i64, usize)> = seq.iter().enumerate().map(|(i, &v)| (v, i)).collect();
    idx.sort();
    let mut p = vec![0usize; seq.len()];
    for (rank, &(_, orig)) in idx.iter().enumerate() {
        p[orig] = rank;
    }
    p
}

struct Analysis {
    n: usize,
    w2: Vec<usize>,
    w3: Vec<usize>,
    t2a_edges: Vec<(usize, usize, usize)>, // (x, y, t)
    b2b_l: Vec<(usize, usize, usize)>,
    b2b_all: Vec<(usize, usize, usize)>,
    order_violations: usize,
    max_bb_mult: usize,
    v_active_bb: usize,
    w2_total: usize,
    span_short_2a_max_num: usize,
    span_short_2a_max_den: usize,
    max_bb_out_deg: usize,
    max_bb_out_w2: usize,
    max_bb_in_deg: usize,
    max_bb_in_w2: usize,
}

fn analyze(perm: &[usize]) -> Analysis {
    let n = perm.len();
    let mut p2 = 1usize;
    while p2 < n {
        p2 <<= 1;
    }
    let mut d0 = DyadicTracker::new(n, 0);
    let mut d1 = DyadicTracker::new(n, p2 / 3);
    let mut d2 = DyadicTracker::new(n, (2 * p2) / 3);
    let mut ly = vec![-1i64; n];
    let mut top_type = vec![0u8; n];
    let mut w3 = vec![0usize; n];
    let mut w2 = vec![0usize; n];
    let mut t2a_edges = Vec::new();
    let mut b2b_l = Vec::new();
    let mut b2b_all = Vec::new();
    let mut order_violations = 0usize;

    for t in 0..n {
        let xt = perm[t];
        w3[t] = d0.step(xt) + d1.step(xt) + d2.step(xt);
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

        let mut touched: Vec<(usize, u8)> = vec![(xt, 0)];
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
                    if !(xt < px) {
                        order_violations += 1;
                    }
                    if top_type[x] == 3 {
                        b2b_l.push((x, yu, t));
                        b2b_all.push((x, yu, t));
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
                    if !(px < xt) {
                        order_violations += 1;
                    }
                    if top_type[x] == 3 {
                        b2b_all.push((x, yu, t));
                    }
                    3
                };
                touched.push((x, ntp));
            }
        }
        for &(x, ntp) in &touched {
            ly[x] = t as i64;
            top_type[x] = ntp;
        }
    }

    let mut mult_map: BTreeMap<(usize, usize), usize> = BTreeMap::new();
    let mut active = vec![false; n];
    let mut out_d = vec![0usize; n];
    let mut in_d = vec![0usize; n];
    for &(_, y, t) in &b2b_all {
        *mult_map.entry((y, t)).or_insert(0) += 1;
        active[y] = true;
        active[t] = true;
        out_d[y] += 1;
        in_d[t] += 1;
    }
    let max_bb_mult = mult_map.values().copied().max().unwrap_or(0);
    let v_active_bb = active.iter().filter(|&&b| b).count();
    let w2_total: usize = w2.iter().sum();

    // Span-Shorter orientation load on G_2A
    let mut load_2a = vec![0usize; n];
    for &(x, y, t) in &t2a_edges {
        let dy = (x as isize - perm[y] as isize).abs();
        let dt = (x as isize - perm[t] as isize).abs();
        if dy <= dt {
            load_2a[y] += 1;
        } else {
            load_2a[t] += 1;
        }
    }
    let mut ss_num = 0usize;
    let mut ss_den = 1usize;
    for v in 0..n {
        if load_2a[v] > 0 {
            let wv = w3[v];
            if wv == 0 {
                ss_num = usize::MAX;
                ss_den = 1;
            } else if load_2a[v] * ss_den > ss_num * wv {
                ss_num = load_2a[v];
                ss_den = wv;
            }
        }
    }

    let mut max_bb_out_deg = 0usize;
    let mut max_bb_out_w2 = 1usize;
    let mut max_bb_in_deg = 0usize;
    let mut max_bb_in_w2 = 1usize;
    for v in 0..n {
        if out_d[v] > max_bb_out_deg {
            max_bb_out_deg = out_d[v];
            max_bb_out_w2 = w2[v];
        }
        if in_d[v] > max_bb_in_deg {
            max_bb_in_deg = in_d[v];
            max_bb_in_w2 = w2[v];
        }
    }

    Analysis {
        n,
        w2,
        w3,
        t2a_edges,
        b2b_l,
        b2b_all,
        order_violations,
        max_bb_mult,
        v_active_bb,
        w2_total,
        span_short_2a_max_num: ss_num,
        span_short_2a_max_den: ss_den,
        max_bb_out_deg,
        max_bb_out_w2,
        max_bb_in_deg,
        max_bb_in_w2,
    }
}

fn weighted_peel_ratio(n: usize, edges: &[(usize, usize, usize)], w: &[usize], text_only: bool) -> (usize, usize) {
    if edges.is_empty() {
        return (0, 1);
    }
    let mut adj = vec![Vec::new(); n];
    for &(_, y, t) in edges {
        adj[y].push(t);
        adj[t].push(y);
    }
    let mut d: Vec<usize> = adj.iter().map(|v| v.len()).collect();
    let mut al = vec![false; n];
    let mut rem = 0usize;
    for v in 0..n {
        if d[v] > 0 {
            al[v] = true;
            rem += 1;
        }
    }
    let mut worst_num = 0usize;
    let mut worst_den = 1usize;
    while rem > 0 {
        let mut bv = 0usize;
        let mut bnum = usize::MAX;
        let mut bden = 1usize;
        if text_only {
            let mn = (0..n).find(|&v| al[v]).unwrap();
            let mx = (0..n).rfind(|&v| al[v]).unwrap();
            for &v in &[mn, mx] {
                let wv = w[v];
                assert!(wv > 0, "Zero weight on active vertex");
                if bnum == usize::MAX || d[v] * bden < bnum * wv {
                    bnum = d[v];
                    bden = wv;
                    bv = v;
                }
            }
        } else {
            for v in 0..n {
                if al[v] {
                    let wv = w[v];
                    assert!(wv > 0, "Zero weight on active vertex");
                    if bnum == usize::MAX || d[v] * bden < bnum * wv {
                        bnum = d[v];
                        bden = wv;
                        bv = v;
                    }
                }
            }
        }
        if bnum * worst_den > worst_num * bden {
            worst_num = bnum;
            worst_den = bden;
        }
        al[bv] = false;
        rem -= 1;
        for &u in &adj[bv] {
            if al[u] {
                d[u] -= 1;
            }
        }
    }
    (worst_num, worst_den)
}

fn simple_degen_and_k22(n: usize, edges: &[(usize, usize, usize)]) -> (usize, usize, Vec<usize>, usize) {
    let mut adj_s = vec![BTreeSet::new(); n];
    let mut out_sets = vec![BTreeSet::new(); n];
    for &(_, y, t) in edges {
        adj_s[y].insert(t);
        adj_s[t].insert(y);
        out_sets[y].insert(t);
    }
    let mut deg: Vec<usize> = adj_s.iter().map(|s| s.len()).collect();
    let mut al = vec![false; n];
    let mut rem = 0usize;
    for v in 0..n {
        if deg[v] > 0 {
            al[v] = true;
            rem += 1;
        }
    }
    let mut degen = 0usize;
    while rem > 0 {
        let mut bv = 0;
        let mut bd = usize::MAX;
        for v in 0..n {
            if al[v] && deg[v] < bd {
                bd = deg[v];
                bv = v;
            }
        }
        degen = degen.max(bd);
        al[bv] = false;
        rem -= 1;
        for &u in &adj_s[bv] {
            if al[u] {
                deg[u] -= 1;
            }
        }
    }

    // 3-core extraction
    let mut deg3: Vec<usize> = adj_s.iter().map(|s| s.len()).collect();
    let mut al3: Vec<bool> = deg3.iter().map(|&d| d > 0).collect();
    loop {
        let mut ch = false;
        for v in 0..n {
            if al3[v] && deg3[v] <= 2 {
                al3[v] = false;
                ch = true;
                for &u in &adj_s[v] {
                    if al3[u] {
                        deg3[u] -= 1;
                    }
                }
            }
        }
        if !ch {
            break;
        }
    }
    let core3: Vec<usize> = (0..n).filter(|&v| al3[v]).collect();
    let core3_edges = edges.iter().filter(|&&(_, y, t)| al3[y] && al3[t]).count();

    // Directed K_{2,2}
    let mut pair_cnt: BTreeMap<(usize, usize), usize> = BTreeMap::new();
    for u in 0..n {
        let vs: Vec<usize> = out_sets[u].iter().copied().collect();
        for i in 0..vs.len() {
            for j in (i + 1)..vs.len() {
                *pair_cnt.entry((vs[i], vs[j])).or_insert(0) += 1;
            }
        }
    }
    let mut k22 = 0usize;
    for &c in pair_cnt.values() {
        if c >= 2 {
            k22 += c * (c - 1) / 2;
        }
    }
    (degen, k22, core3, core3_edges)
}

fn bitrev(n: usize) -> Vec<usize> {
    let bits = n.trailing_zeros();
    (0..n)
        .map(|i| i.reverse_bits() >> (usize::BITS - bits))
        .collect()
}

fn build_t2a_v5_farleftp(k: usize, m: usize) -> Vec<usize> {
    let stride = 2 * m + 4;
    let left_total = (k + 2) * stride;
    let far_pad = 2 * left_total + 16;
    let xt = far_pad + left_total + 4;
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
        let base = far_pad + left_total - (j + 1) * stride;
        let rj = xt + 4 + 2 * (k - j) + 1;
        let rjp = xt + 4 + 2 * (k - j);
        for r in 0..m {
            pu(base + 3 + 2 * r);
        }
        pu(rj);
        pu(rjp);
        pu(k + 2 - j);
    }
    pu(xt + 2);
    pu(xt);
    for x in 0..n {
        pu(x);
    }
    out
}

fn build_b2b_de_v8_sub(
    k: usize,
    off: usize,
    used: &mut [bool],
    out: &mut Vec<usize>,
    emit_xt: bool,
) -> (usize, usize) {
    let stride = 10;
    let left_total = (k + 2) * stride;
    let xt = left_total + 4;
    let w = xt + 1;
    let wp = xt + 3 * k + 16;
    let mut pu = |x: usize| {
        let gx = off + x;
        if gx < used.len() && !used[gx] {
            used[gx] = true;
            out.push(gx);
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
    if emit_xt {
        pu(xt);
    }
    (off + left_total, off + xt)
}

fn build_b2b_de_v8_out(k: usize) -> Vec<usize> {
    let stride = 10;
    let left_total = (k + 2) * stride;
    let xt = left_total + 4;
    let wp = xt + 3 * k + 16;
    let n = wp + 5 * k + 32;
    let mut used = vec![false; n];
    let mut out = Vec::with_capacity(n);
    build_b2b_de_v8_sub(k, 0, &mut used, &mut out, true);
    for j in 0..k {
        let base = left_total - (j + 1) * stride;
        let c = base + 5;
        if c < n && !used[c] {
            used[c] = true;
            out.push(c);
        }
    }
    for x in 0..n {
        if !used[x] {
            used[x] = true;
            out.push(x);
        }
    }
    out
}

fn build_true_hourglass(k: usize) -> Vec<usize> {
    let blk = (k + 2) * 10 + 8 * k + 80;
    let n = 2 * blk + 20;
    let mut used = vec![false; n];
    let mut out = Vec::with_capacity(n);
    let (lt1, _xt1) = build_b2b_de_v8_sub(k, 0, &mut used, &mut out, true);
    for j in 0..k {
        let base = lt1 - (j + 1) * 10;
        let c = base + 5;
        if !used[c] {
            used[c] = true;
            out.push(c);
        }
    }
    let (_lt2, xt2) = build_b2b_de_v8_sub(k, blk, &mut used, &mut out, false);
    if !used[xt2] {
        used[xt2] = true;
        out.push(xt2);
    }
    let seq: Vec<i64> = out.iter().map(|&v| v as i64).collect();
    to_perm(&seq)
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
    println!("  MODULE 23 VERIFIER: WEIGHTED PEELING ORIENTATIONS, G_BB SIMPLICITY, & OBSTRUCTIONS");
    println!("==========================================================================================");

    // 1. Exhaustive 8! = 40,320 verification
    let mut p8: Vec<usize> = (0..8).collect();
    let mut cnt8 = 0usize;
    let mut max_bb_mult_8 = 0usize;
    let mut order_viol_8 = 0usize;
    let mut vact_viol_8 = 0usize;
    let mut max_bb_peel_8 = (0usize, 1usize);
    let mut max_2a_peel_8 = (0usize, 1usize);
    loop {
        let a = analyze(&p8);
        cnt8 += 1;
        max_bb_mult_8 = max_bb_mult_8.max(a.max_bb_mult);
        order_viol_8 += a.order_violations;
        if a.v_active_bb > a.w2_total {
            vact_viol_8 += 1;
        }
        let bbp = weighted_peel_ratio(a.n, &a.b2b_all, &a.w2, false);
        let p2a = weighted_peel_ratio(a.n, &a.t2a_edges, &a.w3, false);
        if bbp.0 * max_bb_peel_8.1 > max_bb_peel_8.0 * bbp.1 {
            max_bb_peel_8 = bbp;
        }
        if p2a.0 * max_2a_peel_8.1 > max_2a_peel_8.0 * p2a.1 {
            max_2a_peel_8 = p2a;
        }
        if !next_perm(&mut p8) {
            break;
        }
    }
    assert_eq!(cnt8, 40320);
    assert_eq!(order_viol_8, 0);
    assert!(max_bb_mult_8 <= 1);
    assert_eq!(vact_viol_8, 0);
    assert!(max_bb_peel_8.0 <= max_bb_peel_8.1);
    assert!(3 * max_2a_peel_8.0 <= 2 * max_2a_peel_8.1);
    println!(
        "[PASS] 1. Exhaustive 8! = 40,320: order_viol=0, max_mult={}, |V_act|<=W2 viol=0, BB_peel={}/{}, 2A_peel={}/{}",
        max_bb_mult_8, max_bb_peel_8.0, max_bb_peel_8.1, max_2a_peel_8.0, max_2a_peel_8.1
    );

    // 2. Constructive Linear Refutation of Span-Shorter on G_2A via T2A_V5_FarLeftP(k, m=4)
    for &k in &[8usize, 16, 32, 64] {
        let p = build_t2a_v5_farleftp(k, 4);
        let a = analyze(&p);
        let p2a = weighted_peel_ratio(a.n, &a.t2a_edges, &a.w3, false);
        let bbp = weighted_peel_ratio(a.n, &a.b2b_all, &a.w2, false);
        assert_eq!(a.order_violations, 0);
        assert!(a.max_bb_mult <= 1);
        assert_eq!(a.span_short_2a_max_num, k + 2);
        assert_eq!(a.span_short_2a_max_den, 5);
        assert!(2 * p2a.0 <= p2a.1);
        assert!(bbp.0 <= bbp.1);
    }
    println!(
        "[PASS] 2. T2A_V5_FarLeftP(k=8..64, m=4): Span-Shorter = (k+2)/5 (66/5 = 13.20 at k=64), while 2A_peel <= 1/2, BB_peel <= 1"
    );

    // 3. Explicit n=64 K_4 3-Core & Directed K_{2,2} Witness on G_BB_L
    let k4_witness: Vec<usize> = vec![
        0, 51, 42, 37, 35, 50, 27, 28, 29, 49, 21, 12, 11, 44, 7, 59, 43, 41, 31, 33, 5, 23, 48,
        30, 22, 63, 61, 57, 25, 24, 18, 17, 56, 16, 13, 55, 52, 4, 40, 8, 26, 3, 54, 14, 9, 62, 6,
        39, 2, 58, 60, 46, 38, 36, 53, 34, 20, 47, 32, 10, 1, 45, 19, 15,
    ];
    let ak4 = analyze(&k4_witness);
    let (deg_l, k22_l, core3, core3_e) = simple_degen_and_k22(ak4.n, &ak4.b2b_l);
    let core3_w2: usize = core3.iter().map(|&v| ak4.w2[v]).sum();
    let bbp_k4 = weighted_peel_ratio(ak4.n, &ak4.b2b_all, &ak4.w2, false);
    let p2a_k4 = weighted_peel_ratio(ak4.n, &ak4.t2a_edges, &ak4.w3, false);
    assert_eq!(ak4.order_violations, 0);
    assert_eq!(ak4.max_bb_mult, 1);
    assert_eq!(deg_l, 3);
    assert_eq!(k22_l, 2);
    assert_eq!(core3, vec![38, 47, 53, 56]);
    assert_eq!(core3_e, 6);
    assert_eq!(core3_w2, 18);
    assert!(bbp_k4.0 <= bbp_k4.1);
    assert!(3 * p2a_k4.0 <= 2 * p2a_k4.1);
    println!(
        "[PASS] 3. K4_K22_W64 (n=64): degen(G_BB_L)=3, K22_dir=2, 3-core |V|=4 |E|=6 sum_w2=18 (3*|E|), BB_peel={}/{}, 2A_peel={}/{}",
        bbp_k4.0, bbp_k4.1, p2a_k4.0, p2a_k4.1
    );

    // 4. Simultaneous High Out-Degree & In-Degree + Double-Hourglass Time-Extremal Refutation
    for &k in &[8usize, 16, 32, 64] {
        let p = build_b2b_de_v8_out(k);
        let a = analyze(&p);
        assert_eq!(a.max_bb_out_deg, k - 1);
        assert_eq!(a.max_bb_out_w2, 2);
        assert_eq!(a.max_bb_in_deg, k);
        assert_eq!(a.max_bb_in_w2, 2);
        let bbp = weighted_peel_ratio(a.n, &a.b2b_all, &a.w2, false);
        assert!(bbp.0 <= bbp.1);
    }
    for &k in &[8usize, 16, 32] {
        let p = build_true_hourglass(k);
        let a = analyze(&p);
        let bbp_any = weighted_peel_ratio(a.n, &a.b2b_all, &a.w2, false);
        let bbp_text = weighted_peel_ratio(a.n, &a.b2b_all, &a.w2, true);
        assert_eq!(a.order_violations, 0);
        assert!(a.max_bb_mult <= 1);
        assert!(bbp_any.0 <= bbp_any.1);
        assert_eq!(bbp_text.0, k - 1);
        assert_eq!(bbp_text.1, 2);
    }
    println!(
        "[PASS] 4. B2B_DE_v8_out (k=64: out=63, in=64, w2=2) & TrueHourglass (k=32: t_ext=31/2=15.50, BB_peel(any)=1/1)"
    );

    // 5. Structured & Random Suite (BitRev_256, BitRev_1024, SameDir_m4_k64, 500 seeded random perms)
    for (name, p) in [
        ("BitRev_256", bitrev(256)),
        ("BitRev_1024", bitrev(1024)),
        ("SameDir_m4_k64", build_samedir(64, 4)),
    ] {
        let a = analyze(&p);
        let bbp = weighted_peel_ratio(a.n, &a.b2b_all, &a.w2, false);
        let p2a = weighted_peel_ratio(a.n, &a.t2a_edges, &a.w3, false);
        assert_eq!(a.order_violations, 0, "{} order_viol", name);
        assert!(a.max_bb_mult <= 1, "{} max_mult", name);
        assert!(a.v_active_bb <= a.w2_total, "{} v_act", name);
        assert!(bbp.0 <= bbp.1, "{} bb_peel", name);
        assert!(3 * p2a.0 <= 2 * p2a.1, "{} 2a_peel", name);
    }

    let mut rng = Rng::new(0x2026_0023_CAFE_BEEF);
    let mut worst_bb = (0usize, 1usize);
    let mut worst_2a = (0usize, 1usize);
    for &(n, trials) in &[(32usize, 200usize), (64, 200), (128, 100)] {
        let mut p: Vec<usize> = (0..n).collect();
        for _ in 0..trials {
            rng.shuffle(&mut p);
            let a = analyze(&p);
            assert_eq!(a.order_violations, 0);
            assert!(a.max_bb_mult <= 1);
            assert!(a.v_active_bb <= a.w2_total);
            let bbp = weighted_peel_ratio(a.n, &a.b2b_all, &a.w2, false);
            let p2a = weighted_peel_ratio(a.n, &a.t2a_edges, &a.w3, false);
            assert!(bbp.0 <= bbp.1);
            assert!(3 * p2a.0 <= 2 * p2a.1);
            if bbp.0 * worst_bb.1 > worst_bb.0 * bbp.1 {
                worst_bb = bbp;
            }
            if p2a.0 * worst_2a.1 > worst_2a.0 * p2a.1 {
                worst_2a = p2a;
            }
        }
    }
    println!(
        "[PASS] 5. BitRev_256/1024 + SameDir_m4_k64 + 500 Random (n=32..128): 0 violations, max BB_peel={}/{}, max 2A_peel={}/{}",
        worst_bb.0, worst_bb.1, worst_2a.0, worst_2a.1
    );
    println!("==========================================================================================");
    println!("  ALL MODULE 23 VERIFICATION CHECKS PASSED (ZERO VIOLATIONS).");
    println!("==========================================================================================");
}
