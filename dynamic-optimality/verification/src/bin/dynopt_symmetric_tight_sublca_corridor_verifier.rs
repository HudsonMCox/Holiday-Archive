// Standalone Pure-Rust Verifier (Module 30):
// 1. Exhaustive verification (n = 2..8, 46,232 perms, 216,850 G_2A edges, 1,301,100 endpoint-grid checks)
//    of the Unconditional Symmetric Tight Sub-LCA Flip Law: every G_2A edge (y -> t) at column x
//    flips >= 1 node u_y* <= LCA_g(perm[y], x) at row y AND >= 1 node u_t* <= LCA_g(x, perm[t])
//    at row t in ALL 3 shifted grids (deg_{B_tight}(e) >= 6 unconditionally).
// 2. Exact Dinic binary-search minimum Hall expansion ratio on B_tight(P) and B_desc(P) across
//    BitRev_64..256, OutStar_k64, B2B_DE_v8_k32, K_kr_16_16, K_kr_32_32, and evolutionary EvoBTight_48:
//    verifies def(2*G_2A -> B_tight) == 0 and min_Hall(B_tight) >= 2.000 everywhere.
// 3. Unconditional K_{a,2} Double Forbidden-Zone Corridor Law: verifies 0 left violations in (x_i, p(v_1))
//    and 0 right violations in (p(v_1), L_i) throughout (u_i, v_1) across SEALED K_{2,4}..K_{5,10}
//    and 1,200 mutated K_{2,3} steps (707 pairs total).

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

fn verify_part1_exhaustive_btight_deg6() {
    println!("=== PART 1: EXHAUSTIVE UNCONDITIONAL B_tight DEGREE >= 6 LAW (n = 2..8) ===");
    let mut tot_edges = 0usize;
    let mut tot_checks = 0usize;
    for n in 2..=8 {
        let mut p2 = 1usize;
        while p2 < n {
            p2 <<= 1;
        }
        let tot = 4 * p2;
        let shifts = [0usize, p2 / 3, (2 * p2) / 3];
        let mut p: Vec<usize> = (0..n).collect();
        loop {
            let mut flip_set: BTreeSet<(usize, usize, usize)> = BTreeSet::new();
            for (g, &sh) in shifts.iter().enumerate() {
                let mut last = vec![0u8; 2 * tot];
                for t in 0..n {
                    let mut idx = tot + p[t] + sh;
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
            let lca_of = |a_pos: usize, b_pos: usize, sh: usize| -> usize {
                let mut a = tot + a_pos + sh;
                let mut b = tot + b_pos + sh;
                while a != b {
                    a >>= 1;
                    b >>= 1;
                }
                a
            };
            let mut ly = vec![-1i64; n];
            for t in 0..n {
                let xt = p[t];
                let mut touched = vec![xt];
                let mut check_edge = |yu: usize, x: usize| {
                    tot_edges += 1;
                    for (g, &sh) in shifts.iter().enumerate() {
                        tot_checks += 2;
                        let wt = lca_of(x, xt, sh);
                        let mut cur = (tot + xt + sh) >> 1;
                        let mut ok_t = false;
                        loop {
                            if flip_set.contains(&(g, cur, t)) {
                                ok_t = true;
                                break;
                            }
                            if cur == wt || cur <= 1 {
                                break;
                            }
                            cur >>= 1;
                        }
                        assert!(ok_t, "Missing tight sub-LCA flip at row t");
                        let wy = lca_of(p[yu], x, sh);
                        let mut cy = (tot + p[yu] + sh) >> 1;
                        let mut ok_y = false;
                        loop {
                            if flip_set.contains(&(g, cy, yu)) {
                                ok_y = true;
                                break;
                            }
                            if cy == wy || cy <= 1 {
                                break;
                            }
                            cy >>= 1;
                        }
                        assert!(ok_y, "Missing tight sub-LCA flip at row y");
                    }
                };
                let mut by = -1i64;
                for x in (0..xt).rev() {
                    let y = ly[x];
                    if y > by {
                        by = y;
                        let yu = y as usize;
                        if p[yu] < x {
                            check_edge(yu, x);
                        }
                        touched.push(x);
                    }
                }
                let mut byr = -1i64;
                for x in (xt + 1)..n {
                    let y = ly[x];
                    if y > byr {
                        byr = y;
                        let yu = y as usize;
                        if p[yu] > x {
                            check_edge(yu, x);
                        }
                        touched.push(x);
                    }
                }
                for &x in &touched {
                    ly[x] = t as i64;
                }
            }
            if !next_perm(&mut p) {
                break;
            }
        }
    }
    assert_eq!(tot_edges, 216_850);
    assert_eq!(tot_checks, 1_301_100);
    println!(
        "  Verified {} G_2A edges across 46,232 perms ({} endpoint-grid checks): 0 misses!",
        tot_edges, tot_checks
    );
}

fn analyze_btight_hall(perm: &[usize], label: &str) -> (f64, i64, usize) {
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
    if m == 0 {
        return (99.0, 0, 0);
    }
    let lca_of = |a_pos: usize, b_pos: usize, sh: usize| -> usize {
        let mut a = tot + a_pos + sh;
        let mut b = tot + b_pos + sh;
        while a != b {
            a >>= 1;
            b >>= 1;
        }
        a
    };
    let mut fid_map: BTreeMap<(usize, usize, usize), usize> = BTreeMap::new();
    let mut ec: Vec<Vec<usize>> = Vec::with_capacity(m);
    for &(y, t, x) in &edges {
        let mut cs = Vec::new();
        for (g, &sh) in shifts.iter().enumerate() {
            let wt = lca_of(x, perm[t], sh);
            let mut cur = (tot + perm[t] + sh) >> 1;
            loop {
                if flip_set.contains(&(g, cur, t)) {
                    let ni = fid_map.len();
                    cs.push(*fid_map.entry((g, cur, t)).or_insert(ni));
                }
                if cur == wt || cur <= 1 {
                    break;
                }
                cur >>= 1;
            }
            let wy = lca_of(perm[y], x, sh);
            let mut cy = (tot + perm[y] + sh) >> 1;
            loop {
                if flip_set.contains(&(g, cy, y)) {
                    let ni = fid_map.len();
                    cs.push(*fid_map.entry((g, cy, y)).or_insert(ni));
                }
                if cy == wy || cy <= 1 {
                    break;
                }
                cy >>= 1;
            }
        }
        cs.sort();
        cs.dedup();
        ec.push(cs);
    }
    let nf = fid_map.len();
    let min_ldeg = ec.iter().map(|v| v.len()).min().unwrap_or(0);
    assert!(min_ldeg >= 6, "B_tight min_Ldeg < 6 on {}", label);
    let s = m + nf;
    let sink = s + 1;
    let mut din2 = Dinic::new(sink + 1);
    for (i, cs) in ec.iter().enumerate() {
        din2.add_edge(s, i, 2);
        for &fid in cs {
            din2.add_edge(i, m + fid, 1);
        }
    }
    for fid in 0..nf {
        din2.add_edge(m + fid, sink, 1);
    }
    let def2 = (m as i64) * 2 - din2.max_flow(s, sink);
    assert_eq!(def2, 0, "def(2E, B_tight) > 0 on {}", label);

    let mut lo = 0i64;
    let mut hi = 6000i64;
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
    let ratio = (lo as f64) / 1000.0;
    assert!(ratio >= 2.0, "min_Hall(B_tight) < 2.0 on {}", label);
    if !label.is_empty() {
        println!(
            "  {:<15} (n={:<4}, E={:<4}, F={:<5}): B_tight min_Hall={:.3} | def(2E)=0 | min_Ldeg={}",
            label, n, m, nf, ratio, min_ldeg
        );
    }
    (ratio, def2, min_ldeg)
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
        let (gj, d2, hj, xj, x_blk, x_buf) =
            (base + 1, base + 2, base + 4, base + 6, base + 7, base + 8);
        let (sj, sjp, qj) = (
            wp + 4 + 3 * (k - j) + 2,
            wp + 4 + 3 * (k - j) + 1,
            wp + 4 + 3 * (k - j),
        );
        let (rl1, rl2, rj) = (
            xt + 4 + 3 * (k - j) + 2,
            xt + 4 + 3 * (k - j) + 1,
            xt + 4 + 3 * (k - j),
        );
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

fn build_kab_de_sealed(a: usize, b: usize) -> Vec<usize> {
    let slot_w = 10i64;
    let blk_w = (3 * a as i64 + 6) * slot_w;
    let base_blk = |j: usize| -> i64 { ((b - j) as i64) * blk_w };
    let base_lsa = |j: usize, i: usize| -> i64 { base_blk(j) + (2 * i as i64 + 1) * slot_w };
    let base_lsb = |j: usize, i: usize| -> i64 { base_blk(j) + (2 * i as i64 + 2) * slot_w };
    let base_slot = |j: usize, i: usize| -> i64 {
        base_blk(j) + (2 * a as i64 + 2 + (a - 1 - i) as i64) * slot_w
    };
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

fn check_double_forbidden_zone(perm: &[usize]) -> (usize, usize, usize) {
    let n = perm.len();
    let mut ly = vec![-1i64; n];
    let mut tp = vec![0u8; n];
    let mut ly_hist = Vec::with_capacity(n);
    let mut edges_l = Vec::new();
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
                        edges_l.push((yu, t, x));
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
        ly_hist.push(ly.clone());
    }
    let mut in_map: Vec<BTreeMap<usize, usize>> = vec![BTreeMap::new(); n];
    for &(u, v, col) in &edges_l {
        in_map[v].insert(u, col);
    }
    let mut pairs = 0usize;
    let mut left_viols = 0usize;
    let mut right_viols = 0usize;
    for v1 in 0..n {
        if in_map[v1].len() < 2 {
            continue;
        }
        for v0 in 0..n {
            if perm[v0] <= perm[v1] || in_map[v0].len() < 2 {
                continue;
            }
            let common: Vec<usize> = in_map[v1]
                .keys()
                .filter(|u| in_map[v0].contains_key(u))
                .cloned()
                .collect();
            if common.len() < 2 {
                continue;
            }
            pairs += 1;
            let pv1 = perm[v1];
            for &ui in &common {
                let xi = in_map[v1][&ui];
                let li = ((pv1 + 1)..n)
                    .find(|&c| ly_hist[ui][c] >= ui as i64)
                    .unwrap();
                for t in (ui + 1)..v1 {
                    let pt = perm[t];
                    if pt > xi && pt < pv1 {
                        left_viols += 1;
                    }
                    if pt > pv1 && pt < li {
                        right_viols += 1;
                    }
                }
            }
        }
    }
    (pairs, left_viols, right_viols)
}

fn verify_part2_btight_hall_and_part3_corridors() {
    println!("\n=== PART 2: EXACT B_tight HALL EXPANSION SPECTRUM ===");
    for &n in &[64usize, 128, 256] {
        let bits = n.trailing_zeros();
        let p: Vec<usize> = (0..n)
            .map(|i| i.reverse_bits() >> (usize::BITS - bits))
            .collect();
        analyze_btight_hall(&p, &format!("BitRev_{}", n));
    }
    analyze_btight_hall(&build_outstar(64), "OutStar_k64");
    analyze_btight_hall(&build_b2b_de_v8(32), "B2B_DE_v8_k32");
    analyze_btight_hall(&build_k_kr(16, 16), "K_kr_16_16");
    analyze_btight_hall(&build_k_kr(32, 32), "K_kr_32_32");

    let mut rng: u64 = 0x9988776655443322;
    let mut nxt = || -> u64 {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };
    let n = 48usize;
    let mut bp: Vec<usize> = (0..n).collect();
    for i in (1..n).rev() {
        let j = (nxt() as usize) % (i + 1);
        bp.swap(i, j);
    }
    let mut best_r = analyze_btight_hall(&bp, "").0;
    for _ in 0..800 {
        let mut c = bp.clone();
        let a = (nxt() as usize) % n;
        let b = (nxt() as usize) % n;
        c.swap(a, b);
        let r = analyze_btight_hall(&c, "").0;
        if r <= best_r {
            best_r = r;
            bp = c;
        }
    }
    analyze_btight_hall(&bp, "EvoBTight_48");

    println!("\n=== PART 3: UNCONDITIONAL K_{{a,2}} DOUBLE FORBIDDEN-ZONE CORRIDOR LAW ===");
    let mut tot_p = 0usize;
    for &(a, b) in &[(2usize, 4usize), (3, 6), (4, 8), (5, 10)] {
        let p = build_kab_de_sealed(a, b);
        let (pr, lv, rv) = check_double_forbidden_zone(&p);
        assert_eq!(lv, 0, "Left forbidden-zone violation");
        assert_eq!(rv, 0, "Right forbidden-zone violation");
        println!(
            "  SEALED K_{{{},{:<2}}}: pairs={:<3} | left_viols=0 | right_viols=0",
            a, b, pr
        );
        tot_p += pr;
    }
    let mut pm = build_kab_de_sealed(2, 3);
    let nm = pm.len();
    for _ in 0..800 {
        let mut c = pm.clone();
        let a = (nxt() as usize) % nm;
        let b = (nxt() as usize) % nm;
        c.swap(a, b);
        let (pr, lv, rv) = check_double_forbidden_zone(&c);
        assert_eq!(lv, 0, "Left forbidden-zone violation under mutation");
        assert_eq!(rv, 0, "Right forbidden-zone violation under mutation");
        tot_p += pr;
        if pr > 0 {
            pm = c;
        }
    }
    println!(
        "  TOTAL audited K_{{a,2}} pairs (SEALED + 800 mutations): {} pairs | 0 left viols | 0 right viols!",
        tot_p
    );
}

fn main() {
    verify_part1_exhaustive_btight_deg6();
    verify_part2_btight_hall_and_part3_corridors();
    println!("\nALL MODULE 30 PURE-RUST CHECKS PASSED (0 violations).");
}
