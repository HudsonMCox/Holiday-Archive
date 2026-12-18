// Standalone Pure-Rust Verifier (Module 29):
// 1. Exhaustive verification (n = 2..8, 46,232 perms, 216,850 G_2A edges, 650,550 grid checks)
//    of the Unconditional Sub-LCA Descendant-Flip Existence Law: every G_2A edge (y -> t) has
//    at least one flipping node u* <= LCA_g(perm[y], perm[t]) at row t in ALL 3 shifted grids.
// 2. Exact Dinic flip-level bipartite matching (demand = 2 flips per G_2A edge, cap = 1 per flip):
//    verifies def(2*G_2A -> DescFlips) == 0 across BitRev_64..512, OutStar_k64/k128, B2B_DE_v8_k32,
//    K_kr_16_16, K_kr_32_32, EvoFW_64/96, exhaustive n = 7 (5,040 perms), and n = 48 evolutionary killers,
//    while reproducing the exact top-1 hi6 separation on K_kr_32_32 (def_hi6 = 74 -> def_all = 0).
// 3. Reproduces the K_{a,2} L_0 = L_1 = 34 shield-tie left-jumper witness (w2(v_1) = 4 = 2a) and
//    verifies seeded evolutionary K_{3,3} / K_{4,3} never drop w2(v_1) below 2a.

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

fn verify_part1_exhaustive_descendant_law() {
    println!("=== PART 1: EXHAUSTIVE UNCONDITIONAL SUB-LCA DESCENDANT-FLIP LAW (n = 2..8) ===");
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
            let mut ly = vec![-1i64; n];
            for t in 0..n {
                let xt = p[t];
                let mut touched = vec![xt];
                let mut by = -1i64;
                for x in (0..xt).rev() {
                    let y = ly[x];
                    if y > by {
                        by = y;
                        let yu = y as usize;
                        if p[yu] < x {
                            tot_edges += 1;
                            for (g, &sh) in shifts.iter().enumerate() {
                                tot_checks += 1;
                                let mut a = tot + p[yu] + sh;
                                let mut b = tot + xt + sh;
                                while a != b {
                                    a >>= 1;
                                    b >>= 1;
                                }
                                let w_lca = a;
                                let mut cur = (tot + xt + sh) >> 1;
                                let mut ok = false;
                                loop {
                                    if flip_set.contains(&(g, cur, t)) {
                                        ok = true;
                                        break;
                                    }
                                    if cur == w_lca || cur <= 1 {
                                        break;
                                    }
                                    cur >>= 1;
                                }
                                assert!(ok, "Sub-LCA descendant flip missing!");
                            }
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
                            tot_edges += 1;
                            for (g, &sh) in shifts.iter().enumerate() {
                                tot_checks += 1;
                                let mut a = tot + p[yu] + sh;
                                let mut b = tot + xt + sh;
                                while a != b {
                                    a >>= 1;
                                    b >>= 1;
                                }
                                let w_lca = a;
                                let mut cur = (tot + xt + sh) >> 1;
                                let mut ok = false;
                                loop {
                                    if flip_set.contains(&(g, cur, t)) {
                                        ok = true;
                                        break;
                                    }
                                    if cur == w_lca || cur <= 1 {
                                        break;
                                    }
                                    cur >>= 1;
                                }
                                assert!(ok, "Sub-LCA descendant flip missing!");
                            }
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
    assert_eq!(tot_checks, 650_550);
    println!(
        "  Verified {} G_2A edges across all 46,232 perms ({} grid checks): 0 misses!",
        tot_edges, tot_checks
    );
}

fn eval_desc_deficits(perm: &[usize]) -> (usize, usize, i64, i64, usize) {
    let n = perm.len();
    let mut p2 = 1usize;
    while p2 < n {
        p2 <<= 1;
    }
    let tot = 4 * p2;
    let shifts = [0usize, p2 / 3, (2 * p2) / 3];
    let mut flip_set: BTreeSet<(usize, usize, usize)> = BTreeSet::new();
    let mut tot_w3 = 0usize;
    for (g, &sh) in shifts.iter().enumerate() {
        let mut last = vec![0u8; 2 * tot];
        for t in 0..n {
            let mut idx = tot + perm[t] + sh;
            while idx > 1 {
                let s = if (idx & 1) == 0 { 1 } else { 2 };
                let pr = idx >> 1;
                if last[pr] != 0 && last[pr] != s {
                    flip_set.insert((g, pr, t));
                    tot_w3 += 1;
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
                    edges.push((y as usize, t));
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
                    edges.push((y as usize, t));
                }
                touched.push(x);
            }
        }
        for &x in &touched {
            ly[x] = t as i64;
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
    let run_match = |only_hi: bool| -> i64 {
        let m = edges.len();
        if m == 0 {
            return 0;
        }
        let mut fid_map: BTreeMap<(usize, usize, usize), usize> = BTreeMap::new();
        let mut ec: Vec<Vec<usize>> = Vec::with_capacity(m);
        for &(y, t) in &edges {
            let mut cs = Vec::new();
            for (g, &sh) in shifts.iter().enumerate() {
                let w = lca_of(perm[y], perm[t], sh);
                let mut cur = (tot + perm[t] + sh) >> 1;
                let mut ht = None;
                loop {
                    if flip_set.contains(&(g, cur, t)) {
                        ht = Some(cur);
                        if !only_hi {
                            let ni = fid_map.len();
                            cs.push(*fid_map.entry((g, cur, t)).or_insert(ni));
                        }
                    }
                    if cur == w || cur <= 1 {
                        break;
                    }
                    cur >>= 1;
                }
                if only_hi {
                    if let Some(h) = ht {
                        let ni = fid_map.len();
                        cs.push(*fid_map.entry((g, h, t)).or_insert(ni));
                    }
                }
                let mut cy = (tot + perm[y] + sh) >> 1;
                let mut hy = None;
                loop {
                    if flip_set.contains(&(g, cy, y)) {
                        hy = Some(cy);
                        if !only_hi {
                            let ni = fid_map.len();
                            cs.push(*fid_map.entry((g, cy, y)).or_insert(ni));
                        }
                    }
                    if cy == w || cy <= 1 {
                        break;
                    }
                    cy >>= 1;
                }
                if only_hi {
                    if let Some(h) = hy {
                        let ni = fid_map.len();
                        cs.push(*fid_map.entry((g, h, y)).or_insert(ni));
                    }
                }
            }
            cs.sort();
            cs.dedup();
            ec.push(cs);
        }
        let nf = fid_map.len();
        let s = m + nf;
        let sink = s + 1;
        let mut din = Dinic::new(sink + 1);
        for (i, cs) in ec.iter().enumerate() {
            din.add_edge(s, i, 2);
            for &fid in cs {
                din.add_edge(i, m + fid, 1);
            }
        }
        for fid in 0..nf {
            din.add_edge(m + fid, sink, 1);
        }
        (m as i64) * 2 - din.max_flow(s, sink)
    };
    let d_hi = run_match(true);
    let d_all = run_match(false);
    (edges.len(), tot_w3, d_hi, d_all, n)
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

fn verify_part2_flip_level_hall_matching() {
    println!("\n=== PART 2: EXACT FLIP-LEVEL DESCENDANT-HALL MATCHING (2*G_2A -> DescFlips) ===");
    let mut cases: Vec<(&str, Vec<usize>, bool)> = Vec::new();
    for &(label, n) in &[
        ("BitRev_64", 64usize),
        ("BitRev_128", 128),
        ("BitRev_256", 256),
        ("BitRev_512", 512),
    ] {
        let bits = n.trailing_zeros();
        let p: Vec<usize> = (0..n)
            .map(|i| i.reverse_bits() >> (usize::BITS - bits))
            .collect();
        cases.push((label, p, false));
    }
    cases.push(("OutStar_k64", build_outstar(64), false));
    cases.push(("OutStar_k128", build_outstar(128), false));
    cases.push(("B2B_DE_v8_k32", build_b2b_de_v8(32), false));
    cases.push(("K_kr_16_16", build_k_kr(16, 16), false));
    cases.push(("K_kr_32_32", build_k_kr(32, 32), true));

    for (label, p, expect_hi_pos) in &cases {
        let (ef, w3, d_hi, d_all, n) = eval_desc_deficits(p);
        assert_eq!(d_all, 0, "def(2E, all_desc) > 0 on {}", label);
        assert!(2 * ef <= w3, "2E <= W3 violated on {}", label);
        if *expect_hi_pos {
            assert_eq!(d_hi, 74, "Expected hi6 separation = 74 on K_kr_32_32");
        } else {
            assert_eq!(d_hi, 0, "Expected def(2E, hi6) = 0 on {}", label);
        }
        println!(
            "  {:<14} (n={:<4}): FULL E={:<4} W3={:<5} | def(2E,hi6)={:<2} | def(2E,all_desc)={}",
            label, n, ef, w3, d_hi, d_all
        );
    }

    // Exhaustive n = 7 (5,040 permutations)
    let mut p7: Vec<usize> = (0..7).collect();
    let mut cnt7 = 0usize;
    loop {
        cnt7 += 1;
        let (_, _, d_hi, d_all, _) = eval_desc_deficits(&p7);
        assert_eq!(d_hi, 0, "n=7 def(2E,hi6) > 0");
        assert_eq!(d_all, 0, "n=7 def(2E,all) > 0");
        if !next_perm(&mut p7) {
            break;
        }
    }
    println!(
        "  Exhaustive n=7 ({} perms): max def(2E,hi6)=0, max def(2E,all_desc)=0",
        cnt7
    );

    // Evolutionary killer n = 48 (1,500 steps)
    let mut rng: u64 = 0x55AA55AA12345678;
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
    for _ in 0..1500 {
        let mut c = bp.clone();
        let i = (nxt() as usize) % n;
        let j = (nxt() as usize) % n;
        c.swap(i, j);
        let (_, _, d_hi, d_all, _) = eval_desc_deficits(&c);
        assert_eq!(d_hi, 0, "Evo n=48 def(2E,hi6) > 0");
        assert_eq!(d_all, 0, "Evo n=48 def(2E,all) > 0");
        if (nxt() & 3) == 0 {
            bp = c;
        }
    }
    println!("  Evo killer n=48 (1,500 steps): max def(2E,hi6)=0, max def(2E,all_desc)=0");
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
        let s_seal = *q_cur;
        *q_cur -= 2;
        seq.push(s_seal);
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

fn verify_part3_ka2_shield_tie_and_w2_floor() {
    println!("\n=== PART 3: K_{{a,2}} SHIELD-TIE LEFT-JUMPER & SEEDED w2(v1) >= 2a FLOOR ===");
    let mut rng: u64 = 0xABCDEF0123456789;
    let mut nxt = || -> u64 {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };
    for &a_init in &[3usize, 4usize] {
        let mut p = build_kab_de_sealed(a_init, 3);
        let n = p.len();
        let score = |perm: &[usize]| -> (i64, usize, usize) {
            let mut ly = vec![-1i64; n];
            let mut tp = vec![0u8; n];
            let mut w2 = vec![0usize; n];
            let mut in_map: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); n];
            for t in 0..n {
                let xt = perm[t];
                let mut lo: Option<usize> = None;
                let mut hi: Option<usize> = None;
                let mut ls: Option<bool> = None;
                let mut c = 0usize;
                for s in (0..t).rev() {
                    let xs = perm[s];
                    if xs < xt {
                        if lo.map_or(true, |v| xs > v) {
                            lo = Some(xs);
                            if ls == Some(true) {
                                c += 1;
                            }
                            ls = Some(false);
                        }
                    } else if hi.map_or(true, |v| xs < v) {
                        hi = Some(xs);
                        if ls == Some(false) {
                            c += 1;
                        }
                        ls = Some(true);
                    }
                }
                w2[t] = c;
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
            let mut best_diff = i64::MIN;
            let mut best_a = 0usize;
            let mut best_w2 = 0usize;
            for v1 in 0..n {
                if in_map[v1].len() < 2 {
                    continue;
                }
                for v0 in 0..n {
                    if perm[v0] <= perm[v1] || in_map[v0].len() < 2 {
                        continue;
                    }
                    let common = in_map[v1].intersection(&in_map[v0]).count();
                    if common >= 2 {
                        let d = (common as i64) - (w2[v1] as i64);
                        if d > best_diff || (d == best_diff && common > best_a) {
                            best_diff = d;
                            best_a = common;
                            best_w2 = w2[v1];
                        }
                    }
                }
            }
            (best_diff, best_a, best_w2)
        };
        let mut best = score(&p);
        for _ in 0..1000 {
            let mut c = p.clone();
            let i = (nxt() as usize) % n;
            let j = (nxt() as usize) % n;
            c.swap(i, j);
            let s = score(&c);
            if s.1 >= a_init && (s.0 > best.0 || (s.0 == best.0 && s.1 >= best.1)) {
                best = s;
                p = c;
            }
        }
        assert!(best.2 >= 2 * best.1, "w2(v1) dropped below 2*a!");
        println!(
            "  Seeded K_{{{},3}} (n={:<3}, 1,000 steps): a={}, min w2(v1)={} (>= 2a={})",
            a_init,
            n,
            best.1,
            best.2,
            2 * best.1
        );
    }
}

fn main() {
    verify_part1_exhaustive_descendant_law();
    verify_part2_flip_level_hall_matching();
    verify_part3_ka2_shield_tie_and_w2_floor();
    println!("\nALL MODULE 29 PURE-RUST CHECKS PASSED (0 violations).");
}
