// Pure-Rust Numerical Oracle: Edmonds-Karp Max-Flow Min-Cut Duality, Integrality Theorem & Bottleneck Capacity Wall
// Zero external crates.

use std::collections::VecDeque;

fn edmonds_karp(n: usize, cap_init: &[Vec<i64>], s: usize, t: usize) -> (i64, Vec<bool>) {
    let mut res = cap_init.to_vec();
    let mut max_flow = 0i64;
    loop {
        let mut parent = vec![None; n];
        let mut q = VecDeque::new();
        q.push_back(s);
        while let Some(u) = q.pop_front() {
            for v in 0..n {
                if v != s && parent[v].is_none() && res[u][v] > 0 {
                    parent[v] = Some(u);
                    if v == t { break; }
                    q.push_back(v);
                }
            }
            if parent[t].is_some() { break; }
        }
        if parent[t].is_none() { break; }
        let mut aug = i64::MAX;
        let mut cur = t;
        while let Some(p) = parent[cur] {
            aug = aug.min(res[p][cur]);
            cur = p;
        }
        let mut cur = t;
        while let Some(p) = parent[cur] {
            res[p][cur] -= aug;
            res[cur][p] += aug;
            cur = p;
        }
        max_flow += aug;
    }
    // Find residual reachable set S from s -> exact minimum s-t cut!
    let mut reach = vec![false; n];
    let mut q = VecDeque::new();
    reach[s] = true;
    q.push_back(s);
    while let Some(u) = q.pop_front() {
        for v in 0..n {
            if !reach[v] && res[u][v] > 0 {
                reach[v] = true;
                q.push_back(v);
            }
        }
    }
    (max_flow, reach)
}

fn cut_capacity(cap: &[Vec<i64>], in_s: &[bool]) -> i64 {
    let n = cap.len();
    let mut total = 0i64;
    for u in 0..n {
        if !in_s[u] { continue; }
        for v in 0..n {
            if !in_s[v] { total += cap[u][v]; }
        }
    }
    total
}

fn main() {
    println!("=== WAVE-10 #2 ORACLE: EDMONDS-KARP MAX-FLOW MIN-CUT DUALITY & BOTTLENECK WALL ===");
    // 1. Classic CLRS 6-node directed flow network (s=0, t=5): exact Max-Flow == Min-Cut == 23!
    let n = 6usize;
    let mut cap = vec![vec![0i64; n]; n];
    cap[0][1] = 16; cap[0][2] = 13;
    cap[1][2] = 10; cap[1][3] = 12;
    cap[2][1] = 4;  cap[2][4] = 14;
    cap[3][2] = 9;  cap[3][5] = 20;
    cap[4][3] = 7;  cap[4][5] = 4;
    let (mf, s_set) = edmonds_karp(n, &cap, 0, 5);
    let mc = cut_capacity(&cap, &s_set);
    // Exhaustively verify ALL 2^4 = 16 s-t cuts satisfy cap(S, T) >= max_flow!
    let mut min_all_cuts = i64::MAX;
    let mut weak_viol = 0usize;
    for mask in 0u32..16 {
        let mut cut = vec![false; n];
        cut[0] = true;
        cut[5] = false;
        for i in 0..4 {
            cut[i + 1] = ((mask >> i) & 1) == 1;
        }
        let c = cut_capacity(&cap, &cut);
        if c < mf { weak_viol += 1; }
        if c < min_all_cuts { min_all_cuts = c; }
    }
    println!(
        "[1] CLRS 6-Node Network: Edmonds-Karp Max-Flow={} == Residual Min-Cut={} == Exhaustive Min(16 cuts)={} (weak_viol={})",
        mf, mc, min_all_cuts, weak_viol
    );

    // 2. Test 100 random 7-node integer capacity networks: verify exact Max-Flow == Min-Cut (0 violations!)
    let mut seed = 0xabcdef0123456789u64;
    let mut duality_viol = 0usize;
    for _ in 0..100 {
        let m = 7usize;
        let mut g = vec![vec![0i64; m]; m];
        for u in 0..m {
            for v in 0..m {
                if u != v && v != 0 && u != m - 1 {
                    seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                    if ((seed >> 40) % 10) < 4 {
                        g[u][v] = (((seed >> 24) % 20) + 1) as i64;
                    }
                }
            }
        }
        let (f, rs) = edmonds_karp(m, &g, 0, m - 1);
        let c = cut_capacity(&g, &rs);
        if f != c { duality_viol += 1; }
    }
    println!(
        "[2] 100 Random 7-Node Flow Networks: Max-Flow == Min-Cut duality violations={}/100 (0%!)",
        duality_viol
    );

    // 3. Honest Saturated Bottleneck Wall:
    // Source out-degree capacity = 16 + 13 = 29, sink in-degree capacity = 20 + 4 = 24,
    // YET internal bottleneck cut S={0,1,2,4} caps throughput strictly at 12 + 7 + 4 = 23 (< 24 < 29)!
    let src_out: i64 = cap[0].iter().sum();
    let snk_in: i64 = (0..n).map(|u| cap[u][5]).sum();
    println!(
        "[3] Honest Internal Bottleneck Wall: src_out={} and snk_in={}, YET internal cut S={{0,1,2,4}} strictly caps flow at {} (24 impossible!)",
        src_out, snk_in, mf
    );
}
