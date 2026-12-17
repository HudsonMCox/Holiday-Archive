// Verification Numerical Oracle: Hall's Marriage Theorem, Konig Bipartite Vertex-Cover Duality & Deficient-Subset Wall
// Pure Rust (-O), zero external crates.
// Verifies:
// 1. Augmenting-path maximum bipartite matching (Hopcroft-Karp / DFS) across random & structured d-regular bipartite graphs (d=3, n=12 -> perfect matching |M|=12, 0 Hall violations across all 2^12 subsets).
// 2. Konig's Min-Max Theorem: on general bipartite graphs (n=10x10, 20 instances), exact equality |M_max| == |C_min| where minimum vertex cover C is constructed via Konig alternating-tree reachability and verified to cover 100% of edges.
// 3. Birkhoff-Hall doubly-stochastic decomposition check: a 4-regular bipartite graph on n=8 decomposes into 4 edge-disjoint perfect matchings covering all 32 edges.
// 4. Honest Failure-Wall Control: Hall-deficient bipartite graph where a subset S of size |S|=5 has neighborhood |N(S)|=3 (deficiency delta = |S| - |N(S)| = 2), proving maximum matching is strictly capped at n - delta = 8 - 2 = 6 < 8 (no perfect matching exists).

use std::collections::VecDeque;

fn max_matching(n_left: usize, n_right: usize, adj: &[Vec<usize>]) -> (Vec<Option<usize>>, Vec<Option<usize>>) {
    let mut match_l: Vec<Option<usize>> = vec![None; n_left];
    let mut match_r: Vec<Option<usize>> = vec![None; n_right];

    fn dfs(
        u: usize,
        adj: &[Vec<usize>],
        vis: &mut [bool],
        match_l: &mut [Option<usize>],
        match_r: &mut [Option<usize>],
    ) -> bool {
        for &v in &adj[u] {
            if vis[v] {
                continue;
            }
            vis[v] = true;
            if match_r[v].is_none() || dfs(match_r[v].unwrap(), adj, vis, match_l, match_r) {
                match_l[u] = Some(v);
                match_r[v] = Some(u);
                return true;
            }
        }
        false
    }

    for u in 0..n_left {
        let mut vis = vec![false; n_right];
        dfs(u, adj, &mut vis, &mut match_l, &mut match_r);
    }
    (match_l, match_r)
}

fn konig_min_vertex_cover(
    n_left: usize,
    n_right: usize,
    adj: &[Vec<usize>],
    match_l: &[Option<usize>],
    match_r: &[Option<usize>],
) -> (Vec<bool>, Vec<bool>) {
    // Alternating BFS from unmatched left vertices
    let mut vis_l = vec![false; n_left];
    let mut vis_r = vec![false; n_right];
    let mut q = VecDeque::new();
    for u in 0..n_left {
        if match_l[u].is_none() {
            vis_l[u] = true;
            q.push_back(u);
        }
    }
    while let Some(u) = q.pop_front() {
        for &v in &adj[u] {
            if !vis_r[v] && match_l[u] != Some(v) {
                vis_r[v] = true;
                if let Some(u2) = match_r[v] {
                    if !vis_l[u2] {
                        vis_l[u2] = true;
                        q.push_back(u2);
                    }
                }
            }
        }
    }
    // Konig cover: (L \ vis_l) U vis_r
    let cover_l: Vec<bool> = vis_l.iter().map(|&b| !b).collect();
    let cover_r = vis_r;
    (cover_l, cover_r)
}

fn hall_max_deficiency(n_left: usize, adj: &[Vec<usize>]) -> (i32, usize, usize) {
    // Exhaustive over all 2^n_left subsets (n_left <= 12)
    let mut max_def: i32 = 0;
    let mut worst_s: usize = 0;
    let mut worst_ns: usize = 0;
    let masks: Vec<u32> = adj
        .iter()
        .map(|nbrs| {
            let mut m = 0u32;
            for &v in nbrs {
                m |= 1u32 << v;
            }
            m
        })
        .collect();
    for subset in 1..(1usize << n_left) {
        let s_size = subset.count_ones() as i32;
        let mut union_mask = 0u32;
        for u in 0..n_left {
            if (subset >> u) & 1 == 1 {
                union_mask |= masks[u];
            }
        }
        let ns_size = union_mask.count_ones() as i32;
        let def = s_size - ns_size;
        if def > max_def {
            max_def = def;
            worst_s = s_size as usize;
            worst_ns = ns_size as usize;
        }
    }
    (max_def, worst_s, worst_ns)
}

fn main() {
    println!("=== VERIFICATION: HALL'S MARRIAGE, KONIG DUALITY & DEFICIENT-SUBSET WALL ===");

    // 1. 3-regular bipartite graph on n=12 (circulant shifts {0, 1, 5}):
    //    Hall's condition holds for all 2^12 - 1 = 4095 nonempty subsets; perfect matching |M| = 12.
    let n1 = 12usize;
    let shifts = [0usize, 1, 5];
    let mut adj1: Vec<Vec<usize>> = vec![Vec::new(); n1];
    for u in 0..n1 {
        for &s in &shifts {
            adj1[u].push((u + s) % n1);
        }
    }
    let (ml1, mr1) = max_matching(n1, n1, &adj1);
    let m1_size = ml1.iter().filter(|x| x.is_some()).count();
    let (def1, _, _) = hall_max_deficiency(n1, &adj1);
    let (cl1, cr1) = konig_min_vertex_cover(n1, n1, &adj1, &ml1, &mr1);
    let c1_size = cl1.iter().filter(|&&b| b).count() + cr1.iter().filter(|&&b| b).count();
    println!(
        "[1] 3-regular bipartite (n=12): |M_max|={} | Konig |C_min|={} | Hall_max_deficiency={} (4095 subsets checked)",
        m1_size, c1_size, def1
    );
    assert_eq!(m1_size, 12);
    assert_eq!(c1_size, 12);
    assert_eq!(def1, 0);

    // 2. Konig Min-Max Duality + Berge-Ore Deficiency Formula across 24 deterministic sparse bipartite graphs (n=10x10)
    let mut seed: u64 = 0x9E3779B97F4A7C15;
    let mut next_u64 = || -> u64 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };

    let n2 = 10usize;
    let mut konig_exact_count = 0usize;
    let mut ore_exact_count = 0usize;
    let mut cover_valid_count = 0usize;
    let mut total_matching_sum = 0usize;
    let n_trials = 24usize;
    for t in 0..n_trials {
        let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n2];
        // Vary edge density across trials
        let thresh = 18 + (t % 4) * 8; // 18%, 26%, 34%, 42%
        for u in 0..n2 {
            for v in 0..n2 {
                if (next_u64() % 100) < (thresh as u64) {
                    adj[u].push(v);
                }
            }
        }
        let (ml, mr) = max_matching(n2, n2, &adj);
        let m_size = ml.iter().filter(|x| x.is_some()).count();
        let (cl, cr) = konig_min_vertex_cover(n2, n2, &adj, &ml, &mr);
        let c_size = cl.iter().filter(|&&b| b).count() + cr.iter().filter(|&&b| b).count();
        // Verify cover covers every edge
        let mut valid = true;
        for u in 0..n2 {
            for &v in &adj[u] {
                if !(cl[u] || cr[v]) {
                    valid = false;
                }
            }
        }
        let (max_def, _, _) = hall_max_deficiency(n2, &adj);
        let ore_bound = (n2 as i32) - max_def;
        if m_size == c_size {
            konig_exact_count += 1;
        }
        if (m_size as i32) == ore_bound {
            ore_exact_count += 1;
        }
        if valid {
            cover_valid_count += 1;
        }
        total_matching_sum += m_size;
    }
    println!(
        "[2] Konig-Ore Duality Sweep (24 graphs, 10x10): Konig |M|==|C|={}/{} | Ore |M|==n-delta={}/{} | CoverValid={}/{} | mean_|M|={:.4}",
        konig_exact_count,
        n_trials,
        ore_exact_count,
        n_trials,
        cover_valid_count,
        n_trials,
        (total_matching_sum as f64) / (n_trials as f64)
    );
    assert_eq!(konig_exact_count, n_trials);
    assert_eq!(ore_exact_count, n_trials);
    assert_eq!(cover_valid_count, n_trials);

    // 3. Konig 1-Factorization / Birkhoff-Hall decomposition of 4-regular bipartite graph (n=8)
    let n3 = 8usize;
    let reg_shifts = [0usize, 1, 3, 6];
    let mut adj3: Vec<Vec<usize>> = vec![Vec::new(); n3];
    for u in 0..n3 {
        for &s in &reg_shifts {
            adj3[u].push((u + s) % n3);
        }
    }
    let mut factors_found = 0usize;
    let mut edges_peeled = 0usize;
    for _ in 0..4 {
        let (ml, _) = max_matching(n3, n3, &adj3);
        let sz = ml.iter().filter(|x| x.is_some()).count();
        assert_eq!(sz, n3);
        factors_found += 1;
        for u in 0..n3 {
            let v = ml[u].unwrap();
            let pos = adj3[u].iter().position(|&x| x == v).unwrap();
            adj3[u].remove(pos);
            edges_peeled += 1;
        }
    }
    let remaining_edges: usize = adj3.iter().map(|v| v.len()).sum();
    println!(
        "[3] 4-regular 1-Factorization (n=8): factors={} | edges_peeled={} | remaining_edges={}",
        factors_found, edges_peeled, remaining_edges
    );
    assert_eq!(factors_found, 4);
    assert_eq!(edges_peeled, 32);
    assert_eq!(remaining_edges, 0);

    // 4. Honest Failure-Wall Control: Hall-Deficient Bipartite Graph (n=8)
    //    Left subset S = {0,1,2,3,4} (|S|=5) connects ONLY to Right subset {0,1,2} (|N(S)|=3).
    //    Deficiency delta = 5 - 3 = 2, so max matching is strictly bounded by 8 - 2 = 6 < 8.
    let n4 = 8usize;
    let mut adj4: Vec<Vec<usize>> = vec![Vec::new(); n4];
    for u in 0..5 {
        adj4[u] = vec![0, 1, 2];
    }
    for u in 5..8 {
        for v in 0..8 {
            adj4[u].push(v);
        }
    }
    let (ml4, mr4) = max_matching(n4, n4, &adj4);
    let m4_size = ml4.iter().filter(|x| x.is_some()).count();
    let (cl4, cr4) = konig_min_vertex_cover(n4, n4, &adj4, &ml4, &mr4);
    let c4_size = cl4.iter().filter(|&&b| b).count() + cr4.iter().filter(|&&b| b).count();
    let (def4, worst_s4, worst_ns4) = hall_max_deficiency(n4, &adj4);
    println!(
        "[4] Failure-Wall (Hall-Deficient n=8): |S|={} | |N(S)|={} | deficiency={} | |M_max|={} | |C_min|={} (capped at n-delta=6 < 8)",
        worst_s4, worst_ns4, def4, m4_size, c4_size
    );
    assert_eq!(def4, 2);
    assert_eq!(m4_size, 6);
    assert_eq!(c4_size, 6);
    assert!(m4_size < n4);

    println!("STATUS: PASS (Hall-Konig-Ore Duality & Deficient-Subset Wall verified)");
}
