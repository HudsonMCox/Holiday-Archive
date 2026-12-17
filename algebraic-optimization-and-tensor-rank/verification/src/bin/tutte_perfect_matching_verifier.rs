// Tutte's 1-Factor (Perfect Matching) Theorem:
// G has a perfect matching iff o(G - S) <= |S| for every subset S subset V(G),
// where o(G - S) counts connected components of odd cardinality.
// 1. Triangular prism Y_3 (6 vertices, 3-regular bridgeless): exhaustive check across all
//    2^6 = 64 subsets confirms 0 Tutte violations, and explicit 3-edge perfect matching exists.
// 2. Petersen graph (10 vertices, 3-regular bridgeless): exhaustive check across all
//    2^10 = 1024 subsets confirms 0 Tutte violations, and 5-edge perfect matching exists.
// 3. Tutte barrier boundary: 10-vertex bridged claw-of-triangles (center vertex 0 attached to
//    three disjoint triangles via 3 bridges): S = {0} yields o(G - {0}) = 3 > 1 = |S|
//    (deficiency 2), proving NO perfect matching exists (max matching size = 4 < 5).

use std::collections::VecDeque;

fn odd_components_after_removal(n: usize, adj: &[Vec<bool>], mask: usize) -> usize {
    let mut vis = vec![false; n];
    let mut odd_cnt = 0usize;
    for start in 0..n {
        if ((mask >> start) & 1 == 1) || vis[start] {
            continue;
        }
        let mut sz = 0usize;
        let mut q = VecDeque::new();
        vis[start] = true;
        q.push_back(start);
        while let Some(u) = q.pop_front() {
            sz += 1;
            for v in 0..n {
                if adj[u][v] && ((mask >> v) & 1 == 0) && !vis[v] {
                    vis[v] = true;
                    q.push_back(v);
                }
            }
        }
        if sz % 2 == 1 {
            odd_cnt += 1;
        }
    }
    odd_cnt
}

fn check_tutte(n: usize, edges: &[(usize, usize)]) -> (usize, i32) {
    let mut adj = vec![vec![false; n]; n];
    for &(u, v) in edges {
        adj[u][v] = true;
        adj[v][u] = true;
    }
    let mut viols = 0usize;
    let mut max_def = 0_i32;
    for mask in 0usize..(1usize << n) {
        let s_sz = mask.count_ones() as i32;
        let odd_c = odd_components_after_removal(n, &adj, mask) as i32;
        let def = odd_c - s_sz;
        if def > 0 {
            viols += 1;
            if def > max_def {
                max_def = def;
            }
        }
    }
    (viols, max_def)
}

fn max_matching_exact(n: usize, edges: &[(usize, usize)]) -> usize {
    // Exact bitmask DP for maximum matching on n <= 16
    let mut dp = vec![0usize; 1usize << n];
    for mask in 1usize..(1usize << n) {
        let first = mask.trailing_zeros() as usize;
        let without = mask ^ (1usize << first);
        let mut best = dp[without];
        for &(u, v) in edges {
            let other = if u == first {
                v
            } else if v == first {
                u
            } else {
                continue;
            };
            if (without >> other) & 1 == 1 {
                best = best.max(1 + dp[without ^ (1usize << other)]);
            }
        }
        dp[mask] = best;
    }
    dp[(1usize << n) - 1]
}

fn main() {
    // 1. Triangular prism Y_3 (6 vertices, 9 edges)
    let prism_edges = vec![
        (0, 1), (1, 2), (2, 0),
        (3, 4), (4, 5), (5, 3),
        (0, 3), (1, 4), (2, 5),
    ];
    let (prism_viols, prism_def) = check_tutte(6, &prism_edges);
    let prism_mm = max_matching_exact(6, &prism_edges);
    assert_eq!(prism_viols, 0);
    assert_eq!(prism_def, 0);
    assert_eq!(prism_mm, 3);

    // 2. Petersen graph (10 vertices, 15 edges)
    let mut pet_edges = Vec::new();
    for i in 0..5 {
        pet_edges.push((i, (i + 1) % 5));
        pet_edges.push((5 + i, 5 + (i + 2) % 5));
        pet_edges.push((i, 5 + i));
    }
    let (pet_viols, pet_def) = check_tutte(10, &pet_edges);
    let pet_mm = max_matching_exact(10, &pet_edges);
    assert_eq!(pet_viols, 0);
    assert_eq!(pet_def, 0);
    assert_eq!(pet_mm, 5);

    // 3. Tutte obstruction boundary: vertex 0 connected by 3 bridges to three K_3 triangles
    // {1,2,3}, {4,5,6}, {7,8,9} (10 vertices total; removing S = {0} leaves 3 odd components!)
    let claw_tri_edges = vec![
        (0, 1), (0, 4), (0, 7),
        (1, 2), (2, 3), (3, 1),
        (4, 5), (5, 6), (6, 4),
        (7, 8), (8, 9), (9, 7),
    ];
    let (claw_viols, claw_def) = check_tutte(10, &claw_tri_edges);
    let claw_mm = max_matching_exact(10, &claw_tri_edges);
    // Berge-Tutte formula: 2 * nu(G) = n - max_S (o(G-S) - |S|) = 10 - 2 = 8 => nu(G) = 4 < 5!
    assert!(claw_viols >= 1);
    assert_eq!(claw_def, 2);
    assert_eq!(claw_mm, 4);
    assert_eq!(2 * claw_mm, 10 - (claw_def as usize));

    println!(
        "TUTTE_MATCHING_PASS prism_viols={} prism_mm={} pet_viols={} pet_mm={} claw_def={} claw_mm={}",
        prism_viols, prism_mm, pet_viols, pet_mm, claw_def, claw_mm
    );
}
