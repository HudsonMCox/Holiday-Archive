// Menger's Graph Connectivity Theorem (Vertex-Disjoint Paths = Min Vertex Cut):
// 1. Octahedron K_{2,2,2} (6 vertices, 12 edges): non-adjacent opposite vertices (0, 5) have
//    exact min vertex cut kappa(0, 5) = 4 and 4 internally vertex-disjoint paths.
// 2. Petersen graph (10 vertices, 15 edges): every non-adjacent pair has kappa(s, t) = 3 and
//    3 internally vertex-disjoint paths (verified via vertex-splitting Edmonds-Karp max-flow).
// 3. Edge-vs-vertex connectivity boundary: bowtie graph (two triangles sharing vertex 2) has
//    2 edge-disjoint paths between 0 and 3 (lambda = 2), yet only 1 vertex-disjoint path (kappa = 1).

use std::collections::VecDeque;

fn max_flow(n: usize, cap_init: &[Vec<i32>], s: usize, t: usize) -> i32 {
    let mut cap = cap_init.to_vec();
    let mut flow = 0;
    loop {
        let mut parent = vec![None; n];
        let mut q = VecDeque::new();
        q.push_back(s);
        parent[s] = Some(s);
        while let Some(u) = q.pop_front() {
            if u == t {
                break;
            }
            for v in 0..n {
                if parent[v].is_none() && cap[u][v] > 0 {
                    parent[v] = Some(u);
                    q.push_back(v);
                }
            }
        }
        if parent[t].is_none() {
            break;
        }
        let mut push = i32::MAX;
        let mut v = t;
        while v != s {
            let u = parent[v].unwrap();
            push = push.min(cap[u][v]);
            v = u;
        }
        let mut v = t;
        while v != s {
            let u = parent[v].unwrap();
            cap[u][v] -= push;
            cap[v][u] += push;
            v = u;
        }
        flow += push;
    }
    flow
}

fn vertex_connectivity(n: usize, edges: &[(usize, usize)], s: usize, t: usize) -> i32 {
    // Vertex splitting: v_in = 2v, v_out = 2v + 1; internal cap 1 for v != s, t
    let mut cap = vec![vec![0; 2 * n]; 2 * n];
    for v in 0..n {
        cap[2 * v][2 * v + 1] = if v == s || v == t { 100 } else { 1 };
    }
    for &(u, v) in edges {
        cap[2 * u + 1][2 * v] = 100;
        cap[2 * v + 1][2 * u] = 100;
    }
    max_flow(2 * n, &cap, 2 * s + 1, 2 * t)
}

fn edge_connectivity(n: usize, edges: &[(usize, usize)], s: usize, t: usize) -> i32 {
    let mut cap = vec![vec![0; n]; n];
    for &(u, v) in edges {
        cap[u][v] += 1;
        cap[v][u] += 1;
    }
    max_flow(n, &cap, s, t)
}

fn brute_min_vertex_cut(n: usize, edges: &[(usize, usize)], s: usize, t: usize) -> i32 {
    let mut adj = vec![vec![false; n]; n];
    for &(u, v) in edges {
        adj[u][v] = true;
        adj[v][u] = true;
    }
    let others: Vec<usize> = (0..n).filter(|&v| v != s && v != t).collect();
    let m = others.len();
    let mut best = m as i32;
    for mask in 0usize..(1usize << m) {
        let cut_sz = mask.count_ones() as i32;
        if cut_sz >= best {
            continue;
        }
        let mut blocked = vec![false; n];
        for (i, &v) in others.iter().enumerate() {
            if (mask >> i) & 1 == 1 {
                blocked[v] = true;
            }
        }
        let mut vis = vec![false; n];
        let mut q = VecDeque::new();
        vis[s] = true;
        q.push_back(s);
        while let Some(u) = q.pop_front() {
            for v in 0..n {
                if adj[u][v] && !blocked[v] && !vis[v] {
                    vis[v] = true;
                    q.push_back(v);
                }
            }
        }
        if !vis[t] {
            best = cut_sz;
        }
    }
    best
}

fn main() {
    // 1. Octahedron K_{2,2,2}: opposite pairs (0,5), (1,4), (2,3)
    let mut oct_edges = Vec::new();
    for u in 0..6 {
        for v in (u + 1)..6 {
            if u + v != 5 {
                oct_edges.push((u, v));
            }
        }
    }
    assert_eq!(oct_edges.len(), 12);
    let oct_paths = vertex_connectivity(6, &oct_edges, 0, 5);
    let oct_cut = brute_min_vertex_cut(6, &oct_edges, 0, 5);
    assert_eq!(oct_paths, 4);
    assert_eq!(oct_cut, 4);

    // 2. Petersen graph (outer 5-cycle 0..4, inner 5-star 5..9, spokes i-(i+5))
    let mut pet_edges = Vec::new();
    for i in 0..5 {
        pet_edges.push((i, (i + 1) % 5));
        pet_edges.push((5 + i, 5 + (i + 2) % 5));
        pet_edges.push((i, 5 + i));
    }
    assert_eq!(pet_edges.len(), 15);
    let mut pet_viols = 0usize;
    let mut pet_pairs = 0usize;
    let mut pet_adj = vec![vec![false; 10]; 10];
    for &(u, v) in &pet_edges {
        pet_adj[u][v] = true;
        pet_adj[v][u] = true;
    }
    for s in 0..10 {
        for t in (s + 1)..10 {
            if !pet_adj[s][t] {
                pet_pairs += 1;
                let kp = vertex_connectivity(10, &pet_edges, s, t);
                let kc = brute_min_vertex_cut(10, &pet_edges, s, t);
                if kp != 3 || kc != 3 {
                    pet_viols += 1;
                }
            }
        }
    }
    assert_eq!(pet_pairs, 30);
    assert_eq!(pet_viols, 0);

    // 3. Edge-vs-vertex boundary: bowtie graph (K_3 on {0,1,2} and K_3 on {2,3,4})
    // s=0, t=3: edge-connectivity lambda = 2, vertex-connectivity kappa = 1 (articulation vertex 2)
    let bowtie_edges = vec![(0, 1), (1, 2), (0, 2), (2, 3), (3, 4), (2, 4)];
    let bow_kappa = vertex_connectivity(5, &bowtie_edges, 0, 3);
    let bow_cut = brute_min_vertex_cut(5, &bowtie_edges, 0, 3);
    let bow_lambda = edge_connectivity(5, &bowtie_edges, 0, 3);
    assert_eq!(bow_kappa, 1);
    assert_eq!(bow_cut, 1);
    assert_eq!(bow_lambda, 2);

    println!(
        "MENGER_CONNECTIVITY_PASS oct_kappa={} oct_cut={} pet_pairs={} pet_viols={} bowtie_kappa={} bowtie_lambda={}",
        oct_paths, oct_cut, pet_pairs, pet_viols, bow_kappa, bow_lambda
    );
}
