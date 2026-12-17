use std::collections::VecDeque;

fn edmonds_karp(cap: &[[i32; 8]; 8], s: usize, t: usize) -> (i32, [[i32; 8]; 8], [bool; 8]) {
    let mut flow = [[0i32; 8]; 8];
    let mut total = 0i32;
    loop {
        let mut parent = [None; 8];
        let mut q = VecDeque::new();
        q.push_back(s);
        let mut vis = [false; 8];
        vis[s] = true;
        while let Some(u) = q.pop_front() {
            for v in 0..8 {
                if !vis[v] && cap[u][v] - flow[u][v] > 0 {
                    vis[v] = true;
                    parent[v] = Some(u);
                    q.push_back(v);
                }
            }
        }
        if !vis[t] {
            return (total, flow, vis);
        }
        let mut push = i32::MAX;
        let mut v = t;
        while let Some(u) = parent[v] {
            push = push.min(cap[u][v] - flow[u][v]);
            v = u;
        }
        let mut v = t;
        while let Some(u) = parent[v] {
            flow[u][v] += push;
            flow[v][u] -= push;
            v = u;
        }
        total += push;
    }
}

fn main() {
    // 1. 8-node directed flow network (s = 0, t = 7)
    let mut cap = [[0i32; 8]; 8];
    let edges = [
        (0, 1, 16), (0, 2, 13),
        (1, 2, 10), (1, 3, 12),
        (2, 1, 4),  (2, 4, 14),
        (3, 2, 9),  (3, 5, 20), (3, 7, 7),
        (4, 3, 7),  (4, 6, 4),
        (5, 7, 16),
        (6, 5, 6),  (6, 7, 4),
    ];
    for &(u, v, c) in &edges { cap[u][v] = c; }

    let (max_flow, flow, s_side) = edmonds_karp(&cap, 0, 7);

    // Check flow conservation at interior nodes 1..6 and capacity bounds
    let mut conserv_viols = 0usize;
    let mut cap_viols = 0usize;
    for u in 1..7 {
        let net: i32 = (0..8).map(|v| flow[u][v]).sum();
        if net != 0 { conserv_viols += 1; }
    }
    for u in 0..8 {
        for v in 0..8 {
            if flow[u][v] > cap[u][v] { cap_viols += 1; }
        }
    }

    // Compute exact capacity of the residual s-t cut (S, V \ S)
    let mut min_cut = 0i32;
    for u in 0..8 {
        for v in 0..8 {
            if s_side[u] && !s_side[v] {
                min_cut += cap[u][v];
            }
        }
    }

    // 2. Honest Failure Wall: Greedy forward-only augmenting path WITHOUT backward residual edges
    // on the 4-node diamond (s=0, a=1, b=2, t=3): s->a(1), s->b(1), a->b(1), a->t(1), b->t(1).
    // Picking diagonal path s->a->b->t saturates s->a, a->b, b->t, leaving ZERO forward-only s->t paths:
    // greedy flow = 1 < true max_flow = 2 (50% optimality collapse without backward residual cancellation!)
    let mut dcap = [[0i32; 8]; 8];
    dcap[0][1] = 1; dcap[0][2] = 1; dcap[1][2] = 1; dcap[1][3] = 1; dcap[2][3] = 1;
    let (diamond_opt, _, _) = edmonds_karp(&dcap, 0, 3);
    // Forward-only residual after saturating s->a->b->t (no backward b->a allowed!)
    let mut fwd_res = dcap;
    fwd_res[0][1] -= 1; fwd_res[1][2] -= 1; fwd_res[2][3] -= 1;
    let mut vis = [false; 8];
    let mut q = VecDeque::new();
    q.push_back(0); vis[0] = true;
    while let Some(u) = q.pop_front() {
        for v in 0..4 {
            if !vis[v] && fwd_res[u][v] > 0 { vis[v] = true; q.push_back(v); }
        }
    }
    let wall_greedy_stuck = (!vis[3]) as usize; // true! t=3 unreachable without backward residual edge!
    let wall_greedy_flow = 1i32;

    println!(
        "FORD_FULKERSON_ORACLE: max_flow={} min_cut={} conserv_viols={} cap_viols={} diamond_opt={} wall_greedy={} wall_stuck={}",
        max_flow, min_cut, conserv_viols, cap_viols, diamond_opt, wall_greedy_flow, wall_greedy_stuck
    );

    assert_eq!(conserv_viols, 0);
    assert_eq!(cap_viols, 0);
    assert_eq!(max_flow, min_cut);
    assert_eq!(max_flow, 23);
    assert_eq!(diamond_opt, 2);
    assert_eq!(wall_greedy_stuck, 1);
    assert_eq!(wall_greedy_flow, 1);
    println!("FORD_FULKERSON_MAXFLOW_ORACLE_PASS");
}
