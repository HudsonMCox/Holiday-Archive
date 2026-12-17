fn augment(u: usize, adj: &[Vec<usize>], match_r: &mut [Option<usize>], vis: &mut [bool]) -> bool {
    for &v in &adj[u] {
        if vis[v] { continue; }
        vis[v] = true;
        if match_r[v].is_none() || augment(match_r[v].unwrap(), adj, match_r, vis) {
            match_r[v] = Some(u);
            return true;
        }
    }
    false
}

fn max_matching(n: usize, adj: &[Vec<usize>]) -> usize {
    let mut match_r = vec![None; n];
    let mut size = 0usize;
    for u in 0..n {
        let mut vis = vec![false; n];
        if augment(u, adj, &mut match_r, &mut vis) {
            size += 1;
        }
    }
    size
}

fn hall_max_deficiency(n: usize, adj: &[Vec<usize>]) -> (usize, usize) {
    let mut viols = 0usize;
    let mut max_def = 0usize;
    for mask in 1usize..(1usize << n) {
        let mut s_sz = 0usize;
        let mut nb_mask = 0usize;
        for u in 0..n {
            if (mask >> u) & 1 == 1 {
                s_sz += 1;
                for &v in &adj[u] {
                    nb_mask |= 1usize << v;
                }
            }
        }
        let nb_sz = nb_mask.count_ones() as usize;
        if nb_sz < s_sz {
            viols += 1;
            let def = s_sz - nb_sz;
            if def > max_def { max_def = def; }
        }
    }
    (viols, max_def)
}

fn main() {
    let n = 8usize;
    // 1. 3-regular bipartite graph on 8 + 8 vertices: u -> {u, (u+1)%8, (u+3)%8}
    let mut adj_reg = vec![Vec::new(); n];
    for u in 0..n {
        adj_reg[u] = vec![u, (u + 1) % n, (u + 3) % n];
    }
    let (reg_viols, reg_def) = hall_max_deficiency(n, &adj_reg);
    let reg_match = max_matching(n, &adj_reg);

    // Birkhoff-von Neumann exact decomposition of (1/3) A = (1/3) P_0 + (1/3) P_1 + (1/3) P_3
    let mut bvn_err = 0.0_f64;
    for u in 0..n {
        for v in 0..n {
            let a_uv: f64 = if adj_reg[u].contains(&v) { 1.0 / 3.0 } else { 0.0 };
            let p_sum: f64 = (if v == u { 1.0 } else { 0.0 }
                + if v == (u + 1) % n { 1.0 } else { 0.0 }
                + if v == (u + 3) % n { 1.0 } else { 0.0 }) / 3.0;
            bvn_err = bvn_err.max((a_uv - p_sum).abs());
        }
    }

    // 2. Honest Failure Wall: Hall-deficient bipartite graph where S = {0,1,2,3,4} (|S|=5)
    // maps ONLY into {0,1,2} (|N(S)|=3 => deficiency = 2 => max matching = 8 - 2 = 6 < 8!)
    let mut adj_wall = vec![Vec::new(); n];
    for u in 0..5 {
        adj_wall[u] = vec![0, 1, 2];
    }
    for u in 5..8 {
        adj_wall[u] = vec![3, 4, 5, 6, 7];
    }
    let (wall_viols, wall_def) = hall_max_deficiency(n, &adj_wall);
    let wall_match = max_matching(n, &adj_wall);
    let konig_ore_exact = (wall_match == n - wall_def) as usize;

    println!(
        "HALL_MARRIAGE_ORACLE: reg_viols={} reg_def={} reg_match={}/{} bvn_err={:.3e} wall_viols={} wall_def={} wall_match={}/{} konig_ore_exact={}",
        reg_viols, reg_def, reg_match, n, bvn_err, wall_viols, wall_def, wall_match, n, konig_ore_exact
    );

    assert_eq!(reg_viols, 0);
    assert_eq!(reg_def, 0);
    assert_eq!(reg_match, 8);
    assert!(bvn_err < 1e-15);
    assert!(wall_viols > 0);
    assert_eq!(wall_def, 2);
    assert_eq!(wall_match, 6);
    assert_eq!(konig_ore_exact, 1);
    println!("HALL_MARRIAGE_BIPARTITE_ORACLE_PASS");
}
