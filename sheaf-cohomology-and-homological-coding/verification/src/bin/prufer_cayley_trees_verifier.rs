fn prufer_to_edges(code: &[usize], n: usize) -> Vec<(usize, usize)> {
    let mut deg = vec![1usize; n];
    for &v in code { deg[v] += 1; }
    let mut edges = Vec::with_capacity(n - 1);
    for &v in code {
        let leaf = (0..n).find(|&u| deg[u] == 1).unwrap();
        edges.push((leaf.min(v), leaf.max(v)));
        deg[leaf] -= 1;
        deg[v] -= 1;
    }
    let rem: Vec<usize> = (0..n).filter(|&u| deg[u] == 1).collect();
    edges.push((rem[0].min(rem[1]), rem[0].max(rem[1])));
    edges
}

fn edges_to_prufer(edges: &[(usize, usize)], n: usize) -> Vec<usize> {
    let mut adj = vec![Vec::new(); n];
    let mut deg = vec![0usize; n];
    for &(u, v) in edges {
        adj[u].push(v);
        adj[v].push(u);
        deg[u] += 1;
        deg[v] += 1;
    }
    let mut removed = vec![false; n];
    let mut code = Vec::with_capacity(n - 2);
    for _ in 0..(n - 2) {
        let leaf = (0..n).find(|&u| !removed[u] && deg[u] == 1).unwrap();
        removed[leaf] = true;
        deg[leaf] = 0;
        let nb = *adj[leaf].iter().find(|&&w| !removed[w]).unwrap();
        code.push(nb);
        deg[nb] -= 1;
    }
    code
}

fn det_gauss(mut m: Vec<Vec<f64>>) -> f64 {
    let n = m.len();
    let mut det = 1.0_f64;
    for i in 0..n {
        let mut piv = i;
        for r in (i + 1)..n {
            if m[r][i].abs() > m[piv][i].abs() { piv = r; }
        }
        if m[piv][i].abs() < 1e-12 { return 0.0; }
        if piv != i { m.swap(i, piv); det = -det; }
        det *= m[i][i];
        let diag = m[i][i];
        for r in (i + 1)..n {
            let f = m[r][i] / diag;
            for c in i..n { m[r][c] -= f * m[i][c]; }
        }
    }
    det
}

fn main() {
    // 1. Exhaustive Prufer bijection audit over ALL 5^3 = 125 codes for n = 5
    let n = 5usize;
    let mut total = 0usize;
    let mut rt_viols = 0usize;
    let mut deg_viols = 0usize;
    for a in 0..n {
        for b in 0..n {
            for c in 0..n {
                total += 1;
                let code = [a, b, c];
                let edges = prufer_to_edges(&code, n);
                let back = edges_to_prufer(&edges, n);
                if back != code { rt_viols += 1; }
                // Check degree formula: deg(v) == 1 + count(v in code)
                let mut deg = [0usize; 5];
                for &(u, v) in &edges { deg[u] += 1; deg[v] += 1; }
                for v in 0..n {
                    let cnt = code.iter().filter(|&&x| x == v).count();
                    if deg[v] != 1 + cnt { deg_viols += 1; }
                }
            }
        }
    }

    // 2. Kirchhoff Matrix-Tree cofactor determinant on K_n for n = 3..=7 matches Cayley n^{n-2}
    let mut max_kirch_err = 0.0_f64;
    let mut k6_trees = 0.0_f64;
    for m in 3..=7usize {
        let mut cof = vec![vec![-1.0_f64; m - 1]; m - 1];
        for i in 0..(m - 1) { cof[i][i] = (m - 1) as f64; }
        let d = det_gauss(cof);
        let cayley = (m as f64).powi((m - 2) as i32);
        max_kirch_err = max_kirch_err.max((d - cayley).abs());
        if m == 6 { k6_trees = d; }
    }

    // 3. Honest Failure Wall: Disconnected K_3 + K_3 on n = 6 vertices
    // Laplacian cofactor det collapses from 1296 to EXACTLY 0 (zero spanning trees!)
    let mut lap_disc = vec![vec![0.0_f64; 5]; 5]; // drop vertex 5 (in second K_3 = {3,4,5})
    // First K_3 = {0, 1, 2}: deg 2, edges (0,1),(1,2),(0,2)
    for i in 0..3 {
        for j in 0..3 {
            lap_disc[i][j] = if i == j { 2.0 } else { -1.0 };
        }
    }
    // Second K_3 restricted to {3, 4}: deg 2, edge (3,4)
    lap_disc[3][3] = 2.0; lap_disc[4][4] = 2.0;
    lap_disc[3][4] = -1.0; lap_disc[4][3] = -1.0;
    let wall_disc_trees = det_gauss(lap_disc);

    println!(
        "PRUFER_CAYLEY_ORACLE: total={} rt_viols={} deg_viols={} kirch_err={:.3e} k6_trees={:.1} wall_disc_trees={:.3e}",
        total, rt_viols, deg_viols, max_kirch_err, k6_trees, wall_disc_trees
    );

    assert_eq!(total, 125);
    assert_eq!(rt_viols, 0);
    assert_eq!(deg_viols, 0);
    assert!(max_kirch_err < 1e-9);
    assert!((k6_trees - 1296.0).abs() < 1e-9);
    assert!(wall_disc_trees.abs() < 1e-12);
    println!("PRUFER_CAYLEY_TREES_ORACLE_PASS");
}
