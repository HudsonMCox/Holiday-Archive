// Pure-Rust exact numerical oracle for Wave-17 Batch 2 (Suite 186):
// Birkhoff-von Neumann Doubly Stochastic Polytope Decomposition & Non-Bistochastic Wall
// Zero external crates; compiles with `rustc -O`.

// Find a perfect matching on the positive support of an n x n matrix via DFS augmenting paths
fn find_matching(m: &[Vec<f64>]) -> Option<Vec<usize>> {
    let n = m.len();
    let mut match_r = vec![None; n];
    fn dfs(u: usize, m: &[Vec<f64>], seen: &mut [bool], match_r: &mut [Option<usize>]) -> bool {
        let n = m.len();
        for v in 0..n {
            if m[u][v] > 1e-12 && !seen[v] {
                seen[v] = true;
                if match_r[v].is_none() || dfs(match_r[v].unwrap(), m, seen, match_r) {
                    match_r[v] = Some(u);
                    return true;
                }
            }
        }
        false
    }
    for u in 0..n {
        let mut seen = vec![false; n];
        if !dfs(u, m, &mut seen, &mut match_r) {
            return None;
        }
    }
    let mut perm = vec![0usize; n];
    for (col, r_opt) in match_r.iter().enumerate() {
        perm[r_opt.unwrap()] = col;
    }
    Some(perm)
}

fn birkhoff_decompose(mat: &[Vec<f64>]) -> Vec<(f64, Vec<usize>)> {
    let n = mat.len();
    let mut rem = mat.to_vec();
    let mut decomp = Vec::new();
    for _ in 0..64 {
        let max_val = rem.iter().flat_map(|r| r.iter()).cloned().fold(0.0_f64, f64::max);
        if max_val < 1e-12 {
            break;
        }
        let perm = find_matching(&rem).expect("Hall matching must exist for doubly stochastic matrix");
        let mut theta = f64::INFINITY;
        for i in 0..n {
            theta = theta.min(rem[i][perm[i]]);
        }
        for i in 0..n {
            rem[i][perm[i]] -= theta;
            if rem[i][perm[i]] < 1e-13 {
                rem[i][perm[i]] = 0.0;
            }
        }
        decomp.push((theta, perm));
    }
    decomp
}

fn main() {
    // 1. Construct a rich 4x4 doubly stochastic matrix (convex combination of 5 permutations + Sinkhorn check)
    let p = vec![
        vec![0.40, 0.25, 0.20, 0.15],
        vec![0.20, 0.35, 0.25, 0.20],
        vec![0.15, 0.25, 0.30, 0.30],
        vec![0.25, 0.15, 0.25, 0.35],
    ];
    // Verify row and column sums == 1.0
    for i in 0..4 {
        let rsum: f64 = p[i].iter().sum();
        let csum: f64 = (0..4).map(|r| p[r][i]).sum();
        assert!((rsum - 1.0).abs() < 1e-15 && (csum - 1.0).abs() < 1e-15);
    }

    // Constructive Birkhoff-von Neumann peeling decomposition P = sum theta_k Pi_k
    let decomp = birkhoff_decompose(&p);
    let n_terms = decomp.len();
    let weight_sum: f64 = decomp.iter().map(|(w, _)| *w).sum();
    let mut recon = vec![vec![0.0; 4]; 4];
    for (w, perm) in &decomp {
        for i in 0..4 {
            recon[i][perm[i]] += *w;
        }
    }
    let mut max_recon_err = 0.0_f64;
    for i in 0..4 {
        for j in 0..4 {
            max_recon_err = max_recon_err.max((p[i][j] - recon[i][j]).abs());
        }
    }
    // Caratheodory-Birkhoff dimension bound: (n - 1)^2 + 1 = 3^2 + 1 = 10 terms max!
    let caratheodory_bound = (4 - 1) * (4 - 1) + 1;

    // 2. Honest Failure Wall: Row-Stochastic but NOT Doubly-Stochastic Matrix (Column sums != 1!)
    // Q = [[0.8, 0.2, 0.0], [0.7, 0.3, 0.0], [0.5, 0.5, 0.0]]:
    // Every row sums to 1.0, YET column 2 sums to 0.0 (and column 0 sums to 2.0 != 1.0)!
    // Hall's marriage condition fails immediately: NO permutation matrix can ever support column 2 = 0,
    // and L1 column-sum defect = |2.0 - 1| + |1.0 - 1| + |0.0 - 1| = 2.0 > 0 (distance to Birkhoff polytope > 0)!
    let q_bad = vec![
        vec![0.8, 0.2, 0.0],
        vec![0.7, 0.3, 0.0],
        vec![0.5, 0.5, 0.0],
    ];
    let bad_has_matching = find_matching(&q_bad).is_some();
    let col_defect: f64 = (0..3)
        .map(|c| ((0..3).map(|r| q_bad[r][c]).sum::<f64>() - 1.0).abs())
        .sum();

    assert!(max_recon_err < 1e-14, "max_recon_err={}", max_recon_err);
    assert!((weight_sum - 1.0).abs() < 1e-14);
    assert!(n_terms <= caratheodory_bound);
    assert!(!bad_has_matching);
    assert!((col_defect - 2.0).abs() < 1e-15);

    println!(
        "BIRKHOFF_VON_NEUMANN_ORACLE PASS | n_terms={} caratheodory_bound={} weight_sum={:.12} max_recon_err={:.3e} | WALL_NON_BISTOCHASTIC bad_has_matching={} col_defect={:.4}",
        n_terms, caratheodory_bound, weight_sum, max_recon_err, bad_has_matching, col_defect
    );
}
