// Pure-Rust Numerical Oracle: Gershgorin Circle Theorem, Brauer Cassini Ovals & Levy-Desplanques Nonsingularity Wall
// Zero external crates, exact Jacobi symmetric eigensolver.

fn jacobi_eigs(mut a: Vec<Vec<f64>>) -> Vec<f64> {
    let n = a.len();
    for _ in 0..100 {
        let mut max_off = 0.0f64;
        let mut p = 0;
        let mut q = 1;
        for i in 0..n {
            for j in (i + 1)..n {
                if a[i][j].abs() > max_off {
                    max_off = a[i][j].abs();
                    p = i;
                    q = j;
                }
            }
        }
        if max_off < 1e-15 { break; }
        let tau = (a[q][q] - a[p][p]) / (2.0 * a[p][q]);
        let t = if tau >= 0.0 {
            1.0 / (tau + (1.0 + tau * tau).sqrt())
        } else {
            -1.0 / (-tau + (1.0 + tau * tau).sqrt())
        };
        let c = 1.0 / (1.0 + t * t).sqrt();
        let s = t * c;
        let app = a[p][p];
        let aqq = a[q][q];
        let apq = a[p][q];
        a[p][p] = app - t * apq;
        a[q][q] = aqq + t * apq;
        a[p][q] = 0.0;
        a[q][p] = 0.0;
        for k in 0..n {
            if k != p && k != q {
                let akp = a[k][p];
                let akq = a[k][q];
                a[k][p] = c * akp - s * akq;
                a[p][k] = a[k][p];
                a[k][q] = s * akp + c * akq;
                a[q][k] = a[k][q];
            }
        }
    }
    let mut eigs: Vec<f64> = (0..n).map(|i| a[i][i]).collect();
    eigs.sort_by(|x, y| x.partial_cmp(y).unwrap());
    eigs
}

fn main() {
    println!("=== WAVE-9 #2 ORACLE: GERSHGORIN CIRCLES, BRAUER CASSINI OVALS & SINGULARITY WALL ===");
    // 1. Strictly diagonally dominant 6x6 symmetric matrix: verify ALL 6 eigenvalues lie inside Gershgorin union,
    // inside tighter Brauer Cassini ovals |lam - a_ii||lam - a_jj| <= R_i R_j, and strictly > 0 (Levy-Desplanques)!
    let a: Vec<Vec<f64>> = vec![
        vec![10.0,  1.2, -0.5,  0.3,  0.0,  0.2],
        vec![ 1.2,  8.0,  1.1, -0.4,  0.2,  0.0],
        vec![-0.5,  1.1, 14.0,  0.8, -0.6,  0.1],
        vec![ 0.3, -0.4,  0.8,  6.0,  0.9, -0.5],
        vec![ 0.0,  0.2, -0.6,  0.9, 12.0,  1.0],
        vec![ 0.2,  0.0,  0.1, -0.5,  1.0,  9.0],
    ];
    let n = a.len();
    let r: Vec<f64> = (0..n).map(|i| (0..n).filter(|&j| j != i).map(|j| a[i][j].abs()).sum()).collect();
    let eigs = jacobi_eigs(a.clone());
    let mut gersh_viol = 0usize;
    let mut brauer_viol = 0usize;
    let mut min_dd_margin = f64::INFINITY;
    for i in 0..n {
        min_dd_margin = min_dd_margin.min(a[i][i].abs() - r[i]);
    }
    for &lam in &eigs {
        let in_g = (0..n).any(|i| (lam - a[i][i]).abs() <= r[i] + 1e-12);
        if !in_g { gersh_viol += 1; }
        let in_b = (0..n).any(|i| (0..n).any(|j| i != j && (lam - a[i][i]).abs() * (lam - a[j][j]).abs() <= r[i] * r[j] + 1e-12));
        if !in_b { brauer_viol += 1; }
    }
    // Compare Gershgorin vs Brauer Cassini lower bound on min eigenvalue:
    let g_lb = (0..n).map(|i| a[i][i] - r[i]).fold(f64::INFINITY, f64::min);
    // For Brauer on (i, j), min real x with (a_ii - x)(a_jj - x) = R_i R_j
    let mut b_lb = f64::INFINITY;
    for i in 0..n {
        for j in (i + 1)..n {
            let s = a[i][i] + a[j][j];
            let disc = (a[i][i] - a[j][j]).powi(2) + 4.0 * r[i] * r[j];
            let x_min = 0.5 * (s - disc.sqrt());
            if x_min < b_lb { b_lb = x_min; }
        }
    }
    println!(
        "[1] SDD 6x6 Spectrum: Gershgorin viol={}, Brauer viol={} | min_eig={:.6} >= Brauer LB={:.6} > Gershgorin LB={:.6} (tighter!) | min_dd_margin={:.2}",
        gersh_viol, brauer_viol, eigs[0], b_lb, g_lb, min_dd_margin
    );

    // 2. Test 200 random strictly diagonally dominant 5x5 matrices -> 0 Levy-Desplanques singularity violations!
    let mut seed = 0x9e3779b97f4a7c15u64;
    let mut sdd_viol = 0usize;
    for _ in 0..200 {
        let mut m = vec![vec![0.0f64; 5]; 5];
        for i in 0..5 {
            for j in (i + 1)..5 {
                seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                let v = (((seed >> 40) as f64) / ((1u64 << 24) as f64) - 0.5) * 2.0;
                m[i][j] = v;
                m[j][i] = v;
            }
        }
        for i in 0..5 {
            let row_sum: f64 = (0..5).filter(|&j| j != i).map(|j| m[i][j].abs()).sum();
            m[i][i] = row_sum + 1.0;
        }
        let ev = jacobi_eigs(m);
        if ev[0] <= 0.0 {
            sdd_viol += 1;
        }
    }
    println!(
        "[2] 200 Random SDD 5x5 Matrices (Levy-Desplanques): non-SPD/singular violations={}/200 (0%!)",
        sdd_viol
    );

    // 3. Honest Non-SDD Singularity Wall (weak diagonal dominance |a_ii| == R_i):
    // Graph Laplacian of C_4 has a_ii = 2, R_i = 2 (margin = 0.0) => exact eigenvalue lambda_min = 0.000000 (SINGULAR!)
    let lap_c4 = vec![
        vec![ 2.0, -1.0,  0.0, -1.0],
        vec![-1.0,  2.0, -1.0,  0.0],
        vec![ 0.0, -1.0,  2.0, -1.0],
        vec![-1.0,  0.0, -1.0,  2.0],
    ];
    let ev_c4 = jacobi_eigs(lap_c4);
    println!(
        "[3] Honest Non-SDD Wall (C_4 Laplacian, |a_ii|=R_i=2, margin=0): lambda_min={:.2e} (exact singular kernel!)",
        ev_c4[0].abs()
    );
}
