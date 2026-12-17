// Pure-Rust Numerical Oracle: Perron-Frobenius Markov Chains, Dobrushin Ergodic Contraction, PageRank & Periodic Wall
// Zero external crates.

fn l1_dist(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b.iter()).map(|(x, y)| (x - y).abs()).sum()
}

fn mat_vec_t(p: &[Vec<f64>], v: &[f64]) -> Vec<f64> {
    let n = v.len();
    let mut out = vec![0.0f64; n];
    for i in 0..n {
        for j in 0..n {
            out[j] += v[i] * p[i][j];
        }
    }
    out
}

fn dobrushin_coeff(p: &[Vec<f64>]) -> f64 {
    let n = p.len();
    let mut max_tv = 0.0f64;
    for i in 0..n {
        for j in (i + 1)..n {
            let tv = 0.5 * l1_dist(&p[i], &p[j]);
            if tv > max_tv {
                max_tv = tv;
            }
        }
    }
    max_tv
}

fn main() {
    println!("=== WAVE-7 #7 ORACLE: PERRON-FROBENIUS MARKOV MIXING, DOBRUSHIN & PERIODIC WALL ===");
    // 1. Google PageRank damping matrix G = alpha * P + (1 - alpha) * (1/N) * 11^T on 6-node directed web graph
    // Exact Dobrushin contraction theorem: tau_1(G) <= alpha = 0.85, guaranteeing geometric convergence <= 0.85^k!
    let n = 6usize;
    let alpha = 0.85f64;
    let raw = [
        vec![0.0, 0.5, 0.5, 0.0, 0.0, 0.0],
        vec![0.0, 0.0, 1.0, 0.0, 0.0, 0.0],
        vec![0.5, 0.0, 0.0, 0.5, 0.0, 0.0],
        vec![0.0, 0.0, 0.0, 0.0, 1.0, 0.0],
        vec![0.0, 0.0, 0.0, 0.5, 0.0, 0.5],
        vec![1.0, 0.0, 0.0, 0.0, 0.0, 0.0],
    ];
    let mut g = vec![vec![0.0f64; n]; n];
    for i in 0..n {
        for j in 0..n {
            g[i][j] = alpha * raw[i][j] + (1.0 - alpha) / (n as f64);
        }
    }
    let tau_g = dobrushin_coeff(&g);
    let mut pi_a = vec![1.0, 0.0, 0.0, 0.0, 0.0, 0.0];
    let mut pi_b = vec![0.0, 0.0, 0.0, 0.0, 0.0, 1.0];
    let mut dob_viol = 0usize;
    for _ in 0..120 {
        let d_before = 0.5 * l1_dist(&pi_a, &pi_b);
        pi_a = mat_vec_t(&g, &pi_a);
        pi_b = mat_vec_t(&g, &pi_b);
        let d_after = 0.5 * l1_dist(&pi_a, &pi_b);
        if d_after > tau_g * d_before + 1e-15 {
            dob_viol += 1;
        }
    }
    let tv_final = 0.5 * l1_dist(&pi_a, &pi_b);
    let stat_res = l1_dist(&mat_vec_t(&g, &pi_a), &pi_a);
    let sum_err = (pi_a.iter().sum::<f64>() - 1.0).abs();
    println!(
        "[1] PageRank Damped Ergodic Chain (alpha=0.85, N=6): tau_1(G)={:.4} <= 0.85 | Dobrushin viol={}/120 | 120-step TV={:.2e} | stat_res={:.2e} | sum_err={:.2e}",
        tau_g, dob_viol, tv_final, stat_res, sum_err
    );

    // 2. Reversible Detailed Balance (Ehrenfest 5-state birth-death chain): pi_i P_{ij} = pi_j P_{ji}
    // Binomial stationary distribution pi_k = C(4, k) / 16 = [1, 4, 6, 4, 1]/16
    let pi_ehr = [1.0 / 16.0, 4.0 / 16.0, 6.0 / 16.0, 4.0 / 16.0, 1.0 / 16.0];
    let mut p_ehr = vec![vec![0.0f64; 5]; 5];
    for k in 0..5 {
        p_ehr[k][k] = 0.5; // lazy Ehrenfest (aperiodic!)
        if k > 0 {
            p_ehr[k][k - 1] = 0.5 * (k as f64) / 4.0;
        }
        if k < 4 {
            p_ehr[k][k + 1] = 0.5 * ((4 - k) as f64) / 4.0;
        }
    }
    let mut max_db_err = 0.0f64;
    for i in 0..5 {
        for j in 0..5 {
            let e = (pi_ehr[i] * p_ehr[i][j] - pi_ehr[j] * p_ehr[j][i]).abs();
            if e > max_db_err {
                max_db_err = e;
            }
        }
    }
    println!(
        "[2] Lazy Ehrenfest Reversible Chain (N=5, Binomial(4,1/2)): detailed balance max|pi_i P_ij - pi_j P_ji|={:.2e} (exact!)",
        max_db_err
    );

    // 3. Honest Periodic Bipartite & Reducible Non-Mixing Wall:
    // Undamped 2-cycle [[0, 1], [1, 0]] has eigenvalue -1 (|lam_2|=1, tau_1=1.0) -> TV stays stuck at 1.0000 forever!
    let p_cyc = vec![vec![0.0, 1.0], vec![1.0, 0.0]];
    let mut x0 = vec![1.0, 0.0];
    let mut y0 = vec![0.0, 1.0];
    for _ in 0..1000 {
        x0 = mat_vec_t(&p_cyc, &x0);
        y0 = mat_vec_t(&p_cyc, &y0);
    }
    let tv_cyc = 0.5 * l1_dist(&x0, &y0);
    println!(
        "[3] Honest Periodic 2-Cycle Wall (lambda_2 = -1, tau_1 = 1.0): after 1000 steps TV={:.6} (never mixes!)",
        tv_cyc
    );
}
