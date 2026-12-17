// Verification Numerical Oracle: Perron-Frobenius Primitive Matrices, Collatz-Wielandt Min-Max & Imprimitive Cycle Wall
// Pure Rust (-O), zero external crates.
// Verifies:
// 1. Positive / primitive 4x4 matrix A (all entries > 0, e.g., Leslie / Leontief matrix):
//    Power iteration converges geometrically to unique simple Perron root rho(A) with strictly positive eigenvector v > 0 (||A v - rho v||_inf < 1e-14).
// 2. Collatz-Wielandt Min-Max Sandwich across 200 random strictly positive test vectors x > 0:
//    min_i ((A x)_i / x_i) <= rho(A) <= max_i ((A x)_i / x_i) with 0/200 violations, and equality attained at x = v (spread < 1e-13)!
// 3. Row-sum bounds: min_i sum_j A_ij <= rho(A) <= max_i sum_j A_ij verified across 50 random positive 4x4 matrices (0/50 violations!).
// 4. Honest Failure-Wall Control: Imprimitive (periodic period-3) cyclic permutation matrix P_3 has eigenvalues {1, e^{2pi i/3}, e^{4pi i/3}} ALL on the spectral circle |lambda| = 1:
//    power iteration from a non-uniform vector x0 = [1, 0, 0] NEVER converges (oscillates forever with ||P^{k+1} x0 - P^k x0||_2 = sqrt(2) = 1.414214 after 1,000 steps — primitivity is strictly required!).

fn mat_vec(a: &[Vec<f64>], x: &[f64]) -> Vec<f64> {
    let n = a.len();
    let mut y = vec![0.0; n];
    for i in 0..n {
        for j in 0..n {
            y[i] += a[i][j] * x[j];
        }
    }
    y
}

fn perron_power(a: &[Vec<f64>], iters: usize) -> (f64, Vec<f64>, f64) {
    let n = a.len();
    let mut v = vec![1.0 / (n as f64); n];
    let mut rho = 0.0;
    for _ in 0..iters {
        let w = mat_vec(a, &v);
        let s: f64 = w.iter().sum();
        rho = s;
        for i in 0..n {
            v[i] = w[i] / s;
        }
    }
    let av = mat_vec(a, &v);
    let mut res = 0.0f64;
    for i in 0..n {
        let d = (av[i] - rho * v[i]).abs();
        if d > res { res = d; }
    }
    (rho, v, res)
}

fn main() {
    println!("=== VERIFICATION: PERRON-FROBENIUS, COLLATZ-WIELANDT MIN-MAX & IMPRIMITIVE CYCLE WALL ===");

    // 1. Structured strictly positive 4x4 matrix
    let a = vec![
        vec![2.0, 1.0, 0.5, 0.5],
        vec![1.0, 3.0, 1.0, 0.5],
        vec![0.5, 1.0, 2.0, 1.5],
        vec![0.5, 0.5, 1.5, 3.0],
    ];
    let (rho, v, res) = perron_power(&a, 200);
    let min_v = v.iter().cloned().fold(f64::INFINITY, f64::min);

    // 2. Collatz-Wielandt sandwich across 200 random strictly positive vectors x > 0
    let mut seed: u64 = 0x8F1BBCDC6ED9EBA1;
    let mut next_f64 = || -> f64 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        0.1 + ((seed >> 11) as f64) / ((1u64 << 53) as f64) * 5.0
    };
    let mut cw_viol = 0usize;
    let mut tightest_gap = f64::INFINITY;
    for _ in 0..200 {
        let x: Vec<f64> = (0..4).map(|_| next_f64()).collect();
        let ax = mat_vec(&a, &x);
        let mut lo = f64::INFINITY;
        let mut hi = f64::NEG_INFINITY;
        for i in 0..4 {
            let r = ax[i] / x[i];
            if r < lo { lo = r; }
            if r > hi { hi = r; }
        }
        if lo > rho + 1e-12 || hi < rho - 1e-12 {
            cw_viol += 1;
        }
        let g = hi - lo;
        if g < tightest_gap { tightest_gap = g; }
    }
    // Check exact attainment at Perron eigenvector v
    let av = mat_vec(&a, &v);
    let cw_v_lo = (0..4).map(|i| av[i] / v[i]).fold(f64::INFINITY, f64::min);
    let cw_v_hi = (0..4).map(|i| av[i] / v[i]).fold(f64::NEG_INFINITY, f64::max);
    let cw_v_spread = cw_v_hi - cw_v_lo;

    println!(
        "[1] Perron-Frobenius & Collatz-Wielandt (4x4, 200 vectors): rho={:.12} | res={:.3e} | min(v)={:.4} > 0 | CW_viol={}/200 | eigen_spread={:.3e}",
        rho, res, min_v, cw_viol, cw_v_spread
    );
    assert!(res < 1e-14);
    assert!(min_v > 0.15);
    assert_eq!(cw_viol, 0);
    assert!(cw_v_spread < 1e-13);

    // 3. Row-sum Perron sandwich across 50 random positive 4x4 matrices
    let mut row_viol = 0usize;
    for _ in 0..50 {
        let mut m = vec![vec![0.0; 4]; 4];
        let mut rmin = f64::INFINITY;
        let mut rmax = f64::NEG_INFINITY;
        for i in 0..4 {
            let mut rs = 0.0;
            for j in 0..4 {
                m[i][j] = next_f64();
                rs += m[i][j];
            }
            if rs < rmin { rmin = rs; }
            if rs > rmax { rmax = rs; }
        }
        let (rm, _, _) = perron_power(&m, 150);
        if rm < rmin - 1e-10 || rm > rmax + 1e-10 {
            row_viol += 1;
        }
    }
    println!(
        "[2] Frobenius Row-Sum Sandwich (50 random positive 4x4 matrices): row_sum_viol={}/50",
        row_viol
    );
    assert_eq!(row_viol, 0);

    // 4. Honest Failure-Wall Control: Imprimitive 3-cycle permutation matrix P_3 (period 3, 3 eigenvalues on |lambda| = 1)
    let p3 = vec![
        vec![0.0, 1.0, 0.0],
        vec![0.0, 0.0, 1.0],
        vec![1.0, 0.0, 0.0],
    ];
    let mut x = vec![1.0, 0.0, 0.0];
    for _ in 0..1000 {
        x = mat_vec(&p3, &x);
    }
    let x_next = mat_vec(&p3, &x);
    let step_diff = ((x_next[0] - x[0]).powi(2) + (x_next[1] - x[1]).powi(2) + (x_next[2] - x[2]).powi(2)).sqrt();
    println!(
        "[3] Failure-Wall (Imprimitive 3-Cycle P_3 after 1000 steps): ||P_3^(k+1) x0 - P_3^k x0||_2 = {:.6} == sqrt(2) (never converges!)",
        step_diff
    );
    assert!((step_diff - 2.0f64.sqrt()).abs() < 1e-14);

    println!("STATUS: PASS (Perron-Frobenius, Collatz-Wielandt & Imprimitive Cycle Wall verified)");
}
