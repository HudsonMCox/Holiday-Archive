// Pure-Rust exact numerical oracle for Wave-16 Batch 2 (Suite 178):
// Bellman Optimal LQR Control, Golden-Ratio Algebraic Riccati Equation & Uncontrollable Mode Wall
// Zero external crates; compiles with `rustc -O`.

fn main() {
    // 1. Scalar discrete-time integrator x_{k+1} = x_k + u_k with Q = 1, R = 1 (A = 1, B = 1)
    // DARE: P = Q + A^2 P - (A B P)^2 / (R + B^2 P) => P = 1 + P - P^2 / (1 + P) => P^2 - P - 1 = 0!
    // Exact positive definite solution is the GOLDEN RATIO: P* = (1 + sqrt(5)) / 2 = 1.61803398875!
    // Optimal feedback gain K* = P* / (1 + P*) = (sqrt(5) - 1) / 2 = 0.61803398875!
    // Closed-loop pole: A_cl = 1 - K* = 1 / P*^2 = (3 - sqrt(5)) / 2 = 0.38196601125 (|A_cl| < 1!)
    let phi = 0.5 * (1.0 + 5.0_f64.sqrt());
    let mut p = 1.0_f64;
    for _ in 0..80 {
        p = 1.0 + p - (p * p) / (1.0 + p);
    }
    let dare_err = (p - phi).abs();
    let dare_res = (p - (1.0 + p - p * p / (1.0 + p))).abs();
    let k_star = p / (1.0 + p);
    let a_cl = 1.0 - k_star;

    // 2. Bellman Optimality Verification across 200 stabilizing linear feedback gains K in (0.05, 1.95):
    // Infinite-horizon LQR cost J(K) for x_0 = 1:
    // J(K) = sum_{t=0}^inf (1 + K^2) * (1 - K)^{2t} = (1 + K^2) / (1 - (1 - K)^2) = (1 + K^2) / (2K - K^2)
    // Exact identity: J(K) - P* == (1 + P*) * (K - K*)^2 / (2K - K^2) >= 0!
    let mut opt_viol = 0usize;
    let mut max_excess_err = 0.0_f64;
    for i in 1..=200 {
        let k = 0.05 + 1.90 * (i as f64) / 201.0;
        let denom = 2.0 * k - k * k;
        let j_k = (1.0 + k * k) / denom;
        let exact_excess = (1.0 + phi) * (k - k_star) * (k - k_star) / denom;
        max_excess_err = max_excess_err.max(((j_k - phi) - exact_excess).abs());
        if j_k + 1e-13 < phi {
            opt_viol += 1;
        }
    }

    // 3. Honest Failure Wall: Uncontrollable Unstable Mode A = diag(2.0, 0.5), B = [0.0, 1.0]^T
    // Controllability matrix C = [B, A B] = [[0, 0], [1, 0.5]] has det(C) == 0 (rank 1 < 2)!
    // Regardless of any control sequence u_t, first coordinate satisfies x1_t = 2^t * x1_0:
    // After T = 20 steps from x_0 = (1, 1), accumulated LQR state cost >= sum_{t=0}^{19} 4^t = (4^20 - 1)/3 > 3.66e11!
    let det_ctrb = 0.0_f64 * 0.5 - 0.0 * 1.0;
    let mut unctrb_cost_20 = 0.0_f64;
    let mut x1 = 1.0_f64;
    for _ in 0..20 {
        unctrb_cost_20 += x1 * x1;
        x1 *= 2.0;
    }
    let exact_geom_cost = (4.0_f64.powi(20) - 1.0) / 3.0;
    let geom_err = (unctrb_cost_20 - exact_geom_cost).abs();

    assert!(dare_err < 1e-15, "dare_err={}", dare_err);
    assert!(dare_res < 1e-15, "dare_res={}", dare_res);
    assert_eq!(opt_viol, 0);
    assert!(max_excess_err < 1e-13, "max_excess_err={}", max_excess_err);
    assert_eq!(det_ctrb, 0.0);
    assert!(geom_err < 1.0);
    assert!(unctrb_cost_20 > 3e11);

    println!(
        "BELLMAN_LQR_RICCATI_ORACLE PASS | P_star={:.10} dare_err={:.3e} K_star={:.8} a_cl={:.8} opt_viol={}/200 max_excess_err={:.3e} | WALL_UNCONTROLLABLE det_ctrb={:.3e} unctrb_cost_20={:.3e}",
        p, dare_err, k_star, a_cl, opt_viol, max_excess_err, det_ctrb, unctrb_cost_20
    );
}
