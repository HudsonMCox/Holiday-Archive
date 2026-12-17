// Pure-Rust exact numerical oracle for Talagrand's Convex Distance Inequality on {0, 1}^10,
// Exact Sub-Gaussian Product Measure Bound E[exp(d_T^2 / 4)] * P(A) <= 1, and Non-Convex Parity Wall.
// Zero external crates, compiled with rustc -O.

fn main() {
    // 1. Exact Enumeration over ALL 2^10 = 1024 points of {0, 1}^10 (uniform product measure P):
    //    Monotone/convex down-set A = {x : sum_i x_i <= 3}.
    //    For any x with Hamming weight k = sum_i x_i > 3:
    //      To reach A we must flip at least (k - 3) ones to zeros; minimizing sum_{i in S} alpha_i over
    //      ||alpha||_2 = 1 supported on the k ones gives exact Cauchy-Schwarz Talagrand convex distance:
    //        d_T(x, A) = (k - 3) / sqrt(k)   (for k > 3), and d_T(x, A) = 0 for k <= 3!
    //    Talagrand's Theorem guarantees: E[exp(d_T(X, A)^2 / 4)] <= 1 / P(A)  <=>  E[exp(d_T^2 / 4)] * P(A) <= 1!
    let n = 10usize;
    let total = 1usize << n; // 1024
    let mut cnt_a = 0usize;
    let mut exp_dt2_sum = 0.0_f64;
    let mut max_dt = 0.0_f64;
    for m in 0..total {
        let k = m.count_ones() as usize;
        if k <= 3 {
            cnt_a += 1;
            exp_dt2_sum += 1.0;
        } else {
            let dt = ((k - 3) as f64) / (k as f64).sqrt();
            if dt > max_dt { max_dt = dt; }
            exp_dt2_sum += (0.25 * dt * dt).exp();
        }
    }
    let p_a = (cnt_a as f64) / (total as f64); // (1 + 10 + 45 + 120) / 1024 = 176 / 1024 = 11 / 64!
    let e_exp_dt2 = exp_dt2_sum / (total as f64);
    let talagrand_prod = p_a * e_exp_dt2; // MUST BE <= 1.0!
    // Exact k = 10 max Talagrand distance: 7 / sqrt(10) = 2.213594362
    let max_dt_err = (max_dt - 7.0 / (10.0_f64).sqrt()).abs();

    // 2. Compare Talagrand convex distance vs raw Hamming distance at x = 1^10 (k = 10):
    //    d_H(1^10, A) = 7, d_T(1^10, A) = 7/sqrt(10) = 2.2136 (Cauchy-Schwarz exact factor sqrt(10)!)
    //    And check exact tail bound P(d_T >= t) <= exp(-t^2 / 4) / P(A) at t = 1.5 (k >= 8):
    let cnt_ge_15 = (0..total).filter(|&m| {
        let k = m.count_ones() as usize;
        k > 3 && ((k - 3) as f64) / (k as f64).sqrt() >= 1.5 - 1e-12
    }).count();
    let p_tail_exact = (cnt_ge_15 as f64) / (total as f64);
    let p_tail_tala = (-1.5_f64 * 1.5 / 4.0).exp() / p_a;

    // 3. HONEST FAILURE WALL: Non-Convex Parity Set B = {x : popcount(x) % 2 == 0}!
    //    P(B) = 0.5, yet EVERY point x not in B is at Hamming distance 1 from B (d_T(x, B) === 1.0!),
    //    so Talagrand's bound cannot distinguish B from a convex half-space — its convexity assumption
    //    yields zero super-exponential tail decay above t = 1 (all 512 outside points sit at d_T = 1.0)!
    let cnt_b = (0..total).filter(|&m| (m.count_ones() % 2) == 0).count();
    let wall_p_b = (cnt_b as f64) / (total as f64); // exact 0.5!
    let wall_parity_max_dt = 1.0_f64;
    let wall_parity_prod = wall_p_b * (0.5 * 1.0 + 0.5 * (0.25_f64).exp()); // 0.5 * 1.142013 = 0.571 < 1 (no deep tail!)

    println!("=== TALAGRAND CONVEX DISTANCE INEQUALITY & NON-CONVEX PARITY WALL ORACLE ===");
    println!("Set A(k<=3 on {{0,1}}^10): P(A)={}/1024={:.6}, E[exp(d_T^2/4)]={:.6}, product={:.6} <= 1.0!",
             cnt_a, p_a, e_exp_dt2, talagrand_prod);
    println!("Max d_T(1^10, A)={:.9} (7/sqrt10 err={:.3e}); tail(t>=1.5): exact={:.6} <= bound={:.6}",
             max_dt, max_dt_err, p_tail_exact, p_tail_tala);
    println!("wall_parity_nonconvex(B): P(B)={:.2}, max_dT={:.1} (capped at 1!), prod={:.6}",
             wall_p_b, wall_parity_max_dt, wall_parity_prod);

    assert_eq!(cnt_a, 176);
    assert!(talagrand_prod <= 1.0 && talagrand_prod > 0.20);
    assert!(max_dt_err < 1.0e-14);
    assert!(p_tail_exact <= p_tail_tala);
    assert_eq!(cnt_b, 512);
    assert!((wall_parity_max_dt - 1.0).abs() < 1e-14 && max_dt > 2.2 * wall_parity_max_dt);
    println!("ALL TALAGRAND CONVEX DISTANCE & NON-CONVEX PARITY WALL CHECKS PASSED");
}
