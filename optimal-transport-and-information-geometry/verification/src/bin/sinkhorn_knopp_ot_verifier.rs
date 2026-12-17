// Pure-Rust exact numerical oracle for Sinkhorn-Knopp Entropic Optimal Transport,
// Exact Marginal Scaling, and Entropic Blur / Un-Stabilized Underflow Failure Wall.
// Zero external crates, compiled with rustc -O.

fn sinkhorn(cost: &[[f64; 4]; 4], a: &[f64; 4], b: &[f64; 4], eps: f64, iters: usize) -> ([[f64; 4]; 4], f64, f64, bool) {
    let mut k = [[0.0_f64; 4]; 4];
    for i in 0..4 {
        for j in 0..4 {
            k[i][j] = (-cost[i][j] / eps).exp();
        }
    }
    let mut u = [1.0_f64; 4];
    let mut v = [1.0_f64; 4];
    for _ in 0..iters {
        for i in 0..4 {
            let s: f64 = (0..4).map(|j| k[i][j] * v[j]).sum();
            if s == 0.0 || !s.is_finite() { return ([[0.0; 4]; 4], f64::NAN, f64::NAN, true); }
            u[i] = a[i] / s;
        }
        for j in 0..4 {
            let s: f64 = (0..4).map(|i| k[i][j] * u[i]).sum();
            if s == 0.0 || !s.is_finite() { return ([[0.0; 4]; 4], f64::NAN, f64::NAN, true); }
            v[j] = b[j] / s;
        }
    }
    let mut p = [[0.0_f64; 4]; 4];
    let mut ot_cost = 0.0_f64;
    let mut marg_err: f64 = 0.0;
    for i in 0..4 {
        let mut rsum = 0.0;
        for j in 0..4 {
            p[i][j] = u[i] * k[i][j] * v[j];
            rsum += p[i][j];
            ot_cost += cost[i][j] * p[i][j];
        }
        marg_err = marg_err.max((rsum - a[i]).abs());
    }
    for j in 0..4 {
        let csum: f64 = (0..4).map(|i| p[i][j]).sum();
        marg_err = marg_err.max((csum - b[j]).abs());
    }
    (p, ot_cost, marg_err, !ot_cost.is_finite())
}

fn main() {
    // 1D metric cost C[i][j] = |i - j| on {0, 1, 2, 3}
    let mut cost = [[0.0_f64; 4]; 4];
    for i in 0..4 {
        for j in 0..4 { cost[i][j] = ((i as f64) - (j as f64)).abs(); }
    }
    // Marginals a = (0.4, 0.3, 0.2, 0.1), b = (0.1, 0.2, 0.3, 0.4)
    // CDFs: F_a = (0.4, 0.7, 0.9, 1.0), F_b = (0.1, 0.3, 0.6, 1.0)
    // Exact unregularized OT_0 = W_1(a, b) = 0.3 + 0.4 + 0.3 = 1.0 EXACT!
    let a = [0.4_f64, 0.3, 0.2, 0.1];
    let b = [0.1_f64, 0.2, 0.3, 0.4];
    let ot_exact = 1.0_f64;

    // Independent product coupling cost <C, a (x) b> = sum_{i,j} |i-j|*a_i*b_j = 1.42 exact!
    let mut indep_cost = 0.0_f64;
    for i in 0..4 {
        for j in 0..4 { indep_cost += cost[i][j] * a[i] * b[j]; }
    }

    // 1. Sharp low-entropy Sinkhorn: eps = 0.25 and eps = 0.05
    let (_, cost_025, err_025, nan_025) = sinkhorn(&cost, &a, &b, 0.25, 300);
    let (_, cost_005, err_005, nan_005) = sinkhorn(&cost, &a, &b, 0.05, 800);
    let gap_005 = (cost_005 - ot_exact).abs();

    // 2. HONEST FAILURE WALL A: Large-eps entropic blur (eps = 20.0) collapses P_eps -> a (x) b!
    //    Cost jumps from exact OT_0 = 1.000 to ~1.395 (> 39% entropic blur excess!)
    let (_, cost_blur, err_blur, _) = sinkhorn(&cost, &a, &b, 20.0, 200);
    let wall_blur_excess = cost_blur - ot_exact;

    // 3. HONEST FAILURE WALL B: Naive un-stabilized exp-domain Sinkhorn at tiny eps = 1e-4:
    //    (i) on C (with 0 diagonal), all off-diagonals underflow to 0.0 so K -> I_4 and marginal error freezes at 0.30!
    //    (ii) on shifted C + 1 (identical OT plan!), every entry underflows to exp(-10000) === 0.0 => instant NaN!
    let (_, _, wall_frozen_marg_err, _) = sinkhorn(&cost, &a, &b, 1.0e-4, 50);
    let mut cost_shifted = [[0.0_f64; 4]; 4];
    for i in 0..4 {
        for j in 0..4 { cost_shifted[i][j] = 1.0 + cost[i][j]; }
    }
    let (_, _, _, wall_underflow_nan) = sinkhorn(&cost_shifted, &a, &b, 1.0e-4, 50);

    println!("=== SINKHORN-KNOPP ENTROPIC OT & BLUR / UNDERFLOW WALL ORACLE ===");
    println!("exact_OT0 = {:.6}, indep_product_cost = {:.6}", ot_exact, indep_cost);
    println!("Sinkhorn(eps=0.25): cost={:.9}, marg_err={:.3e}, nan={}", cost_025, err_025, nan_025);
    println!("Sinkhorn(eps=0.05): cost={:.9}, gap_to_OT0={:.3e}, marg_err={:.3e}, nan={}", cost_005, gap_005, err_005, nan_005);
    println!("wall_entropic_blur(eps=20): cost={:.9} (excess={:.6} vs exact 1.0, marg_err={:.3e})",
             cost_blur, wall_blur_excess, err_blur);
    println!("wall_exp_underflow(eps=1e-4): frozen_marg_err={:.6}, shifted_underflow_NaN={}",
             wall_frozen_marg_err, wall_underflow_nan);

    assert!(!nan_025 && !nan_005);
    assert!(err_025 < 1.0e-14 && err_005 < 1.0e-13);
    assert!(cost_005 < cost_025 && cost_025 < cost_blur);
    assert!(gap_005 < 1.0e-6, "eps=0.05 Sinkhorn must converge within 1e-6 of exact OT_0=1.0");
    assert!((indep_cost - 1.42).abs() < 1.0e-14);
    assert!(wall_blur_excess > 0.39, "Large-eps entropic blur must inflate cost by >0.39");
    assert!((wall_frozen_marg_err - 0.30).abs() < 1.0e-12 && wall_underflow_nan,
            "Unstabilized exp-domain Sinkhorn at eps=1e-4 must suffer off-diag underflow / NaN");
    println!("ALL SINKHORN ENTROPIC OT & BLUR/UNDERFLOW WALL CHECKS PASSED");
}
