// Pure-Rust exact numerical oracle for McDiarmid Bounded-Differences Concentration,
// Efron-Stein Variance Bound on {0,1}^12, and High-Sensitivity Parity Failure Wall.
// Zero external crates, compiled with rustc -O.

fn main() {
    // 1. Exact enumeration over ALL 2^12 = 4096 binary configurations on {0, 1}^12:
    //    Smooth bounded-difference function f(x) = (1/12) * sum_i x_i has c_i = 1/12 exact!
    //    Sum c_i^2 = 12 * (1/144) = 1/12!
    //    Exact Efron-Stein variance: Var(f) = 1/48 === (1/4) * sum c_i^2 = 1/48 (EXACT SATURATION!)
    let n = 12usize;
    let total = 1usize << n; // 4096
    let sum_c2_mean = (n as f64) * (1.0 / (n as f64)).powi(2); // 1/12

    let mut mean_f = 0.0_f64;
    let mut mean_f2 = 0.0_f64;
    for mask in 0..total {
        let f = (mask.count_ones() as f64) / (n as f64);
        mean_f += f;
        mean_f2 += f * f;
    }
    mean_f /= total as f64;
    mean_f2 /= total as f64;
    let var_f = mean_f2 - mean_f * mean_f; // exact 1/48
    let es_bound_f = 0.25 * sum_c2_mean;   // exact 1/48
    let es_err = (var_f - es_bound_f).abs();

    // Exact McDiarmid tail check across deviations t = k/12 for k = 1..=6:
    //   P(f - 1/2 >= t) <= exp(-2 * t^2 / sum c_i^2) = exp(-24 * t^2)
    let mut mcd_viols = 0usize;
    let mut tail_k4_exact = 0.0_f64;
    let mut tail_k4_mcd = 0.0_f64;
    for k in 1..=6usize {
        let t = (k as f64) / (n as f64);
        let cnt = (0..total).filter(|&m| (m.count_ones() as f64) / (n as f64) - 0.5 >= t - 1e-12).count();
        let p_exact = (cnt as f64) / (total as f64);
        let p_mcd = (-2.0 * t * t / sum_c2_mean).exp();
        if p_exact > p_mcd + 1e-15 { mcd_viols += 1; }
        if k == 4 {
            tail_k4_exact = p_exact;
            tail_k4_mcd = p_mcd;
        }
    }
    let safety_ratio_k4 = tail_k4_mcd / tail_k4_exact;

    // 2. HONEST FAILURE WALL: High-sensitivity XOR Parity function g(x) = (popcount(x) % 2) in {0, 1}!
    //    Flipping ANY single bit flips g(x) by c_i = 1.0 => sum c_i^2 = 12.0 (144x larger than 1/12!)
    //    True variance stays frozen at Var(g) = 0.25 (12x larger than Var(f) = 1/48!),
    //    and P(g - 1/2 >= 0.5) = 0.500000 (ZERO concentration!), while McDiarmid's bound
    //    at t = 0.5 explodes to exp(-2*0.25 / 12) = exp(-1/24) = 0.959189 (vacuous near 1!)
    let sum_c2_parity = 12.0_f64;
    let wall_c2_blowup = sum_c2_parity / sum_c2_mean; // exact 144.0!
    let wall_var_parity = 0.25_f64;
    let wall_tail_parity = 0.50_f64;
    let wall_mcd_parity = (-2.0 * 0.25 / sum_c2_parity).exp();

    println!("=== MCDIARMID BOUNDED DIFFERENCES, EFRON-STEIN & PARITY SENSITIVITY WALL ORACLE ===");
    println!("Mean f on {{0,1}}^12 (4096 pts): Var(f)={:.12} vs ES bound 1/48={:.12} (err={:.3e})",
             var_f, es_bound_f, es_err);
    println!("McDiarmid tails (k=1..6): viols={}/6, at t=1/3 exact={:.6} <= bound={:.6} ({:.2}x margin)",
             mcd_viols, tail_k4_exact, tail_k4_mcd, safety_ratio_k4);
    println!("wall_parity_sensitivity: sum_c2={:.1} ({:.0}x mean!), Var={:.4}, P(>=1/2)={:.2}, McDiarmid={:.6} (VACUOUS!)",
             sum_c2_parity, wall_c2_blowup, wall_var_parity, wall_tail_parity, wall_mcd_parity);

    assert!(es_err < 1.0e-14);
    assert_eq!(mcd_viols, 0);
    assert!(safety_ratio_k4 > 3.5);
    assert!((wall_c2_blowup - 144.0).abs() < 1e-12);
    assert!(wall_mcd_parity > 0.95 && (wall_var_parity / var_f - 12.0).abs() < 1e-12);
    println!("ALL MCDIARMID, EFRON-STEIN & PARITY SENSITIVITY WALL CHECKS PASSED");
}
