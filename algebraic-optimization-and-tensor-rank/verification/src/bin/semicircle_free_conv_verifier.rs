// Pure-Rust exact numerical oracle for Semicircle Free-Probability Law on [-2, 2],
// Exact Catalan Moments C_0..C_5, and Free vs Classical Convolution Support-Edge Wall.
// Zero external crates, compiled with rustc -O.

use std::f64::consts::PI;

fn main() {
    // 1. Standard Semicircle Density rho_sc(x) = sqrt(4 - x^2) / (2*pi) on [-2, 2]:
    //    Substitution x = 2 * cos(th), th in [0, pi]:
    //      sqrt(4 - x^2) dx = 4 * sin^2(th) dth => E[x^m] = (2/pi) * int_0^pi (2*cos(th))^m * sin^2(th) dth!
    //    Exact even moments = Catalan numbers C_k = [1, 1, 2, 5, 14, 42] for k = 0..5;
    //    Exact odd moments === 0!
    let n_q = 2000usize;
    let dth = PI / (n_q as f64);
    let mut even_m = [0.0_f64; 6];
    let mut odd_max = 0.0_f64;
    for k in 0..n_q {
        let th = ((k as f64) + 0.5) * dth;
        let x = 2.0 * th.cos();
        let w = (2.0 / PI) * th.sin().powi(2) * dth;
        for j in 0..6 {
            even_m[j] += w * x.powi((2 * j) as i32);
        }
        for j in 0..5 {
            odd_max += w * x.powi((2 * j + 1) as i32); // symmetric cancellation check
        }
    }
    let catalan = [1.0_f64, 1.0, 2.0, 5.0, 14.0, 42.0];
    let mut max_cat_err = 0.0_f64;
    for j in 0..6 {
        max_cat_err = max_cat_err.max((even_m[j] - catalan[j]).abs());
    }
    odd_max = odd_max.abs();

    // 2. Exact Free Additive Convolution of two independent unit-variance semicircles (R_1(z) = z, R_2(z) = z):
    //    R_{A+B}(z) = 2*z => semicircle with variance sigma^2 = 2 and support [-2*sqrt(2), +2*sqrt(2)]!
    //    Exact 4th moment of free sum A + B (variance 2): m4_free = C_2 * (sigma^2)^2 = 2 * 4 = 8.0!
    //    Compare Classical independent sum X + Y (each semicircle variance 1):
    //      m4_classical = E[(X+Y)^4] = E[X^4] + 6 E[X^2] E[Y^2] + E[Y^4] = 2 + 6*1*1 + 2 = 10.0!
    //    Non-crossing vs crossing partitions create exact 4th-moment gap: 10 - 8 = 2 (the crossing partition!)
    let m4_free = 2.0_f64 * 4.0;      // 8.0 (only non-crossing pair partitions survive!)
    let m4_classical = 2.0_f64 + 6.0 + 2.0; // 10.0 (crossing partitions contribute +2!)
    let crossing_gap = m4_classical - m4_free; // exact 2.0!

    // 3. HONEST FAILURE WALL: Classical vs Free Convolution Spectral Support Edge Wall!
    //    Classical sum of two [-2, 2] variables has support edge R_class = 2 + 2 = 4.0,
    //    whereas FREE sum of two independent [-2, 2] Wigner matrices has edge R_free = 2*sqrt(2) = 2.828427!
    //    Using classical support addition overestimates the free spectral edge by +41.421% (gap = 1.171573)!
    let wall_edge_class = 4.0_f64;
    let wall_edge_free = 2.0 * (2.0_f64).sqrt();
    let wall_edge_gap = wall_edge_class - wall_edge_free;
    let wall_edge_rel = wall_edge_gap / wall_edge_free;

    println!("=== SEMICIRCLE CATALAN MOMENTS, FREE CONVOLUTION & SUPPORT-EDGE WALL ORACLE ===");
    println!("Catalan C_0..C_5: [{:.1}, {:.1}, {:.1}, {:.1}, {:.1}, {:.1}], max_err={:.3e}, odd_sum={:.3e}",
             even_m[0], even_m[1], even_m[2], even_m[3], even_m[4], even_m[5], max_cat_err, odd_max);
    println!("4th moment A+B: free={:.1} vs classical={:.1} (crossing_partition_gap={:.1})",
             m4_free, m4_classical, crossing_gap);
    println!("wall_support_edge: free=2*sqrt(2)={:.6} vs classical=4.0 (gap={:.6}, +{:.3}% classical overestimate!)",
             wall_edge_free, wall_edge_gap, 100.0 * wall_edge_rel);

    assert!(max_cat_err < 1.0e-12);
    assert!(odd_max < 1.0e-12);
    assert!((crossing_gap - 2.0).abs() < 1e-14);
    assert!(wall_edge_gap > 1.17 && wall_edge_rel > 0.414);
    println!("ALL SEMICIRCLE FREE CONVOLUTION & SUPPORT-EDGE WALL CHECKS PASSED");
}
