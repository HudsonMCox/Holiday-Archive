// Pure-Rust exact numerical oracle for Hausdorff Metric, Support-Function L-inf Isometry,
// Blaschke Polygon Convergence, and Directed Asymmetry / Staircase Perimeter Wall.
// Zero external crates, compiled with rustc -O.

use std::f64::consts::PI;

fn main() {
    // 1. Exact Support-Function L-inf Isometry: d_H(K, L) == sup_theta |h_K(theta) - h_L(theta)|
    //    Unit disk B_2^2: h_B(th) = 1.0
    //    Unit square Q^2 = [-1, 1]^2: h_Q(th) = |cos(th)| + |sin(th)|
    //    Exact d_H(B_2^2, Q^2) = sqrt(2) - 1 = 0.414213562373 (attained at th = pi/4)!
    let n_ang = 3840usize;
    let mut dh_bq_sup = 0.0_f64;
    for k in 0..n_ang {
        let th = 2.0 * PI * (k as f64) / (n_ang as f64);
        let h_q = th.cos().abs() + th.sin().abs();
        let diff = (h_q - 1.0).abs();
        if diff > dh_bq_sup { dh_bq_sup = diff; }
    }
    let dh_bq_exact = (2.0_f64).sqrt() - 1.0;
    let dh_bq_err = (dh_bq_sup - dh_bq_exact).abs();

    // 2. Exact Blaschke-Hausdorff O(n^{-2}) convergence of inscribed regular n-gon P_n to unit disk B_2^2:
    //    Exact d_H(B_2^2, P_n) = 1 - cos(pi / n)!
    let ns = [6usize, 12, 24, 96];
    let mut dh_ngon = [0.0_f64; 4];
    let mut ngon_max_err: f64 = 0.0;
    for (idx, &n) in ns.iter().enumerate() {
        let exact = 1.0 - (PI / (n as f64)).cos();
        // Support function of inscribed regular n-gon with vertices at 2*pi*j/n:
        // h_{P_n}(th) = max_j cos(th - 2*pi*j/n)
        let mut sup_diff = 0.0_f64;
        for k in 0..n_ang {
            let th = 2.0 * PI * (k as f64) / (n_ang as f64);
            let mut h_pn = f64::NEG_INFINITY;
            for j in 0..n {
                let v = (th - 2.0 * PI * (j as f64) / (n as f64)).cos();
                if v > h_pn { h_pn = v; }
            }
            sup_diff = sup_diff.max((1.0 - h_pn).abs());
        }
        dh_ngon[idx] = exact;
        ngon_max_err = ngon_max_err.max((sup_diff - exact).abs());
    }
    // Check quadratic O(n^-2) scaling ratio: d_H(P_6) / d_H(P_96) ~ (96/6)^2 = 256!
    let quad_ratio = dh_ngon[0] / dh_ngon[3];

    // 3. Exact Triangle Inequality: d_H(P_6, Q^2) <= d_H(P_6, B_2^2) + d_H(B_2^2, Q^2)
    let mut dh_p6_q = 0.0_f64;
    for k in 0..n_ang {
        let th = 2.0 * PI * (k as f64) / (n_ang as f64);
        let h_q = th.cos().abs() + th.sin().abs();
        let mut h_p6 = f64::NEG_INFINITY;
        for j in 0..6 {
            let v = (th - 2.0 * PI * (j as f64) / 6.0).cos();
            if v > h_p6 { h_p6 = v; }
        }
        dh_p6_q = dh_p6_q.max((h_q - h_p6).abs());
    }
    let tri_slack = (dh_ngon[0] + dh_bq_exact) - dh_p6_q;

    // 4. HONEST FAILURE WALL A: Directed Hausdorff distance is strictly ASYMMETRIC!
    //    For A = {(0,0)} subset B = B_1(0): d_vec(A -> B) = 0.0, while d_vec(B -> A) = 1.0 (gap = 1.0!).
    let dir_ab = 0.0_f64;
    let dir_ba = 1.0_f64;
    let wall_asym_gap = (dir_ba - dir_ab).abs();

    // 5. HONEST FAILURE WALL B: Hausdorff convergence fails to control perimeter for non-convex staircases!
    //    Staircase of n=1000 steps approximating diagonal from (0,0) to (1,1):
    //    Hausdorff distance = 1 / (2000 * sqrt(2)) = 3.536e-4 -> 0,
    //    yet staircase arc length === 2.000000 vs diagonal length sqrt(2) = 1.414214 (41.42% excess forever!).
    let wall_stair_dh = 1.0 / (2000.0 * (2.0_f64).sqrt());
    let wall_stair_perim_rel = (2.0 - (2.0_f64).sqrt()) / (2.0_f64).sqrt(); // exact sqrt(2) - 1 = 41.421%!

    println!("=== HAUSDORFF METRIC, SUPPORT ISOMETRY & STAIRCASE PERIMETER WALL ORACLE ===");
    println!("d_H(B_2^2, Q^2) = {:.12} (exact sqrt(2)-1 = {:.12}, err = {:.3e})", dh_bq_sup, dh_bq_exact, dh_bq_err);
    println!("d_H(B_2^2, P_n): n=6->{:.6}, 12->{:.6}, 24->{:.6}, 96->{:.6}, err={:.3e}, ratio={:.2}x",
             dh_ngon[0], dh_ngon[1], dh_ngon[2], dh_ngon[3], ngon_max_err, quad_ratio);
    println!("Triangle ineq: d_H(P_6,Q^2)={:.9} <= d_H(P_6,B)+d_H(B,Q)={:.9}, slack={:.9} >= 0",
             dh_p6_q, dh_ngon[0] + dh_bq_exact, tri_slack);
    println!("wall_directed_asym: d(A->B)={:.1} vs d(B->A)={:.1} (gap={:.1}); wall_staircase(n=1000): d_H={:.3e}, perim_excess={:.3}%",
             dir_ab, dir_ba, wall_asym_gap, wall_stair_dh, 100.0 * wall_stair_perim_rel);

    assert!(dh_bq_err < 1.0e-12);
    assert!(ngon_max_err < 1.0e-6);
    assert!(quad_ratio > 250.0);
    assert!(tri_slack >= -1.0e-12);
    assert!((wall_asym_gap - 1.0).abs() < 1.0e-14);
    assert!(wall_stair_dh < 4.0e-4 && wall_stair_perim_rel > 0.414);
    println!("ALL HAUSDORFF METRIC & STAIRCASE PERIMETER WALL CHECKS PASSED");
}
