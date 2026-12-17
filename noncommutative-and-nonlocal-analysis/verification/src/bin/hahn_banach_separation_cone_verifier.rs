// Pure-Rust exact numerical oracle for Hahn-Banach Norm-Preserving Extension,
// Strict Convex Hyperplane Separation, and Non-Convex / L^{1/2} Failure Wall.
// Zero external crates, compiled with rustc -O.

use std::f64::consts::PI;

fn main() {
    // 1. Exact Hahn-Banach norm-preserving extension on (R^4, ||.||_1) with dual (R^4, ||.||_inf):
    //    Subspace M = span{ e1 + e2, e3 + e4 }.
    //    Define f0 on M by f0(a*(e1+e2) + b*(e3+e4)) = 2*a - 2*b.
    //    For any v = (a, a, b, b) in M: ||v||_1 = 2|a| + 2|b|, |f0(v)| = |2a - 2b| <= 2|a| + 2|b| = ||v||_1,
    //    with equality at (1/2, 1/2, 0, 0) => exact subspace operator norm ||f0||_{M*} = 1.
    //    Hahn-Banach extension F(x) = <w, x> with w = (1, 1, -1, -1) satisfies:
    //    (a) F|_M == f0 identically;
    //    (b) ||F||_{(R^4, l1)*} = ||w||_inf = 1 == ||f0||_{M*}!
    let w_ext = [1.0_f64, 1.0, -1.0, -1.0];
    let mut sub_err: f64 = 0.0;
    let mut max_sub_ratio: f64 = 0.0;
    let mut max_full_ratio: f64 = 0.0;

    // Test 400 points in subspace M
    for ia in -10..=10 {
        for ib in -10..=10 {
            if ia == 0 && ib == 0 { continue; }
            let a = ia as f64;
            let b = ib as f64;
            let v = [a, a, b, b];
            let f0_val = 2.0 * a - 2.0 * b;
            let f_ext_val: f64 = (0..4).map(|k| w_ext[k] * v[k]).sum();
            sub_err = sub_err.max((f_ext_val - f0_val).abs());
            let l1 = v.iter().map(|z| z.abs()).sum::<f64>();
            max_sub_ratio = max_sub_ratio.max(f0_val.abs() / l1);
        }
    }

    // Test 2401 grid points across all of R^4 to verify ||F|| = 1
    for i0 in -3..=3 {
        for i1 in -3..=3 {
            for i2 in -3..=3 {
                for i3 in -3..=3 {
                    if i0 == 0 && i1 == 0 && i2 == 0 && i3 == 0 { continue; }
                    let x = [i0 as f64, i1 as f64, i2 as f64, i3 as f64];
                    let fx: f64 = (0..4).map(|k| w_ext[k] * x[k]).sum();
                    let l1 = x.iter().map(|z| z.abs()).sum::<f64>();
                    max_full_ratio = max_full_ratio.max(fx.abs() / l1);
                }
            }
        }
    }
    let norm_preservation_err = (max_full_ratio - max_sub_ratio).abs();

    // 2. Strict Hyperplane Separation of disjoint compact convex sets:
    //    K1 = B_1(0) and K2 = B_1(c) in R^2 with c = (3, 4), ||c|| = 5.
    //    Separating unit normal u = (3/5, 4/5):
    //    sup_{x in K1} <u, x> = 1, inf_{y in K2} <u, y> = 5 - 1 = 4, strict margin = 3.0!
    let u = [0.6_f64, 0.8];
    let c = [3.0_f64, 4.0];
    let mut sup_k1 = f64::NEG_INFINITY;
    let mut inf_k2 = f64::INFINITY;
    let n_ang = 720usize;
    for k in 0..n_ang {
        let th = 2.0 * PI * (k as f64) / (n_ang as f64);
        let p1 = [th.cos(), th.sin()];
        let p2 = [c[0] + th.cos(), c[1] + th.sin()];
        let v1 = u[0] * p1[0] + u[1] * p1[1];
        let v2 = u[0] * p2[0] + u[1] * p2[1];
        if v1 > sup_k1 { sup_k1 = v1; }
        if v2 < inf_k2 { inf_k2 = v2; }
    }
    let strict_margin = inf_k2 - sup_k1;
    let margin_err = (strict_margin - 3.0).abs();

    // 3. HONEST FAILURE WALL A: Non-Convex Annulus vs Origin cannot be separated by ANY hyperplane
    //    A = { x in R^2 : 2 <= ||x|| <= 3 }, B = { (0,0) }, dist(A, B) = 2 > 0,
    //    yet for EVERY unit direction w, min_{x in A} <w, x> = -3 < 0 < +3 = max_{x in A} <w, x>.
    let mut best_annulus_sep = f64::NEG_INFINITY;
    for iw in 0..360 {
        let phi = 2.0 * PI * (iw as f64) / 360.0;
        let w = [phi.cos(), phi.sin()];
        let mut min_a = f64::INFINITY;
        for ia in 0..360 {
            let th = 2.0 * PI * (ia as f64) / 360.0;
            let x = [3.0 * th.cos(), 3.0 * th.sin()];
            let val = w[0] * x[0] + w[1] * x[1];
            if val < min_a { min_a = val; }
        }
        // Margin separating A from origin (which has <w,0>=0) is min_a - 0
        if min_a > best_annulus_sep { best_annulus_sep = min_a; }
    }

    // 4. HONEST FAILURE WALL B: Non-locally-convex L^p (p = 1/2) triangle inequality reversal
    //    For p = 1/2: ||x||_{1/2} = (sum |x_i|^{1/2})^2.
    //    Take e1 = (1,0), e2 = (0,1): ||e1||_{1/2} = 1, ||e2||_{1/2} = 1,
    //    but ||e1 + e2||_{1/2} = (1 + 1)^2 = 4 > 2 = ||e1||_{1/2} + ||e2||_{1/2} (factor 2x violation!).
    let lhalf = |v: [f64; 2]| -> f64 { (v[0].abs().sqrt() + v[1].abs().sqrt()).powi(2) };
    let e1_norm = lhalf([1.0, 0.0]);
    let e2_norm = lhalf([0.0, 1.0]);
    let sum_norm = lhalf([1.0, 1.0]);
    let lhalf_violation = sum_norm - (e1_norm + e2_norm);

    println!("=== HAHN-BANACH EXTENSION & SEPARATION WALL ORACLE ===");
    println!("subspace_ext_err = {:.3e}, ||f0||_M* = {:.12}, ||F||_X* = {:.12}, norm_err = {:.3e}",
             sub_err, max_sub_ratio, max_full_ratio, norm_preservation_err);
    println!("sup_K1 = {:.12}, inf_K2 = {:.12}, strict_margin = {:.12}, margin_err = {:.3e}",
             sup_k1, inf_k2, strict_margin, margin_err);
    println!("wall_nonconvex_best_margin = {:.6} (strictly -3.0, zero separating hyperplane!)", best_annulus_sep);
    println!("wall_lhalf: ||e1||={:.1}, ||e2||={:.1}, ||e1+e2||={:.1}, violation={:.1}",
             e1_norm, e2_norm, sum_norm, lhalf_violation);

    assert!(sub_err < 1.0e-14);
    assert!(norm_preservation_err < 1.0e-14);
    assert!((max_full_ratio - 1.0).abs() < 1.0e-14);
    assert!(margin_err < 1.0e-4);
    assert!(best_annulus_sep < -2.99, "Non-convex annulus must defeat all separating hyperplanes");
    assert!((lhalf_violation - 2.0).abs() < 1.0e-12, "L^(1/2) triangle reversal exact");
    println!("ALL HAHN-BANACH & SEPARATION WALL CHECKS PASSED");
}
