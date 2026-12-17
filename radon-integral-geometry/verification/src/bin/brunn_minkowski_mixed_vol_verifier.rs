// Pure-Rust exact numerical oracle for Brunn-Minkowski Concavity, Alexandrov-Fenchel
// Mixed Area Inequality, and Naive Un-Rooted Volume Concavity Failure Wall.
// Zero external crates, compiled with rustc -O.

fn main() {
    // 1. Axis-aligned rectangles K = [0, 4] x [0, 1] (Area = 4) and L = [0, 1] x [0, 4] (Area = 4)
    //    Exact Minkowski convex combination (1-t)*K + t*L is rectangle [0, 4-3t] x [0, 1+3t]:
    //    Area(t) = (4 - 3t)(1 + 3t) = 4 + 9t - 9t^2 = (1-t)^2*4 + 2t(1-t)*(17/2) + t^2*4!
    //    Exact mixed area V(K, L) = (4*4 + 1*1)/2 = 17/2 = 8.5.
    let area_k = 4.0_f64;
    let area_l = 4.0_f64;
    let mixed_kl = 8.5_f64;
    let af_gap = mixed_kl * mixed_kl - area_k * area_l; // 72.25 - 16 = 56.25 exact!

    // Check Brunn-Minkowski sqrt(Area((1-t)K + tL)) >= (1-t)sqrt(Area(K)) + t*sqrt(Area(L)) across 101 t values
    let mut bm_violations = 0usize;
    let mut max_bm_surplus = 0.0_f64;
    let mut poly_err_max = 0.0_f64;
    for i in 0..=100 {
        let t = (i as f64) / 100.0;
        let w = (1.0 - t) * 4.0 + t * 1.0;
        let h = (1.0 - t) * 1.0 + t * 4.0;
        let area_t = w * h;
        let poly_t = (1.0 - t).powi(2) * area_k + 2.0 * t * (1.0 - t) * mixed_kl + t * t * area_l;
        poly_err_max = poly_err_max.max((area_t - poly_t).abs());

        let lhs = area_t.sqrt();
        let rhs = (1.0 - t) * area_k.sqrt() + t * area_l.sqrt();
        if lhs + 1.0e-14 < rhs { bm_violations += 1; }
        if lhs - rhs > max_bm_surplus { max_bm_surplus = lhs - rhs; }
    }
    // Exact midpoint t=0.5: Area = 2.5*2.5 = 6.25, sqrt(Area) = 2.5 vs rhs = 2.0 => surplus = 0.5 exact!
    let surplus_mid_err = (max_bm_surplus - 0.5).abs();

    // 2. Homothetic equality case: K = [0, 4] x [0, 1], L2 = 2*K = [0, 8] x [0, 2] (Area = 16)
    //    V(K, 2K) = (4*2 + 1*8)/2 = 8.0 => V^2 - A(K)*A(2K) = 64 - 4*16 = 0 exact!
    let mixed_hom = (4.0 * 2.0 + 1.0 * 8.0) * 0.5;
    let af_hom_gap = (mixed_hom * mixed_hom - area_k * 16.0).abs();

    // 3. 3D Brunn-Minkowski cube-prism test:
    //    A = [0, 8] x [0, 1] x [0, 1] (Vol=8), B = [0, 1] x [0, 8] x [0, 1] (Vol=8)
    //    Midpoint 0.5*(A+B) = [0, 4.5] x [0, 4.5] x [0, 1] => Vol = 20.25
    //    Vol^(1/3) = 2.725680886 > 2.0 = 0.5*8^(1/3) + 0.5*8^(1/3) (surplus = 0.725681!)
    let vol3_mid = 4.5_f64 * 4.5 * 1.0;
    let bm3_surplus = vol3_mid.cbrt() - 2.0;

    // 4. HONEST FAILURE WALL: Un-rooted volume Vol((1-t)K + tL) is NOT concave in t!
    //    Take homothetic squares S1 = [0, 1]^2 (Area=1) and S2 = [0, 3]^2 (Area=9).
    //    At t = 0.5: (0.5*S1 + 0.5*S2) = [0, 2]^2 has Area = 4.0 < 5.0 = 0.5*1 + 0.5*9!
    //    Naive linear concavity fails by exact -1.0, while d=2 root sqrt(4) = 2 = 0.5*(1 + 3) holds with 0 error!
    let area_mid_naive = 2.0_f64 * 2.0;
    let linear_avg = 0.5 * 1.0 + 0.5 * 9.0;
    let wall_unrooted_deficit = area_mid_naive - linear_avg; // exact -1.0
    let rooted_eq_err = (area_mid_naive.sqrt() - (0.5 * 1.0_f64.sqrt() + 0.5 * 9.0_f64.sqrt())).abs();

    println!("=== BRUNN-MINKOWSKI & ALEXANDROV-FENCHEL MIXED VOLUME ORACLE ===");
    println!("mixed_area V(K,L) = {:.6}, AF_gap = {:.6} (exact 56.25), poly_err = {:.3e}", mixed_kl, af_gap, poly_err_max);
    println!("BM_2D: violations = {}, max_surplus = {:.12} (exact 0.5, err = {:.3e})", bm_violations, max_bm_surplus, surplus_mid_err);
    println!("homothetic_AF_gap = {:.3e}, BM_3D_mid_surplus = {:.9}", af_hom_gap, bm3_surplus);
    println!("wall_unrooted_concavity: Area(mid) = {:.1}, linear_avg = {:.1}, deficit = {:.1}, rooted_err = {:.3e}",
             area_mid_naive, linear_avg, wall_unrooted_deficit, rooted_eq_err);

    assert_eq!(bm_violations, 0);
    assert!(poly_err_max < 1.0e-14);
    assert!((af_gap - 56.25).abs() < 1.0e-14);
    assert!(surplus_mid_err < 1.0e-14);
    assert!(af_hom_gap < 1.0e-14);
    assert!(bm3_surplus > 0.72);
    assert!((wall_unrooted_deficit + 1.0).abs() < 1.0e-14);
    assert!(rooted_eq_err < 1.0e-14);
    println!("ALL BRUNN-MINKOWSKI & UNROOTED CONCAVITY WALL CHECKS PASSED");
}
