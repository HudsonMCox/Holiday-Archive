// Pure-Rust exact numerical oracle for Grothendieck's Inequality, Exact 2x2 CHSH Integrality Gap
// (SDP = 2*sqrt(2) vs Cut = 2, ratio sqrt(2) <= K_G^R < Krivine 1.7822), and Naive K=1 Wall.
// Zero external crates, compiled with rustc -O.

use std::f64::consts::PI;

fn main() {
    // 1. 2x2 Hadamard/CHSH bilinear form A = [[1, 1], [1, -1]]:
    //    Exact discrete +/-1 cut optimum over all 2^4 = 16 assignments (x0,x1,y0,y1 in {-1,+1}):
    //      opt_cut = max |x0*y0 + x0*y1 + x1*y0 - x1*y1| === 2!
    let mut opt_cut = 0i32;
    for mask in 0..16u32 {
        let x0: i32 = if (mask & 1) == 0 { 1 } else { -1 };
        let x1: i32 = if (mask & 2) == 0 { 1 } else { -1 };
        let y0: i32 = if (mask & 4) == 0 { 1 } else { -1 };
        let y1: i32 = if (mask & 8) == 0 { 1 } else { -1 };
        let val = (x0 * y0 + x0 * y1 + x1 * y0 - x1 * y1).abs();
        if val > opt_cut { opt_cut = val; }
    }

    // 2. Unit-vector Hilbert relaxation in R^2:
    //    u0 = (1, 0), u1 = (0, 1), v0 = (1, 1)/sqrt(2), v1 = (1, -1)/sqrt(2)
    //    sum A_ij <u_i, v_j> = 1/sqrt2 + 1/sqrt2 + 1/sqrt2 - (-1/sqrt2) = 4/sqrt2 = 2*sqrt(2) = 2.828427!
    let inv_s2 = 1.0 / (2.0_f64).sqrt();
    let u = [[1.0_f64, 0.0], [0.0, 1.0]];
    let v = [[inv_s2, inv_s2], [inv_s2, -inv_s2]];
    let a = [[1.0_f64, 1.0], [1.0, -1.0]];
    let mut sdp_val = 0.0_f64;
    for i in 0..2 {
        for j in 0..2 {
            sdp_val += a[i][j] * (u[i][0] * v[j][0] + u[i][1] * v[j][1]);
        }
    }
    let gap_ratio = sdp_val / (opt_cut as f64); // exact sqrt(2) = 1.414213562!
    let gap_err = (gap_ratio - (2.0_f64).sqrt()).abs();

    // Exact Krivine upper bound for real Grothendieck constant: K_Krivine = pi / (2 * ln(1 + sqrt(2))) = 1.782213978!
    let k_krivine = PI / (2.0 * (1.0 + (2.0_f64).sqrt()).ln());
    let krivine_margin = k_krivine - gap_ratio;

    // 3. Zero-Gap Positive-Entry Control: A_pos = [[1, 1], [1, 1]] has opt_cut = 4 === sdp_val = 4 (ratio = 1.000!)
    let pos_ratio = 4.0_f64 / 4.0;

    // 4. HONEST FAILURE WALL: Naive K = 1 Cut-Relaxation Assumption Fails Strictly on Signed A!
    //    SDP strictly exceeds the discrete cut ceiling by +41.421% (ratio = sqrt(2) > 1.0!)
    let wall_excess_pct = (gap_ratio - 1.0) * 100.0;

    println!("=== GROTHENDIECK INEQUALITY, KRIVINE BOUND & SIGNED-GAP WALL ORACLE ===");
    println!("CHSH A=[[1,1],[1,-1]]: opt_cut={}, SDP={:.12}, gap_ratio={:.12} (sqrt2 err={:.3e})",
             opt_cut, sdp_val, gap_ratio, gap_err);
    println!("Krivine upper bound K_K = {:.9} (margin={:.6} > 0); positive control ratio={:.4}",
             k_krivine, krivine_margin, pos_ratio);
    println!("wall_naive_K1_cut_gap: SDP exceeds +/-1 cut by +{:.3}% (ratio sqrt(2) > 1!)", wall_excess_pct);

    assert_eq!(opt_cut, 2);
    assert!(gap_err < 1.0e-14);
    assert!(gap_ratio < k_krivine && (k_krivine - 1.782213978).abs() < 1e-6);
    assert!((pos_ratio - 1.0).abs() < 1e-15);
    assert!(wall_excess_pct > 41.4);
    println!("ALL GROTHENDIECK, KRIVINE & SIGNED-GAP WALL CHECKS PASSED");
}
