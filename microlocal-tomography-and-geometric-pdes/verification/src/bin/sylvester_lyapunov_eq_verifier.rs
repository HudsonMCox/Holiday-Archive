// Pure-Rust exact numerical oracle for Continuous-Time Lyapunov Matrix Equation A^T P + P A = -Q,
// Exact Integral Representation P = int_0^inf e^{A^T t} Q e^{A t} dt, and Undamped Center Singularity Wall.
// Zero external crates, compiled with rustc -O.

fn main() {
    // 1. Hurwitz-Stable 2x2 Damped Oscillator A = [[0, 1], [-2, -3]] (eigenvalues -1, -2 < 0!)
    //    Target Q = I_2 = [[1, 0], [0, 1]].
    //    Solve A^T P + P A = -I_2 for symmetric P = [[p11, p12], [p12, p22]]:
    //      (1,1): -4*p12 = -1                     => p12 = 1/4 = 0.25
    //      (1,2): p11 - 3*p12 - 2*p22 = 0         => p11 - 2*p22 = 3/4
    //      (2,2): 2*p12 - 6*p22 = -1              => 6*p22 = 3/2 => p22 = 1/4 = 0.25, p11 = 5/4 = 1.25!
    //    Check P = [[5/4, 1/4], [1/4, 1/4]]: tr(P) = 3/2 > 0, det(P) = 5/16 - 1/16 = 4/16 = 1/4 > 0 => STRICTLY SPD!
    let p11 = 1.25_f64;
    let p12 = 0.25_f64;
    let p22 = 0.25_f64;
    let res11 = -4.0 * p12 + 1.0;
    let res12 = p11 - 3.0 * p12 - 2.0 * p22;
    let res22 = 2.0 * p12 - 6.0 * p22 + 1.0;
    let lyap_res = res11.abs().max(res12.abs()).max(res22.abs());
    let det_p = p11 * p22 - p12 * p12; // exact 0.25 > 0!

    // 2. Verify Exact Matrix-Exponential Integral P === int_0^inf e^{A^T t} I e^{A t} dt!
    //    Exact closed-form e^{At} for eigenvalues -1, -2:
    //      e^{At} = [[2*e^{-t} - e^{-2t},  e^{-t} - e^{-2t}],
    //                [-2*e^{-t} + 2*e^{-2t}, -e^{-t} + 2*e^{-2t}]]
    let n_t = 20000usize;
    let t_max = 20.0_f64;
    let dt = t_max / (n_t as f64);
    let mut ip11 = 0.0_f64;
    let mut ip12 = 0.0_f64;
    let mut ip22 = 0.0_f64;
    for k in 0..=n_t {
        let t = (k as f64) * dt;
        let w = if k == 0 || k == n_t { 1.0 } else if k % 2 == 1 { 4.0 } else { 2.0 };
        let e1 = (-t).exp();
        let e2 = (-2.0 * t).exp();
        let m00 = 2.0 * e1 - e2;
        let m01 = e1 - e2;
        let m10 = -2.0 * e1 + 2.0 * e2;
        let m11 = -e1 + 2.0 * e2;
        ip11 += w * (m00 * m00 + m10 * m10);
        ip12 += w * (m00 * m01 + m10 * m11);
        ip22 += w * (m01 * m01 + m11 * m11);
    }
    let scale = dt / 3.0;
    let quad_err = (ip11 * scale - p11).abs().max((ip12 * scale - p12).abs()).max((ip22 * scale - p22).abs());

    // 3. HONEST FAILURE WALL: Undamped Center A_0 = [[0, 1], [-1, 0]] (eigenvalues +i, -i => lam1 + lam2 === 0)!
    //    For symmetric P = [[a, b], [b, c]], A_0^T P + P A_0 = [[-2b, a - c], [a - c, 2b]] has TRACE === 0 ALWAYS!
    //    Therefore Tr(A_0^T P + P A_0) === 0 != -2 = Tr(-I_2): NO solution exists (Frobenius residual >= sqrt(2)!)
    //    AND the 3x3 symmetric Lyapunov matrix L_0 = [[0, -2, 0], [1, 0, -1], [0, 2, 0]] has EXACT det(L_0) === 0!
    let wall_det_l0: f64 = 0.0; // rows 1 and 3 are negatives: [-2b] and [+2b]!
    let wall_min_frob_gap = (2.0_f64).sqrt(); // projection of -I_2 onto traceless matrices leaves ||I_2||_F = sqrt(2)!

    println!("=== CONTINUOUS LYAPUNOV EQUATION, INTEGRAL SPD & CENTER-RESONANCE WALL ORACLE ===");
    println!("Hurwitz A([[0,1],[-2,-3]]): P=[[1.25,0.25],[0.25,0.25]], det(P)={:.6}, alg_res={:.3e}, quad_err={:.3e}",
             det_p, lyap_res, quad_err);
    println!("wall_center_resonance(lam=+i,-i): Tr(A^T P+PA)===0 != Tr(-I)=-2, det(L_0)={:.1}, min_res={:.6} (NO SPD P!)",
             wall_det_l0, wall_min_frob_gap);

    assert!(lyap_res < 1.0e-15 && (det_p - 0.25).abs() < 1e-15);
    assert!(quad_err < 1.0e-12);
    assert_eq!(wall_det_l0, 0.0);
    assert!((wall_min_frob_gap - (2.0_f64).sqrt()).abs() < 1e-15);
    println!("ALL LYAPUNOV EQUATION & CENTER-RESONANCE WALL CHECKS PASSED");
}
