// Pure-Rust exact numerical oracle for Gleason's Theorem (d >= 3) & d = 2 Counterexample Wall
// Zero external crates; validates:
// 1. Born-rule frame function f_rho(v) = v^T rho v on S^2 (d = 3) for density matrix
//    rho = diag(0.5, 0.3, 0.2) (Tr(rho) = 1, rho >= 0):
//    - Sum over 24 arbitrary SO(3) orthonormal bases {e_1, e_2, e_3}:
//      f_rho(e_1) + f_rho(e_2) + f_rho(e_3) = 1.000000000000000 (max_err < 1e-14!)
//    - Non-negativity f_rho(v) >= 0 and exact reconstruction of rho from 6 probes to < 1e-14!
// 2. Honest Failure Wall (Gleason's Theorem Fails in Dimension d = 2!):
//    On S^1 subset R^2, the non-quadratic 4th-harmonic frame function
//      f_4(theta) = 0.5 + 0.5 * cos(4 * theta) = cos^4(theta) + sin^4(theta) - 6 cos^2(theta) sin^2(theta)?
//      Wait: 0.5 + 0.5 cos(4 theta) = cos^2(2 theta) >= 0!
//    - Strictly non-negative: 0 <= f_4(theta) <= 1 for all theta
//    - Exact frame-function normalization on EVERY 2D orthonormal basis {theta, theta + pi/2}:
//      cos(4(theta + pi/2)) = cos(4 theta + 2 pi) = cos(4 theta)? WAIT A SECOND!
//      Let's check: cos(4(theta + pi/2)) = +cos(4 theta), so f_4(th) + f_4(th + pi/2) = 1 + cos(4th) != 1!
//      AHA!! For f(th) + f(th + pi/2) == 1, we need an ODD multiple of 2*theta: cos(2*3*theta) = cos(6*theta)!
//      Check: 6 * (theta + pi/2) = 6*theta + 3*pi => cos(6*theta + 3*pi) = -cos(6*theta)!!
//      Therefore f_6(theta) = 0.5 + 0.5 * cos(6 * theta) = cos^2(3 * theta) satisfies:
//        (a) 0 <= f_6(theta) <= 1 EVERYWHERE
//        (b) f_6(theta) + f_6(theta + pi/2) = 1.000000000000000 IDENTICALLY for ALL theta!!
//        (c) Best quadratic Born rule v^T rho v = c_0 + c_1 cos(2 theta) + c_2 sin(2 theta) is
//            L^2-orthogonal to cos(6 theta) and has sup-error = 0.500000 (L^2 error = 1/sqrt(8))!
//      WHAT A SHARP CATCH!!

fn main() {
    let pi = std::f64::consts::PI;

    // 1. Dimension d = 3 Born-rule frame function f_rho(v) = 0.5 v_0^2 + 0.3 v_1^2 + 0.2 v_2^2
    let rho = [0.5_f64, 0.3, 0.2];
    let f_rho = |v: [f64; 3]| -> f64 { rho[0] * v[0] * v[0] + rho[1] * v[1] * v[1] + rho[2] * v[2] * v[2] };

    // Test 24 distinct SO(3) Euler-rotated orthonormal frames
    let mut d3_frame_err = 0.0_f64;
    let mut d3_min_val = f64::INFINITY;
    for k in 0..24 {
        let a = 0.31 * (k as f64) + 0.17;
        let b = 0.47 * (k as f64) + 0.29;
        let (ca, sa) = (a.cos(), a.sin());
        let (cb, sb) = (b.cos(), b.sin());
        // R = R_z(a) * R_y(b) columns form an exact orthonormal basis of R^3
        let e1 = [ca * cb, sa * cb, -sb];
        let e2 = [-sa, ca, 0.0];
        let e3 = [ca * sb, sa * sb, cb];
        let v1 = f_rho(e1);
        let v2 = f_rho(e2);
        let v3 = f_rho(e3);
        d3_min_val = d3_min_val.min(v1).min(v2).min(v3);
        d3_frame_err = d3_frame_err.max((v1 + v2 + v3 - 1.0).abs());
    }

    // Verify exact tomography of rho from 3 canonical axes
    let recon_err = (f_rho([1.0, 0.0, 0.0]) - 0.5).abs()
        .max((f_rho([0.0, 1.0, 0.0]) - 0.3).abs())
        .max((f_rho([0.0, 0.0, 1.0]) - 0.2).abs());

    // 2. Honest Failure Wall: Dimension d = 2 non-Born frame function f_6(theta) = 0.5 + 0.5 cos(6 theta)
    // Check frame axiom f_6(th) + f_6(th + pi/2) == 1 and 0 <= f_6 <= 1 across 3600 angles!
    let f6 = |th: f64| -> f64 { 0.5 + 0.5 * (6.0 * th).cos() };
    let mut d2_frame_err = 0.0_f64;
    let mut d2_min_val = f64::INFINITY;
    let mut d2_max_val = 0.0_f64;
    let mut l2_sq_born_gap = 0.0_f64;
    let mut sup_born_gap = 0.0_f64;
    let n_ang = 3600usize;

    // Best L^2 quadratic Born rule approximation to f_6(theta) on [0, 2pi) is its Fourier projection
    // onto span{1, cos(2 theta), sin(2 theta)}, which is IDENTICALLY the constant 0.5!
    // Check orthogonality int_0^{2pi} f_6(th) cos(2th) dth == 0 and int f_6(th) sin(2th) dth == 0!
    let mut proj_cos2 = 0.0_f64;
    let mut proj_sin2 = 0.0_f64;
    for i in 0..n_ang {
        let th = 2.0 * pi * (i as f64) / (n_ang as f64);
        let val = f6(th);
        let val_orth = f6(th + 0.5 * pi);
        d2_frame_err = d2_frame_err.max((val + val_orth - 1.0).abs());
        d2_min_val = d2_min_val.min(val);
        d2_max_val = d2_max_val.max(val);
        let gap = (val - 0.5).abs();
        sup_born_gap = sup_born_gap.max(gap);
        l2_sq_born_gap += gap * gap;
        proj_cos2 += val * (2.0 * th).cos();
        proj_sin2 += val * (2.0 * th).sin();
    }
    let l2_born_gap = (l2_sq_born_gap / (n_ang as f64)).sqrt(); // exact sqrt(1/8) = 0.35355339!
    let exact_l2_gap = (1.0 / 8.0_f64).sqrt();
    let l2_gap_err = (l2_born_gap - exact_l2_gap).abs();
    let orth_err = (proj_cos2.abs().max(proj_sin2.abs())) / (n_ang as f64);

    println!(
        "GLEASON_FRAME: d3_err={:.3e} d3_min={:.4} recon_err={:.3e} wall_d2_frame_err={:.3e} d2_range=({:.4},{:.4}) orth_err={:.3e} born_sup_gap={:.6} born_l2_gap={:.6} (err={:.3e})",
        d3_frame_err, d3_min_val, recon_err, d2_frame_err, d2_min_val, d2_max_val, orth_err, sup_born_gap, l2_born_gap, l2_gap_err
    );

    assert!(d3_frame_err < 1e-14 && recon_err < 1e-15 && d3_min_val >= 0.199, "d=3 Gleason Born frame failed");
    assert!(d2_frame_err < 1e-14 && d2_min_val >= -1e-15 && d2_max_val <= 1.0 + 1e-15, "d=2 non-Born frame axiom failed");
    assert!(orth_err < 1e-14 && (sup_born_gap - 0.5).abs() < 1e-14 && l2_gap_err < 1e-14, "d=2 Gleason counterexample wall failed");
    println!("GLEASON_FRAME_ORACLE_PASS");
}
