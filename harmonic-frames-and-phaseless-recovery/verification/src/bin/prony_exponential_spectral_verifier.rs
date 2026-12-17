// Pure-Rust exact numerical oracle for Prony Exponential Super-Resolution Spectral Method,
// Exact 2x2 Hankel Pole/Amplitude Recovery, and Coalescing-Poles Ill-Conditioned Wall.
// Zero external crates, compiled with rustc -O.

fn prony_2pole(y: [f64; 4]) -> (f64, f64, f64, f64, f64) {
    // y[k] = c1 * z1^k + c2 * z2^k for k = 0, 1, 2, 3
    // Linear recurrence: y[2] + a1*y[1] + a0*y[0] = 0, y[3] + a1*y[2] + a0*y[1] = 0
    // Hankel matrix H = [[y0, y1], [y1, y2]], det = y0*y2 - y1^2
    let det = y[0] * y[2] - y[1] * y[1];
    let a0 = (-y[2] * y[2] + y[1] * y[3]) / det;
    let a1 = (-y[0] * y[3] + y[1] * y[2]) / det;
    // Roots of z^2 + a1*z + a0 = 0
    let disc = (a1 * a1 - 4.0 * a0).max(0.0).sqrt();
    let z1 = 0.5 * (-a1 + disc); // larger pole
    let z2 = 0.5 * (-a1 - disc); // smaller pole
    // Vandermonde solve: c1 + c2 = y0, c1*z1 + c2*z2 = y1
    let c1 = (y[1] - y[0] * z2) / (z1 - z2);
    let c2 = y[0] - c1;
    (z1, z2, c1, c2, det)
}

fn main() {
    // 1. Well-separated 2-exponential signal: z1 = 0.9, z2 = 0.6, c1 = 2.0, c2 = 1.5
    let (z1_t, z2_t, c1_t, c2_t) = (0.9_f64, 0.6_f64, 2.0_f64, 1.5_f64);
    let mut y = [0.0_f64; 4];
    for k in 0..4 {
        y[k] = c1_t * z1_t.powi(k as i32) + c2_t * z2_t.powi(k as i32);
    }
    let (z1, z2, c1, c2, h_det) = prony_2pole(y);
    let pole_err = (z1 - z1_t).abs().max((z2 - z2_t).abs());
    let amp_err = (c1 - c1_t).abs().max((c2 - c2_t).abs());
    // Exact Hankel determinant identity: det(H) = c1 * c2 * (z1 - z2)^2 = 2.0 * 1.5 * 0.09 = 0.27 EXACT!
    let h_det_err = (h_det - 0.27).abs();

    // 2. HONEST FAILURE WALL: Coalescing poles z1 = 0.8001, z2 = 0.8000 (dz = 1e-4)!
    //    Exact Hankel det collapses to c1 * c2 * dz^2 = 3.0 * 1e-8!
    //    Adding tiny measurement noise delta = 1e-6 to y[2] destroys pole & amplitude recovery completely!
    let (zw1, zw2) = (0.8001_f64, 0.8000_f64);
    let mut yw = [0.0_f64; 4];
    for k in 0..4 {
        yw[k] = 2.0 * zw1.powi(k as i32) + 1.5 * zw2.powi(k as i32);
    }
    let wall_clean_det = yw[0] * yw[2] - yw[1] * yw[1]; // exact 3e-8!
    yw[2] += 1.0e-6; // tiny 1e-6 noise!
    let (pz1, pz2, pc1, _pc2, _) = prony_2pole(yw);
    let wall_pole_err = (pz1 - zw1).abs().max((pz2 - zw2).abs());
    let wall_amp_err = (pc1 - 2.0).abs();
    let wall_noise_amp = wall_pole_err / 1.0e-6; // > 100,000x noise amplification!

    println!("=== PRONY EXPONENTIAL SUPER-RESOLUTION & COALESCING-POLE WALL ORACLE ===");
    println!("Well-separated(0.9, 0.6): pole_err={:.3e}, amp_err={:.3e}, Hankel_det={:.6} (exact 0.27, err={:.3e})",
             pole_err, amp_err, h_det, h_det_err);
    println!("wall_coalescing(dz=1e-4, noise=1e-6): clean_det={:.3e}, pole_err={:.6}, amp_err={:.4}, noise_amp={:.1}x!",
             wall_clean_det, wall_pole_err, wall_amp_err, wall_noise_amp);

    assert!(pole_err < 1.0e-13 && amp_err < 1.0e-13);
    assert!(h_det_err < 1.0e-14);
    assert!(wall_clean_det < 4.0e-8 && wall_pole_err > 0.1 && wall_noise_amp > 1.0e5);
    println!("ALL PRONY SUPER-RESOLUTION & COALESCING-POLE WALL CHECKS PASSED");
}
