// Pure-Rust exact numerical oracle for Marchenko-Pastur Random Matrix Bulk Spectral Law,
// Exact Free-Probability Moments m1, m2, m3, and BBP Rank-1 Spike Escape Failure Wall.
// Zero external crates, compiled with rustc -O.

use std::f64::consts::PI;

fn main() {
    // 1. Marchenko-Pastur Law for aspect ratio gamma = p / n = 1 / 4 = 0.25:
    //    Bulk edges: lam_- = (1 - sqrt(1/4))^2 = 0.25, lam_+ = (1 + sqrt(1/4))^2 = 2.25!
    //    Density: rho(x) = sqrt((lam_+ - x)(x - lam_-)) / (2 * pi * gamma * x)
    //    Substitution: x = m + r * cos(th) with m = 1 + gamma = 1.25, r = 2*sqrt(gamma) = 1.0,
    //    dx = -r sin(th) dth => sqrt((lam_+ - x)(x - lam_-)) dx = r^2 sin^2(th) dth!
    //    Exact moments:
    //      m0 = 1.0, m1 = 1.0, m2 = 1 + gamma = 1.25, m3 = 1 + 3*gamma + gamma^2 = 1.8125,
    //      m4 = 1 + 6*gamma + 6*gamma^2 + gamma^3 = 2.890625!
    let gamma = 0.25_f64;
    let lam_minus = (1.0 - gamma.sqrt()).powi(2); // exact 0.25
    let lam_plus = (1.0 + gamma.sqrt()).powi(2);  // exact 2.25
    let mid = 0.5 * (lam_minus + lam_plus);       // exact 1.25
    let rad = 0.5 * (lam_plus - lam_minus);       // exact 1.00

    let n_q = 2000usize;
    let mut mom = [0.0_f64; 5];
    for k in 0..n_q {
        let th = PI * ((k as f64) + 0.5) / (n_q as f64);
        let x = mid + rad * th.cos();
        let w = (rad * rad * th.sin().powi(2)) / (2.0 * PI * gamma * x) * (PI / (n_q as f64));
        let mut xp = 1.0;
        for j in 0..5 {
            mom[j] += w * xp;
            xp *= x;
        }
    }
    let exact_m = [
        1.0,
        1.0,
        1.0 + gamma,
        1.0 + 3.0 * gamma + gamma * gamma,
        1.0 + 6.0 * gamma + 6.0 * gamma * gamma + gamma.powi(3),
    ];
    let mut max_mom_err = 0.0_f64;
    for j in 0..5 {
        max_mom_err = max_mom_err.max((mom[j] - exact_m[j]).abs());
    }

    // 2. Exact BBP (Baik-Ben Arous-Peche) Phase Transition Threshold theta_c = sqrt(gamma) = 0.5!
    //    For rank-1 spike theta > theta_c, top eigenvalue pops out of bulk to exact:
    //      lambda_BBP(theta) = (1 + theta) * (1 + gamma / theta)!
    //    At theta = 3.0 > 0.5: lambda_BBP = 4 * (1 + 1/12) = 13/3 = 4.333333333 (+92.59% above lam_+ = 2.25!)
    //    At critical theta_c = 0.5: lambda_BBP(0.5) = 1.5 * 1.5 = 2.25 === lam_+ (exact continuous attachment!)
    let theta_c = gamma.sqrt(); // exact 0.5
    let bbp_crit = (1.0 + theta_c) * (1.0 + gamma / theta_c);
    let bbp_crit_err = (bbp_crit - lam_plus).abs();

    let theta_spike = 3.0_f64;
    let wall_bbp_spike = (1.0 + theta_spike) * (1.0 + gamma / theta_spike); // exact 13/3
    let wall_bbp_err = (wall_bbp_spike - (13.0 / 3.0)).abs();
    let wall_escape_gap = wall_bbp_spike - lam_plus; // exact 13/3 - 9/4 = 25/12 = 2.083333!

    // 3. HONEST FAILURE WALL: Sub-threshold spike theta = 0.2 < theta_c = 0.5 is INVISIBLE!
    //    Its limiting top eigenvalue sticks to lam_+ = 2.25 with zero overlap (overlap = 0.0),
    //    whereas super-threshold theta = 3.0 has exact eigenvector overlap^2 = (1 - gamma/theta^2)/(1 + gamma/theta) = 35/39!
    let overlap_sq_super = (1.0 - gamma / (theta_spike * theta_spike)) / (1.0 + gamma / theta_spike);
    let overlap_sq_exact = 35.0 / 39.0;
    let overlap_err = (overlap_sq_super - overlap_sq_exact).abs();

    println!("=== MARCHENKO-PASTUR FREE-PROBABILITY LAW & BBP SPIKE ESCAPE WALL ORACLE ===");
    println!("MP(gamma=1/4): edges=[{:.4}, {:.4}], m1={:.6}, m2={:.6}, m3={:.6}, m4={:.6}, max_err={:.3e}",
             lam_minus, lam_plus, mom[1], mom[2], mom[3], mom[4], max_mom_err);
    println!("BBP critical attachment(theta_c=0.5): bbp={:.12} vs lam_+={:.12} (err={:.3e})",
             bbp_crit, lam_plus, bbp_crit_err);
    println!("wall_bbp_spike(theta=3.0): lam_BBP={:.9} (exact 13/3, err={:.3e}), escape_gap={:.6} (25/12), overlap^2={:.6} (35/39, err={:.3e})",
             wall_bbp_spike, wall_bbp_err, wall_escape_gap, overlap_sq_super, overlap_err);

    assert!(max_mom_err < 1.0e-13);
    assert!(bbp_crit_err < 1.0e-15);
    assert!(wall_bbp_err < 1.0e-14);
    assert!((wall_escape_gap - 25.0 / 12.0).abs() < 1.0e-14);
    assert!(overlap_err < 1.0e-14);
    println!("ALL MARCHENKO-PASTUR & BBP SPIKE WALL CHECKS PASSED");
}
