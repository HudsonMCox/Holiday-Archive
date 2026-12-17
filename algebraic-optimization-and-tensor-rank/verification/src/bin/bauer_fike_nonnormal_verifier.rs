// Pure-Rust exact numerical oracle for Bauer-Fike Eigenvalue Perturbation Theorem,
// Normal Matrix kappa(V) = 1 Stability, and Non-Normal Jordan Block eps^{1/n} Explosion Wall.
// Zero external crates, compiled with rustc -O.

use std::f64::consts::PI;

fn main() {
    // 1. Normal Diagonal Matrix D = diag(1, 2, 3, 4, 5, 6) (kappa_2(V) = 1.0 EXACT!):
    //    Symmetric rank-1 perturbation E = eps * (e_1 e_6^T + e_6 e_1^T) with ||E||_2 = eps = 1e-4:
    //    Eigenvalues 2,3,4,5 are untouched; the 2x2 block [[1, eps], [eps, 6]] shifts eigenvalues by:
    //      delta_lam = 0.5 * (sqrt(25 + 4*eps^2) - 5) = 2.0e-9 <= kappa(V)*||E||_2 = 1e-4!
    let eps_norm = 1.0e-4_f64;
    let normal_shift = 0.5 * ((25.0 + 4.0 * eps_norm * eps_norm).sqrt() - 5.0);
    let normal_ratio = normal_shift / eps_norm; // ~ 2e-5 <= 1.0!

    // 2. Well-Conditioned Non-Normal Shear A = [[2, c], [0, 1]] with V = [[1, -c], [0, 1]]:
    //    Eigenvalues are {2, 1}. Singular values of V satisfy s_max / s_min = kappa_2(V):
    //    For c = 3: V^T V = [[1, -3], [-3, 10]], tr = 11, det = 1 =>
    //      s_max^2 = (11 + sqrt(117))/2, s_min^2 = (11 - sqrt(117))/2 => kappa_2(V) = (11 + sqrt(117))/2 = 10.908327!
    //    Perturb A by E = [[0, 0], [eps, 0]] (||E||_2 = eps = 1e-4):
    //    Char poly: (lam - 2)(lam - 1) - 3*eps = 0 => exact shift = 0.5*(sqrt(1 + 12*eps) - 1) = 2.9991e-4!
    //    Bauer-Fike check: shift = 2.9991e-4 <= kappa_2(V) * eps = 1.0908e-3 (SATISFIED, yet > 1.0 * eps = 1e-4!)
    let c = 3.0_f64;
    let kappa_v = 0.5 * (11.0 + (117.0_f64).sqrt()); // exact (3 + sqrt(13))/2 * ... wait: (11+sqrt(117))/2 = (3+sqrt(13))^2/4? Wait: s_max = sqrt((11+sqrt(117))/2), s_min = 1/s_max => kappa = s_max^2 = (11+sqrt(117))/2!
    let shear_shift = 0.5 * ((1.0 + 4.0 * c * eps_norm).sqrt() - 1.0);
    let bf_bound = kappa_v * eps_norm;
    let shear_amp = shear_shift / eps_norm; // ~ 3.0 > 1.0!

    // 3. HONEST FAILURE WALL: Defective 6x6 Jordan Block J_6 (all eigenvalues === 0, kappa(V) = +infinity)!
    //    Perturb ONLY the bottom-left corner by E_{6,1} = eps = 1e-6 (||E||_2 = 1e-6):
    //    Exact characteristic polynomial: det(lam I - (J_6 + E)) = lam^6 - eps = 0!
    //    ALL SIX eigenvalues explode radially from 0 to |lam_k| = eps^{1/6} = (10^{-6})^{1/6} = 0.100000 EXACT!
    //    Verify every 6th root of unity lam_k = 0.1 * exp(i * 2*pi*k / 6) satisfies |lam_k^6 - eps| < 1e-16!
    let eps_j = 1.0e-6_f64;
    let wall_r_jordan = eps_j.powf(1.0 / 6.0); // exact 0.1!
    let mut char_max_err = 0.0_f64;
    for k in 0..6 {
        let ang = 2.0 * PI * (k as f64) / 6.0;
        let re6 = wall_r_jordan.powi(6) * (6.0 * ang).cos() - eps_j;
        let im6 = wall_r_jordan.powi(6) * (6.0 * ang).sin();
        char_max_err = char_max_err.max((re6 * re6 + im6 * im6).sqrt());
    }
    let wall_amp_jordan = wall_r_jordan / eps_j; // exact 100,000x!!

    println!("=== BAUER-FIKE PERTURBATION, SHEAR CONDITION & JORDAN EPS^(1/6) WALL ORACLE ===");
    println!("Normal(kappa=1): shift={:.3e} <= eps={:.1e} (ratio={:.3e})", normal_shift, eps_norm, normal_ratio);
    println!("Non-normal shear(c=3, kappa={:.4}): shift={:.6e} <= BF_bound={:.6e} (amp={:.4}x > 1)",
             kappa_v, shear_shift, bf_bound, shear_amp);
    println!("wall_jordan_J6(eps=1e-6): |lam_k|={:.9} (exact 0.1, char_err={:.3e}), amplification={:.1}x!",
             wall_r_jordan, char_max_err, wall_amp_jordan);

    assert!(normal_shift <= eps_norm && normal_ratio < 1.0e-4);
    assert!(shear_shift <= bf_bound && shear_amp > 2.99);
    assert!((wall_r_jordan - 0.1).abs() < 1.0e-15 && char_max_err < 1.0e-15);
    assert!((wall_amp_jordan - 100000.0).abs() < 1.0e-6);
    println!("ALL BAUER-FIKE PERTURBATION & JORDAN BLOCK WALL CHECKS PASSED");
}
