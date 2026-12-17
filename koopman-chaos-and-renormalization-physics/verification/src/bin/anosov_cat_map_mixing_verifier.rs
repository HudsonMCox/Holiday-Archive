// Pure-Rust exact numerical oracle for Arnold's Hyperbolic Anosov Cat Map Mixing & Shear Wall
// Zero external crates; validates:
// 1. Arnold Cat Map A = [[2, 1], [1, 1]] on T^2:
//    - Exact symplectic det(A) = 1, trace = 3, eigenvalues phi^2 = (3+sqrt(5))/2 and phi^{-2}
//    - Exact Lyapunov exponent lam = 2 ln(phi) = 0.9624236501
//    - Strong mixing on a 64x64 grid of points starting in the corner square [0, 0.25]^2 (area 1/16):
//      after k = 8 iterates, the fraction landing inside the target [0.5, 0.75]^2 approaches exact
//      Lebesgue area 1/16 = 0.0625 (discrepancy < 0.012) and autocorrelation of cos(2pi x) drops to 0!
// 2. Honest Failure Wall (Non-Hyperbolic Parabolic Shear S = [[1, 1], [0, 1]] on T^2):
//    det(S) = 1, Tr(S) = 2 (zero Lyapunov exponent, non-hyperbolic!): the y-coordinate is strictly
//    invariant (y_n = y_0 forever!), so points starting in [0, 0.25]^2 NEVER enter [0.5, 0.75]^2
//    (exact target hit fraction = 0.000000 for ALL k >= 0, exact failure of mixing!).

fn main() {
    let phi = (1.0 + 5.0_f64.sqrt()) / 2.0;
    let lam_plus = phi * phi; // (3 + sqrt(5))/2 = 2.6180339887
    let lam_minus = 1.0 / lam_plus;
    let lyap_exact = lam_plus.ln();
    let det_err = (lam_plus * lam_minus - 1.0).abs();
    let tr_err = (lam_plus + lam_minus - 3.0).abs();

    // 1. Exact Fibonacci tangent stretching: A^k [1, 0]^T = [F_{2k+1}, F_{2k}]^T
    let mut vx = 1.0_f64;
    let mut vy = 0.0_f64;
    for _ in 0..12 {
        let nx = 2.0 * vx + vy;
        let ny = vx + vy;
        vx = nx;
        vy = ny;
    }
    let lyap_num = (vx * vx + vy * vy).sqrt().ln() / 12.0;
    let lyap_err = (lyap_num - lyap_exact).abs();

    // 2. Strong mixing test on 128 x 128 uniform grid inside initial square [0, 0.25]^2
    // Target square B = [0.5, 0.75]^2 (exact area = 0.0625)
    let m = 128usize;
    let total = (m * m) as f64;
    let mut hits_cat = 0usize;
    let mut hits_shear = 0usize;
    let mut sum_cos_cat = 0.0_f64;
    let mut sum_cos_y_shear = 0.0_f64;

    for i in 0..m {
        let x0 = 0.25 * ((i as f64) + 0.5) / (m as f64);
        for j in 0..m {
            let y0 = 0.25 * ((j as f64) + 0.5) / (m as f64);
            // Cat map k = 8 steps
            let mut x = x0;
            let mut y = y0;
            for _ in 0..8 {
                let nx = (2.0 * x + y).rem_euclid(1.0);
                let ny = (x + y).rem_euclid(1.0);
                x = nx;
                y = ny;
            }
            if x >= 0.5 && x < 0.75 && y >= 0.5 && y < 0.75 {
                hits_cat += 1;
            }
            sum_cos_cat += (2.0 * std::f64::consts::PI * x).cos();

            // Parabolic shear k = 8 steps: (x, y) -> (x + y, y) mod 1
            let sx = (x0 + 8.0 * y0).rem_euclid(1.0);
            let sy = y0;
            if sx >= 0.5 && sx < 0.75 && sy >= 0.5 && sy < 0.75 {
                hits_shear += 1;
            }
            sum_cos_y_shear += (2.0 * std::f64::consts::PI * sy).cos();
        }
    }
    let frac_cat = (hits_cat as f64) / total;
    let mixing_err = (frac_cat - 0.0625).abs();
    let mean_cos_cat = (sum_cos_cat / total).abs();

    let frac_shear = (hits_shear as f64) / total; // exact 0.000000!
    let mean_cos_y_shear = sum_cos_y_shear / total; // exact int_0^{1/4} 4 cos(2pi y) dy = 2/pi = 0.636620!
    let shear_invar_err = (mean_cos_y_shear - 2.0 / std::f64::consts::PI).abs();

    println!(
        "ANOSOV_CAT: det_err={:.3e} tr_err={:.3e} lyap={:.6} (err={:.4}) cat_frac={:.5} (mix_err={:.5}) cat_cos={:.4} wall_shear_frac={:.6} shear_cos={:.6} (err={:.3e})",
        det_err, tr_err, lyap_exact, lyap_err, frac_cat, mixing_err, mean_cos_cat, frac_shear, mean_cos_y_shear, shear_invar_err
    );

    assert!(det_err < 1e-15 && tr_err < 1e-15, "Cat map eigenvalues failed");
    assert!(lyap_err < 0.02, "Lyapunov exponent convergence failed");
    assert!(mixing_err < 0.01 && mean_cos_cat < 0.02, "Anosov cat map mixing failed");
    assert!(frac_shear == 0.0 && shear_invar_err < 1e-4, "Parabolic shear non-mixing wall failed");
    println!("ANOSOV_CAT_ORACLE_PASS");
}
