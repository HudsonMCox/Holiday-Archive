use std::f64::consts::PI;

fn main() {
    // 1. 2D Riesz transforms & Calderon-Zygmund L^2 isometry on periodic 16x16 Fourier grid
    // For any zero-mean smooth field u_hat(k1, k2):
    // ||R_1 f||_2^2 + ||R_2 f||_2^2 = ||f||_2^2, and ||d11 u||_2^2 + 2||d12 u||_2^2 + ||d22 u||_2^2 = ||Delta u||_2^2
    let n = 16usize;
    let mut f_l2 = 0.0_f64;
    let mut r1_l2 = 0.0_f64;
    let mut r2_l2 = 0.0_f64;
    let mut curl_diff = 0.0_f64;
    let mut lap_l2 = 0.0_f64;
    let mut hess_l2 = 0.0_f64;

    for i1 in 0..n {
        let k1 = if i1 <= n / 2 { i1 as f64 } else { (i1 as f64) - (n as f64) };
        for i2 in 0..n {
            let k2 = if i2 <= n / 2 { i2 as f64 } else { (i2 as f64) - (n as f64) };
            let k2_norm = k1 * k1 + k2 * k2;
            if k2_norm == 0.0 { continue; }
            let k_abs = k2_norm.sqrt();
            // Deterministic smooth spectrum
            let u_hat = 1.0 / (1.0 + 0.3 * k2_norm) * ((0.7 * k1 - 0.5 * k2).cos() + 0.4);
            let f_hat = -k2_norm * u_hat; // Delta u
            let r1_hat = (k1 / k_abs) * f_hat;
            let r2_hat = (k2 / k_abs) * f_hat;
            f_l2 += f_hat * f_hat;
            r1_l2 += r1_hat * r1_hat;
            r2_l2 += r2_hat * r2_hat;
            // Compatibility: k2 * R1(f) - k1 * R2(f) = 0
            curl_diff += (k2 * r1_hat - k1 * r2_hat).powi(2);
            // Calderon-Zygmund Hessian L^2 isometry
            let d11 = -k1 * k1 * u_hat;
            let d12 = -k1 * k2 * u_hat;
            let d22 = -k2 * k2 * u_hat;
            lap_l2 += f_hat * f_hat;
            hess_l2 += d11 * d11 + 2.0 * d12 * d12 + d22 * d22;
        }
    }
    let riesz_iso_err = ((r1_l2 + r2_l2) - f_l2).abs() / f_l2;
    let hess_iso_err = (hess_l2 - lap_l2).abs() / lap_l2;
    let curl_err = curl_diff.sqrt();

    // 2. Exact 1D dyadic Calderon-Zygmund decomposition on [0, 1) at height lambda = 2.0
    // Non-negative piecewise constant function on 64 dyadic cells of width 1/64
    let m = 64usize;
    let mut vals = vec![0.5_f64; m];
    for i in 0..8 { vals[i] = 6.0; } // average on [0, 1/8) is 6.0 > 2.0 -> bad cube Q_0 of width 1/8
    for i in 32..36 { vals[i] = 4.0; } // average on [1/2, 9/16) is 4.0 > 2.0 -> bad cube Q_1 of width 1/16
    vals[32] = 5.0;
    vals[33] = 3.0;
    let lam = 2.0_f64;
    let l1_norm: f64 = vals.iter().sum::<f64>() / (m as f64);

    // Recursive dyadic stopping-time CZ decomposition
    let mut good = vals.clone();
    let mut bad_meas = 0.0_f64;
    let mut max_bad_mean = 0.0_f64;
    fn cz_split(l: usize, r: usize, vals: &[f64], good: &mut [f64], lam: f64, bad_meas: &mut f64, max_bad_mean: &mut f64) {
        let len = r - l;
        let avg: f64 = vals[l..r].iter().sum::<f64>() / (len as f64);
        if avg > lam {
            *bad_meas += (len as f64) / (vals.len() as f64);
            let mut b_sum = 0.0;
            for i in l..r {
                good[i] = avg;
                b_sum += vals[i] - avg;
            }
            *max_bad_mean = max_bad_mean.max(b_sum.abs() / (len as f64));
        } else if len > 1 {
            let mid = (l + r) / 2;
            cz_split(l, mid, vals, good, lam, bad_meas, max_bad_mean);
            cz_split(mid, r, vals, good, lam, bad_meas, max_bad_mean);
        }
    }
    cz_split(0, m, &vals, &mut good, lam, &mut bad_meas, &mut max_bad_mean);
    // Note: top-level cube average is (8*6 + 4*4 + 52*0.5)/64 = (48+16+26)/64 = 90/64 = 1.40625 <= 2.0!
    // Wait: on [0,1/4) avg is (8*6+8*0.5)/16 = 52/16 = 3.25 > 2.0 -> stops at [0,1/4) with avg 3.25 <= 2*lam = 4.0!
    let good_linf = good.iter().cloned().fold(0.0_f64, f64::max);
    let weak_l1_ratio = bad_meas / (l1_norm / lam);

    // 3. Honest Failure Wall: L^1 -> L^1 unboundedness of Calderon-Zygmund Hilbert/Riesz kernel
    // Poisson kernel f_eps(x) = (1/pi) * eps / (x^2 + eps^2) has ||f_eps||_1 = 1 for all eps > 0,
    // while ||H f_eps||_{L^1([-1, 1])} = (1/pi) * ln(1 + 1/eps^2) -> infinity as eps -> 0!
    let l1_hf = |eps: f64| -> f64 { (1.0 / PI) * (1.0 + 1.0 / (eps * eps)).ln() };
    let wall_e1 = l1_hf(1e-1);
    let wall_e3 = l1_hf(1e-3);
    let wall_e6 = l1_hf(1e-6);

    println!(
        "CALDERON_ZYGMUND_ORACLE: riesz_iso_err={:.3e} hess_iso_err={:.3e} curl_err={:.3e} good_linf={:.4} bad_mean_err={:.3e} weak_ratio={:.4} wall_l1=[{:.4},{:.4},{:.4}]",
        riesz_iso_err, hess_iso_err, curl_err, good_linf, max_bad_mean, weak_l1_ratio, wall_e1, wall_e3, wall_e6
    );

    assert!(riesz_iso_err < 1e-14);
    assert!(hess_iso_err < 1e-14);
    assert!(curl_err < 1e-13);
    assert!(good_linf <= 2.0 * lam + 1e-12);
    assert!(max_bad_mean < 1e-14);
    assert!(weak_l1_ratio <= 1.0 + 1e-12);
    assert!(wall_e1 > 1.4 && wall_e3 > 4.3 && wall_e6 > 8.7);
    println!("CALDERON_ZYGMUND_SINGULAR_ORACLE_PASS");
}
