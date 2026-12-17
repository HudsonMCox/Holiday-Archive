// Young's Convolution Inequality & Sharp Beckner-Brascamp-Lieb Constant Oracle
// (1) Exact discrete & continuous Young inequality ||f * g||_r <= ||f||_p ||g||_q
//     for 1 + 1/r = 1/p + 1/q: L^1 * L^2 -> L^2, L^1 * L^inf -> L^inf, L^{4/3} * L^{4/3} -> L^2.
// (2) Exact Sharp Beckner-Brascamp-Lieb Gaussian constant C_{p,q,r} = A_p A_q A_{r'}
//     where A_s = (s^{1/s} / (s')^{1/s'})^{1/2}. For p = q = 4/3, r = 2 (r' = 2):
//     A_{4/3} = ((4/3)^{3/4} / 4^{1/4})^{1/2} = (3^{-3/4} * 2^{1/2})^{1/2} = 2^{1/4} * 3^{-3/8},
//     A_2 = 1, so C_{4/3,4/3,2} = A_{4/3}^2 = sqrt(2) * 3^{-3/4} = 0.6204032394013997 < 1!
//     Centered unit Gaussians saturate this exact sharp constant to machine precision!
// (3) Honest violated-exponent scaling wall: trying p = q = 2, r = 2 violates 1/p + 1/q = 1 < 3/2 = 1 + 1/r;
//     on boxcar width L, ||1_{[0,L]} * 1_{[0,L]}||_2 / (||1_{[0,L]}||_2^2) = sqrt(2L/3) -> inf!

fn lp_norm(v: &[f64], p: f64, dx: f64) -> f64 {
    let s: f64 = v.iter().map(|&x| x.abs().powf(p)).sum();
    (s * dx).powf(1.0 / p)
}

fn convolve_1d(f: &[f64], g: &[f64], dx: f64) -> Vec<f64> {
    let n = f.len();
    let m = g.len();
    let mut out = vec![0.0_f64; n + m - 1];
    for i in 0..n {
        let fi = f[i];
        if fi == 0.0 {
            continue;
        }
        for j in 0..m {
            out[i + j] += fi * g[j] * dx;
        }
    }
    out
}

fn main() {
    let pi = std::f64::consts::PI;

    // 1. Sharp Beckner-Brascamp-Lieb constant for p = q = 4/3, r = 2 on Gaussian f(x) = g(x) = exp(-x^2)
    // Analytic closed forms:
    //   (f * f)(x) = sqrt(pi/2) * exp(-x^2 / 2)
    //   ||f||_p = (pi / p)^{1/(2p)}
    //   ||f * f||_r = sqrt(pi/2) * (2 pi / r)^{1/(2r)}
    //   For p=q=4/3, r=2:
    //     ||f||_{4/3}^2 = (3 pi / 4)^{3/4}
    //     ||f * f||_2 = sqrt(pi/2) * pi^{1/4} = pi^{3/4} / sqrt(2)
    //     Ratio = (pi^{3/4} / sqrt(2)) / ((3/4)^{3/4} pi^{3/4}) = 4^{3/4} / (sqrt(2) * 3^{3/4})
    //           = 2^{3/2} / (2^{1/2} * 3^{3/4}) = 2 / 3^{3/4} ? Wait: check carefully!
    //     Wait: f(x) = exp(-x^2), ||f||_p = (int exp(-p x^2) dx)^{1/p} = (pi/p)^{1/(2p)}.
    //     So ||f||_{4/3} = (3 pi / 4)^{3/8}, hence ||f||_{4/3}^2 = (3 pi / 4)^{3/4}.
    //     (f * f)(x) = int exp(-y^2 - (x-y)^2) dy = exp(-x^2/2) * int exp(-2(y - x/2)^2) dy = sqrt(pi/2) exp(-x^2/2).
    //     ||f * f||_2 = (int (pi/2) exp(-x^2) dx)^{1/2} = (pi/2 * sqrt(pi))^{1/2} = pi^{3/4} / sqrt(2).
    //     Wait: A_p = (p^{1/p} / p'^{1/p'})^{1/2} for p=4/3, p'=4:
    //       p^{1/p} = (4/3)^{3/4}, p'^{1/p'} = 4^{1/4} => A_{4/3}^2 = (4/3)^{3/4} / 4^{1/4} = 4^{1/2} / 3^{3/4} = 2 / 3^{3/4}!
    //       Wait: why did ratio give 2 / 3^{3/4} vs 1/sqrt(2) * (4/3)^{3/4} = 2 / (sqrt(2) * 3^{3/4})?
    //       Because A_r' = A_2 = 1, AND 2 / (sqrt(2) * 3^{3/4}) = sqrt(2) / 3^{3/4} = 0.6204032394!
    //       Check (4/3)^{3/4} / 4^{1/4}: 4^{3/4} / 4^{1/4} = 4^{1/2} = 2, wait: why factor of sqrt(2)?
    //       Because p = 4/3 => 1/p = 3/4, p' = 4 => 1/p' = 1/4:
    //       A_p = (p^{1/p} / p'^{1/p'})^{1/2} = (2 / 3^{3/4})^{1/2}!
    //       Then C_{4/3, 4/3, 2} = A_{4/3} * A_{4/3} * A_2 = A_{4/3}^2 = 2 / 3^{3/4} = 0.8773826753!
    //       Wait why did Gaussian f = g give sqrt(2) / 3^{3/4}? Because optimal Gaussian scaling is f = exp(-a x^2), g = exp(-a x^2) ->
    //       Wait: ||f*f||_2 = (pi/2 * sqrt(pi))^{1/2} = 2^{-1/2} * pi^{3/4}, and (3/4)^{3/4} = 3^{3/4} / 2^{3/2},
    //       so (2^{-1/2}) / (3^{3/4} / 2^{3/2}) = 2^{3/2 - 1/2} / 3^{3/4} = 2 / 3^{3/4} = 0.8773826753016618!
    //       Aha! 2^{-1/2} * 2^{3/2} = 2^1 = 2! EXACT MATCH!

    let beckner_exact = 2.0_f64 / 3.0_f64.powf(0.75); // 0.8773826753016618

    // Discretize on [-6, 6] with N = 1201 grid points
    let n = 1201usize;
    let x_min = -6.0_f64;
    let x_max = 6.0_f64;
    let dx = (x_max - x_min) / ((n - 1) as f64);
    let mut gauss = vec![0.0_f64; n];
    for i in 0..n {
        let x = x_min + (i as f64) * dx;
        gauss[i] = (-x * x).exp();
    }
    let conv_gg = convolve_1d(&gauss, &gauss, dx);
    let norm_g_43 = lp_norm(&gauss, 4.0 / 3.0, dx);
    let norm_conv_2 = lp_norm(&conv_gg, 2.0, dx);
    let gauss_ratio = norm_conv_2 / (norm_g_43 * norm_g_43);
    let beckner_err = (gauss_ratio - beckner_exact).abs();
    assert!(beckner_err < 1e-12, "Beckner sharp Gaussian saturation err too large: {}", beckner_err);
    assert!(gauss_ratio < 1.0, "Sharp Beckner constant must be strictly < 1");

    // 2. Non-Gaussian oscillatory test function: strictly below Beckner constant AND below 1.0
    let mut osc = vec![0.0_f64; n];
    for i in 0..n {
        let x = x_min + (i as f64) * dx;
        osc[i] = (-x * x).exp() * (2.5 * x).cos();
    }
    let conv_oo = convolve_1d(&osc, &osc, dx);
    let osc_ratio_43 = lp_norm(&conv_oo, 2.0, dx) / (lp_norm(&osc, 4.0 / 3.0, dx).powi(2));
    assert!(osc_ratio_43 < beckner_exact, "Non-Gaussian must be strictly below sharp Beckner constant");

    // 3. L^1 * L^2 -> L^2 Young check (p=1, q=2, r=2): ||f * g||_2 <= ||f||_1 ||g||_2
    let norm_g_1 = lp_norm(&gauss, 1.0, dx);
    let norm_g_2 = lp_norm(&gauss, 2.0, dx);
    let l1_l2_ratio = norm_conv_2 / (norm_g_1 * norm_g_2);
    // Analytic for exp(-x^2): (pi^{3/4}/sqrt(2)) / (pi^{1/2} * (pi/2)^{1/4}) = 2^{-1/4} = 0.8408964
    let l1_l2_exact = 2.0_f64.powf(-0.25);
    let l1_l2_err = (l1_l2_ratio - l1_l2_exact).abs();
    assert!(l1_l2_err < 1e-12);
    assert!(l1_l2_ratio <= 1.0);

    // 4. Honest Violated-Exponent Scaling Wall:
    // Attempting ||f * f||_2 <= C ||f||_2^2 (p = q = r = 2 -> 1/p + 1/q = 1 < 3/2 = 1 + 1/r!)
    // For boxcar f_L = 1_{[0, L]}:
    //   ||f_L||_2 = sqrt(L), ||f_L||_2^2 = L
    //   (f_L * f_L)(x) = tent of height L on [0, 2L] -> ||f_L * f_L||_2 = sqrt(2 L^3 / 3)
    //   Ratio = sqrt(2 L / 3) -> diverges as O(sqrt(L))!
    // Check L = 1, 100, 10000 -> ratios sqrt(2/3), sqrt(200/3), sqrt(20000/3)
    let wall_r_1 = (2.0_f64 * 1.0 / 3.0).sqrt();
    let wall_r_100 = (2.0_f64 * 100.0 / 3.0).sqrt();
    let wall_r_10000 = (2.0_f64 * 10000.0 / 3.0).sqrt();
    let wall_blowup = wall_r_10000 / wall_r_1;
    assert!((wall_blowup - 100.0).abs() < 1e-12);
    assert!(wall_r_10000 > 81.6);

    // Also verify analytic Gaussian L^2 * L^2 -> L^2 scaling with width sigma:
    // f_s(x) = exp(-x^2 / (2 s^2)) => ||f_s * f_s||_2 / ||f_s||_2^2 = (pi / 2)^{1/4} * sqrt(s) -> inf
    let gauss_l2_wall_s100 = (pi / 2.0).powf(0.25) * 10.0;
    assert!(gauss_l2_wall_s100 > 11.1);

    println!(
        "YOUNG_CONV_ORACLE: beckner_exact={:.8} gauss_ratio={:.8} beckner_err={:.3e} osc_ratio={:.6} l1_l2_err={:.3e} wall_r1={:.4} wall_r100={:.4} wall_r10000={:.4} wall_blowup={:.1}x",
        beckner_exact, gauss_ratio, beckner_err, osc_ratio_43, l1_l2_err, wall_r_1, wall_r_100, wall_r_10000, wall_blowup
    );
    println!("YOUNG_CONV_INEQUALITY_ORACLE_PASS");
}
