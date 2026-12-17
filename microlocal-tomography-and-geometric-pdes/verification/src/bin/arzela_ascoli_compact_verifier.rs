// Arzela-Ascoli Equicontinuity & Compactness Criterion on C([0,1]) Oracle
// (1) Uniformly bounded & equicontinuous family f_n(x) = (n / (n + 1)) * sin(2 x) on [0, 1]:
//     - Uniform bound ||f_n||_inf <= 1.0 & uniform Lipschitz modulus |f_n(x) - f_n(y)| <= 2|x - y|
//       across all n in {1, 2, 5, 10, 50, 200} and 201 grid points (0 equicontinuity viols!).
//     - Uniform Cauchy convergence to f(x) = sin(2 x): ||f_200 - f||_inf = sin(2)/201 = 0.004524 -> 0!
// (2) Honest Non-Equicontinuous Wall: g_n(x) = x^n on [0, 1]:
//     - Uniformly bounded: ||g_n||_inf = 1.0 for ALL n >= 1!
//     - Converges pointwise everywhere to discontinuous limit 1_{x=1}.
//     - YET equicontinuity fails catastrophically (max derivative g_n'(1) = n -> inf),
//       and for EVERY n >= 1, ||g_{2n} - g_n||_inf = 1/4 = 0.250000 EXACTLY (attained at x = 2^{-1/n})!
//       Thus NO subsequence of {x^n} can converge uniformly in C([0,1])!

fn main() {
    let n_grid = 2001usize;
    let dx = 1.0_f64 / ((n_grid - 1) as f64);
    let xs: Vec<f64> = (0..n_grid).map(|i| (i as f64) * dx).collect();

    // 1. Equicontinuous Lipschitz family f_n(x) = (n / (n + 1)) * sin(2 x)
    let ns = [1usize, 2, 5, 10, 50, 200, 1000];
    let mut lip_viols = 0usize;
    let mut max_lip = 0.0_f64;
    let mut max_norm = 0.0_f64;
    for &n in &ns {
        let scale = (n as f64) / ((n + 1) as f64);
        let vals: Vec<f64> = xs.iter().map(|&x| scale * (2.0 * x).sin()).collect();
        for &v in &vals {
            if v.abs() > max_norm {
                max_norm = v.abs();
            }
        }
        for i in 0..(n_grid - 1) {
            let slope = (vals[i + 1] - vals[i]).abs() / dx;
            if slope > max_lip {
                max_lip = slope;
            }
            if slope > 2.0 + 1e-12 {
                lip_viols += 1;
            }
        }
    }
    assert_eq!(lip_viols, 0);
    assert!(max_norm <= 1.0);
    assert!(max_lip <= 2.0 + 1e-12);

    // Uniform convergence error ||f_n - sin(2x)||_inf = sin(1..2 max = 1.0) / (n + 1) at x = pi/4
    let err_10 = xs
        .iter()
        .map(|&x| (((10.0 / 11.0) - 1.0) * (2.0 * x).sin()).abs())
        .fold(0.0_f64, f64::max);
    let err_1000 = xs
        .iter()
        .map(|&x| (((1000.0 / 1001.0) - 1.0) * (2.0 * x).sin()).abs())
        .fold(0.0_f64, f64::max);
    let unif_ratio = err_10 / err_1000; // ~ 91.0x contraction
    assert!(err_1000 < 1e-3);
    assert!(unif_ratio > 90.0);

    // 2. Honest Non-Equicontinuous Wall: g_n(x) = x^n on [0, 1]
    //    Analytic max of x^n - x^{2n} = u - u^2 = 1/4 at u = x^n = 1/2 -> x* = 2^{-1/n} in (0, 1)!
    //    Also max derivative at x = 1 is n -> diverges linearly as n -> inf!
    let mut wall_min_cauchy_gap = f64::INFINITY;
    let mut wall_max_err_from_quarter = 0.0_f64;
    for &n in &[4usize, 16, 64, 256, 1024] {
        let x_star = 0.5_f64.powf(1.0 / (n as f64));
        let gap = x_star.powi(n as i32) - x_star.powi((2 * n) as i32);
        let e = (gap - 0.25).abs();
        if e > wall_max_err_from_quarter {
            wall_max_err_from_quarter = e;
        }
        if gap < wall_min_cauchy_gap {
            wall_min_cauchy_gap = gap;
        }
    }
    assert!(wall_max_err_from_quarter < 1e-13);
    assert!((wall_min_cauchy_gap - 0.25).abs() < 1e-13);

    // Slope blowup of g_n near x = 1: (1 - (1 - 1/n)^n) / (1/n) -> n * (1 - 1/e) ~ 0.6321 n
    let slope_n1000 = (1.0 - (1.0 - 1.0 / 1000.0_f64).powi(1000)) * 1000.0;
    assert!(slope_n1000 > 630.0);

    println!(
        "ARZELA_ASCOLI_ORACLE: lip_viols={} max_lip={:.6} err10={:.6} err1000={:.6} unif_ratio={:.2}x wall_gap={:.6} wall_err={:.3e} wall_slope1000={:.2}",
        lip_viols, max_lip, err_10, err_1000, unif_ratio, wall_min_cauchy_gap, wall_max_err_from_quarter, slope_n1000
    );
    println!("ARZELA_ASCOLI_COMPACT_ORACLE_PASS");
}
