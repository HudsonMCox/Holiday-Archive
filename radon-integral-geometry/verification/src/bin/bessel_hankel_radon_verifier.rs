// Pure-Rust exact numerical oracle for 2D Radial Hankel-Bessel Transform, Gaussian Self-Duality,
// Hankel-Plancherel Energy Conservation, and Unweighted 1D Cosine Transform Failure Wall.
// Zero external crates, compiled with rustc -O.

use std::f64::consts::PI;

fn gl16() -> ([f64; 16], [f64; 16]) {
    let x = [
        -0.9894009349916499, -0.9445750230732326, -0.8656312023878318, -0.7554044083550030,
        -0.6178762444026438, -0.4580167776572274, -0.2816035507792589, -0.0950125098376374,
         0.0950125098376374,  0.2816035507792589,  0.4580167776572274,  0.6178762444026438,
         0.7554044083550030,  0.8656312023878318,  0.9445750230732326,  0.9894009349916499,
    ];
    let w = [
        0.0271524594117541, 0.0622535239386479, 0.0951585116824928, 0.1246289712555339,
        0.1495959888165767, 0.1691565193950025, 0.1826034150449236, 0.1894506104550685,
        0.1894506104550685, 0.1826034150449236, 0.1691565193950025, 0.1495959888165767,
        0.1246289712555339, 0.0951585116824928, 0.0622535239386479, 0.0271524594117541,
    ];
    (x, w)
}

fn integrate<F: Fn(f64) -> f64>(f: F, a: f64, b: f64, panels: usize) -> f64 {
    let (gx, gw) = gl16();
    let h = (b - a) / (panels as f64);
    let mut sum = 0.0;
    for p in 0..panels {
        let mid = a + ((p as f64) + 0.5) * h;
        let half = 0.5 * h;
        for i in 0..16 { sum += gw[i] * f(mid + half * gx[i]); }
    }
    sum * (0.5 * h)
}

// High-precision Bessel J0(x) via integral representation (1/pi) * int_0^pi cos(x * sin(theta)) d theta
fn bessel_j0(x: f64) -> f64 {
    (1.0 / PI) * integrate(|th| (x * th.sin()).cos(), 0.0, PI, 8)
}

// 2D radial Fourier-Hankel transform: H0[f](k) = 2*pi * int_0^R f(r) * J0(k*r) * r dr
fn hankel_2d<F: Fn(f64) -> f64>(f: F, k: f64) -> f64 {
    2.0 * PI * integrate(|r| f(r) * bessel_j0(k * r) * r, 0.0, 9.0, 18)
}

fn main() {
    // 1. Exact Gaussian radial self-duality: f(r) = exp(-r^2 / 2)  =>  H0[f](k) = 2*pi * exp(-k^2 / 2)!
    let f_gauss = |r: f64| (-0.5 * r * r).exp();
    let mut gauss_max_err: f64 = 0.0;
    for &k in &[0.0_f64, 0.5, 1.0, 1.5, 2.0, 3.0] {
        let h_num = hankel_2d(f_gauss, k);
        let h_exact = 2.0 * PI * (-0.5 * k * k).exp();
        gauss_max_err = gauss_max_err.max((h_num - h_exact).abs());
    }

    // 2. Exact Laguerre-Gaussian mode: f2(r) = (1 - r^2/2) * exp(-r^2/2) => H0[f2](k) = 2*pi * (k^2/2) * exp(-k^2/2)
    let f_lag = |r: f64| (1.0 - 0.5 * r * r) * (-0.5 * r * r).exp();
    let mut lag_max_err: f64 = 0.0;
    for &k in &[0.0_f64, 0.7, 1.4, 2.2] {
        let h_num = hankel_2d(f_lag, k);
        let h_exact = 2.0 * PI * (0.5 * k * k) * (-0.5 * k * k).exp();
        lag_max_err = lag_max_err.max((h_num - h_exact).abs());
    }

    // 3. Exact 2D Hankel-Plancherel energy identity:
    //    2*pi * int_0^inf |f(r)|^2 r dr == (1/(2*pi)) * int_0^inf |H0[f](k)|^2 k dk == pi (for exp(-r^2/2))!
    let e_space = 2.0 * PI * integrate(|r| f_gauss(r).powi(2) * r, 0.0, 9.0, 18);
    let e_freq = (1.0 / (2.0 * PI)) * integrate(|k| (2.0 * PI * (-0.5 * k * k).exp()).powi(2) * k, 0.0, 9.0, 18);
    let plancherel_err = (e_space - e_freq).abs().max((e_space - PI).abs());

    // 4. HONEST FAILURE WALL: Naive 1D cosine transform 2 * int_0^inf f(r) cos(k*r) dr drops the 2D radial Jacobian r dr!
    //    At k = 0: exact 2D Hankel value is 2*pi = 6.283185307, while 1D cosine gives sqrt(2*pi) = 2.506628275
    //    (relative error = 1 - 1/sqrt(2*pi) = 60.106%!)
    let h0_exact_0 = 2.0 * PI;
    let naive_1d_cos_0 = 2.0 * integrate(|r| f_gauss(r), 0.0, 9.0, 18);
    let wall_1d_rel_err = (h0_exact_0 - naive_1d_cos_0).abs() / h0_exact_0;

    println!("=== 2D HANKEL-BESSEL RADON TRANSFORM & 1D-JACOBIAN WALL ORACLE ===");
    println!("Gaussian self-duality max_err = {:.3e}", gauss_max_err);
    println!("Laguerre-Gaussian mode max_err = {:.3e}", lag_max_err);
    println!("Hankel-Plancherel: E_space={:.12}, E_freq={:.12}, exact_pi={:.12}, err={:.3e}",
             e_space, e_freq, PI, plancherel_err);
    println!("wall_1d_cosine(k=0): exact_2D={:.9}, naive_1D={:.9}, rel_err={:.3}%",
             h0_exact_0, naive_1d_cos_0, 100.0 * wall_1d_rel_err);

    assert!(gauss_max_err < 1.0e-13);
    assert!(lag_max_err < 1.0e-13);
    assert!(plancherel_err < 1.0e-13);
    assert!(wall_1d_rel_err > 0.60, "Naive 1D cosine transform must fail by >60% at k=0");
    println!("ALL HANKEL-BESSEL & 1D-JACOBIAN WALL CHECKS PASSED");
}
