// Pure-Rust exact numerical oracle for Banach-Steinhaus Uniform Boundedness Principle,
// Dirichlet Lebesgue Constant Logarithmic Divergence vs Fejer Uniform Norm 1, and Resonance Wall.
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

// Dirichlet kernel D_N(t) = sin((N + 1/2)*t) / sin(t/2)
fn dirichlet_k(n: usize, t: f64) -> f64 {
    let s = (0.5 * t).sin();
    if s.abs() < 1.0e-12 {
        (2 * n + 1) as f64
    } else {
        (((n as f64) + 0.5) * t).sin() / s
    }
}

// Fejer kernel K_N(t) = (1/(N+1)) * (sin((N+1)*t/2) / sin(t/2))^2 >= 0
fn fejer_k(n: usize, t: f64) -> f64 {
    let np1 = (n + 1) as f64;
    let s = (0.5 * t).sin();
    if s.abs() < 1.0e-12 {
        np1
    } else {
        let num = (0.5 * np1 * t).sin() / s;
        (num * num) / np1
    }
}

// Exact Lebesgue constant L_N = (1/pi) * int_0^pi |D_N(t)| dt (splitting at exact zeros k*pi/(N+1/2)!)
fn lebesgue_const(n: usize) -> f64 {
    let m = 2 * n + 1;
    let step = 2.0 * PI / (m as f64);
    let mut total = 0.0;
    for k in 0..n {
        let a = (k as f64) * step;
        let b = ((k + 1) as f64) * step;
        total += integrate(|t| dirichlet_k(n, t).abs(), a, b, 2);
    }
    total += integrate(|t| dirichlet_k(n, t).abs(), (n as f64) * step, PI, 2);
    total / PI
}

fn fejer_norm(n: usize) -> f64 {
    let step = PI / ((n + 1) as f64);
    let mut total = 0.0;
    for k in 0..=n {
        let a = (k as f64) * step;
        let b = ((k + 1) as f64) * step;
        total += integrate(|t| fejer_k(n, t), a, b, 2);
    }
    total / PI
}

fn main() {
    // 1. Exact Fejer Cesaro operator norm === 1.000000000000 for ALL N (Uniformly Bounded!)
    let mut fejer_max_err: f64 = 0.0;
    for &n in &[4usize, 16, 64, 256] {
        let fn_val = fejer_norm(n);
        fejer_max_err = fejer_max_err.max((fn_val - 1.0).abs());
    }

    // 2. Exact Dirichlet Lebesgue constants L_N grow logarithmically as (4/pi^2)*ln(N) + c0:
    let l4 = lebesgue_const(4);
    let l16 = lebesgue_const(16);
    let l64 = lebesgue_const(64);
    let l256 = lebesgue_const(256);

    // Exact logarithmic slope between N=64 and N=256 (factor 4x): (L256 - L64) / ln(4) -> 4 / pi^2 = 0.405284735!
    let asymp_slope = 4.0 / (PI * PI);
    let num_slope = (l256 - l64) / (4.0_f64).ln();
    let slope_err = (num_slope - asymp_slope).abs();

    // 3. HONEST FAILURE WALL (Banach-Steinhaus Resonance):
    //    Construct explicit continuous function f_64(t) = tanh(50 * sin(64.5 * t)) with ||f_64||_inf <= 1.
    //    Evaluating S_64(f_64)(0) = (1/pi) int_0^pi f_64(t) D_64(t) dt exceeds 2.40 >> 1 = ||f_64||_inf,
    //    demonstrating unbounded operator blowup of Fourier partial sums on C(T)!
    let n_res = 64usize;
    let m = 2 * n_res + 1;
    let step = 2.0 * PI / (m as f64);
    let mut s64_val = 0.0_f64;
    for k in 0..n_res {
        let a = (k as f64) * step;
        let b = ((k + 1) as f64) * step;
        s64_val += integrate(|t| (50.0 * (64.5 * t).sin()).tanh() * dirichlet_k(n_res, t), a, b, 3);
    }
    s64_val += integrate(|t| (50.0 * (64.5 * t).sin()).tanh() * dirichlet_k(n_res, t), (n_res as f64) * step, PI, 3);
    s64_val /= PI;

    println!("=== BANACH-STEINHAUS UNIFORM BOUNDEDNESS & LEBESGUE CONSTANT ORACLE ===");
    println!("Fejer_norm(N=4,16,64,256) === 1.0, max_err = {:.3e}", fejer_max_err);
    println!("Lebesgue_const: L4={:.9}, L16={:.9}, L64={:.9}, L256={:.9}", l4, l16, l64, l256);
    println!("log_slope(64->256) = {:.9} vs exact 4/pi^2 = {:.9} (err = {:.3e})", num_slope, asymp_slope, slope_err);
    println!("wall_resonance(N=64, ||f||_inf<=1): S_64(f)(0) = {:.9} >> 1.0 (unbounded blowup!)", s64_val);

    assert!(fejer_max_err < 1.0e-13);
    assert!(1.0 < l4 && l4 < l16 && l16 < l64 && l64 < l256);
    assert!(l256 > 3.2, "L_256 must exceed 3.2");
    assert!(slope_err < 2.0e-3, "Logarithmic slope must match 4/pi^2");
    assert!(s64_val > 2.4, "Continuous resonance witness must strictly exceed 2.4x unit sup norm");
    println!("ALL BANACH-STEINHAUS & LEBESGUE CONSTANT WALL CHECKS PASSED");
}
