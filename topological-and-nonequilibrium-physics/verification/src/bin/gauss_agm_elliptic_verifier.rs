// Pure-Rust (-O, zero external crates) exact numerical oracle for:
// Wave-6 #2: Gauss Arithmetic-Geometric Mean (AGM), Complete Elliptic Integral K(k) = pi/(2 AGM(1, k'))
// & Exact Large-Amplitude Nonlinear Pendulum Period vs Small-Angle Linearized Failure Wall!

use std::f64::consts::PI;

fn agm(mut a: f64, mut b: f64) -> (f64, usize) {
    let mut steps = 0usize;
    while (a - b).abs() > 1e-15 {
        let an = 0.5 * (a + b);
        let bn = (a * b).sqrt();
        a = an;
        b = bn;
        steps += 1;
    }
    (0.5 * (a + b), steps)
}

fn elliptic_k_quad(k: f64, n: usize) -> f64 {
    let dth = (0.5 * PI) / (n as f64);
    let mut s = 0.0;
    for i in 0..n {
        let th = (i as f64 + 0.5) * dth;
        let st = th.sin();
        s += dth / (1.0 - k * k * st * st).sqrt();
    }
    s
}

fn main() {
    println!("=== WAVE-6 #2 ORACLE: GAUSS AGM, ELLIPTIC INTEGRAL K(k) & NONLINEAR PENDULUM ===");

    // 1. Exact Gauss-Legendre AGM Identity K(k) = pi / (2 * AGM(1, sqrt(1 - k^2))) at theta_0 = 90 deg (k = sin(45 deg) = 1/sqrt(2)):
    let k90 = (0.25 * PI).sin();
    let kp90 = (1.0 - k90 * k90).sqrt();
    let (agm90, steps90) = agm(1.0, kp90);
    let k_agm90 = PI / (2.0 * agm90);
    let k_quad90 = elliptic_k_quad(k90, 8000);
    // Exact nonlinear pendulum period ratio T(theta_0) / T_linear = (2 / pi) * K(sin(theta_0 / 2)) = 1 / AGM(1, cos(theta_0 / 2))!
    let ratio90 = 1.0 / agm90;
    println!(
        "[1] Gauss AGM Elliptic Integral (theta0=90 deg, k=1/sqrt(2)): converged in {} steps! K_AGM={:.14} vs K_quad={:.14} (err={:.2e}) | T/T_lin={:.6} (+{:.2}% dilation!)",
        steps90, k_agm90, k_quad90, (k_agm90 - k_quad90).abs(), ratio90, 100.0 * (ratio90 - 1.0)
    );

    // 2. Extreme Large-Amplitude Pendulum (theta_0 = 170 deg -> cos(85 deg) = 0.087156):
    let k170 = (85.0 * PI / 180.0).sin();
    let kp170 = (85.0 * PI / 180.0).cos();
    let (agm170, steps170) = agm(1.0, kp170);
    let k_agm170 = PI / (2.0 * agm170);
    let k_quad170 = elliptic_k_quad(k170, 16000);
    let ratio170 = 1.0 / agm170;
    println!(
        "[2] Near-Separatrix Pendulum (theta0=170 deg): AGM steps={} | K_AGM={:.12} vs K_quad={:.12} (err={:.2e}) | T/T_lin={:.4}x (small-angle off by {:.1}%!)",
        steps170, k_agm170, k_quad170, (k_agm170 - k_quad170).abs(), ratio170, 100.0 * (1.0 - 1.0 / ratio170)
    );

    // 3. Honest Separatrix Homoclinic Wall (theta_0 -> 180 deg, k -> 1^- => K(k) ~ ln(4/k') -> +infty, infinite period!):
    let (agm_sep, _) = agm(1.0, 1e-6);
    println!(
        "[3] Honest Homoclinic Separatrix Wall (k'=1e-6 -> 0): T/T_lin={:.4}x (diverges logarithmically -> +infty at inverted equilibrium!)",
        1.0 / agm_sep
    );
}
