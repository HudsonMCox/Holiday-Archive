// Pure-Rust exact numerical oracle for Helgason-Ludwig Radon Range Moment Conditions
// and Inconsistent Sinogram Violation Wall.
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
        for i in 0..16 {
            sum += gw[i] * f(mid + half * gx[i]);
        }
    }
    sum * (0.5 * h)
}

// Exact Radon projection of unit-mass Gaussian centered at (a, b) with sigma = 1:
// R[f](s, theta) = (1/sqrt(2*pi)) * exp(-0.5 * (s - mu(theta))^2), mu(theta) = a*cos(theta) + b*sin(theta)
fn radon_gauss(s: f64, theta: f64, a: f64, b: f64) -> f64 {
    let mu = a * theta.cos() + b * theta.sin();
    let d = s - mu;
    (-0.5 * d * d).exp() / (2.0 * PI).sqrt()
}

fn main() {
    let a = 0.3_f64;
    let b = -0.4_f64; // a^2 + b^2 = 0.25 exact!
    let n_th = 64usize;

    let mut m0 = vec![0.0_f64; n_th];
    let mut m1 = vec![0.0_f64; n_th];
    let mut m2 = vec![0.0_f64; n_th];
    let mut m0_err: f64 = 0.0;
    let mut m1_err: f64 = 0.0;
    let mut m2_err: f64 = 0.0;

    for it in 0..n_th {
        let th = 2.0 * PI * (it as f64) / (n_th as f64);
        let mu = a * th.cos() + b * th.sin();
        m0[it] = integrate(|s| radon_gauss(s, th, a, b), -10.0, 10.0, 20);
        m1[it] = integrate(|s| s * radon_gauss(s, th, a, b), -10.0, 10.0, 20);
        m2[it] = integrate(|s| s * s * radon_gauss(s, th, a, b), -10.0, 10.0, 20);

        m0_err = m0_err.max((m0[it] - 1.0).abs());
        m1_err = m1_err.max((m1[it] - mu).abs());
        m2_err = m2_err.max((m2[it] - (1.0 + mu * mu)).abs());
    }

    // Helgason-Ludwig angular Fourier harmonic check:
    // For consistent sinogram, m_k(theta) MUST have ZERO Fourier harmonics for |n| > k (and parity n = k mod 2)!
    let harmonic_amp = |vals: &[f64], n: usize| -> f64 {
        let mut c = 0.0;
        let mut s = 0.0;
        for (it, &v) in vals.iter().enumerate() {
            let ang = 2.0 * PI * (n as f64) * (it as f64) / (vals.len() as f64);
            c += v * ang.cos();
            s += v * ang.sin();
        }
        let scale = if n == 0 { 1.0 / (vals.len() as f64) } else { 2.0 / (vals.len() as f64) };
        ((c * scale).powi(2) + (s * scale).powi(2)).sqrt()
    };

    let mut forbidden_max: f64 = 0.0;
    for n in 1..=8 { forbidden_max = forbidden_max.max(harmonic_amp(&m0, n)); }
    for n in 2..=8 { forbidden_max = forbidden_max.max(harmonic_amp(&m1, n)); }
    for n in 3..=8 { forbidden_max = forbidden_max.max(harmonic_amp(&m2, n)); }

    // Also verify exact k=2 harmonic amplitudes:
    // m2(th) = (1 + (a^2+b^2)/2) + ((a^2-b^2)/2)*cos(2th) + (a*b)*sin(2th)
    //        = 1.125 - 0.035*cos(2th) - 0.12*sin(2th) => amp_2 = sqrt(0.035^2 + 0.12^2) = 0.125 exact (7-24-25 triple / 200)!
    let m2_h0 = harmonic_amp(&m2, 0);
    let m2_h2 = harmonic_amp(&m2, 2);
    let m2_h0_err = (m2_h0 - 1.125).abs();
    let m2_h2_err = (m2_h2 - 0.125).abs();

    // HONEST FAILURE WALL: Inconsistent sinogram g_bad(s, th) = (1 + 0.25*cos(3*th)) * R[f](s, th)
    // Injects forbidden n=3 angular harmonic directly into 0th moment m0(th) = 1 + 0.25*cos(3*th),
    // violating Helgason-Ludwig range conditions (amp_3(m0_bad) = 0.25 >> 0)!
    let mut m0_bad = vec![0.0_f64; n_th];
    for it in 0..n_th {
        let th = 2.0 * PI * (it as f64) / (n_th as f64);
        let gain = 1.0 + 0.25 * (3.0 * th).cos();
        m0_bad[it] = integrate(|s| gain * radon_gauss(s, th, a, b), -10.0, 10.0, 20);
    }
    let wall_m0_n3_amp = harmonic_amp(&m0_bad, 3);
    let wall_mass_drift = m0_bad.iter().map(|&v| (v - 1.0).abs()).fold(0.0_f64, f64::max);

    println!("=== HELGASON-LUDWIG RADON RANGE MOMENT ORACLE ===");
    println!("m0_err = {:.3e}, m1_err = {:.3e}, m2_err = {:.3e}", m0_err, m1_err, m2_err);
    println!("m2_h0 = {:.12} (exact 1.125, err={:.3e}), m2_h2 = {:.12} (exact 0.125, err={:.3e})",
             m2_h0, m2_h0_err, m2_h2, m2_h2_err);
    println!("max_forbidden_harmonic(|n|>k) = {:.3e}", forbidden_max);
    println!("wall_inconsistent_sinogram: m0_n3_amp = {:.12} (exact 0.25), max_mass_drift = {:.12}",
             wall_m0_n3_amp, wall_mass_drift);

    assert!(m0_err < 1.0e-14);
    assert!(m1_err < 1.0e-14);
    assert!(m2_err < 1.0e-14);
    assert!(m2_h0_err < 1.0e-14);
    assert!(m2_h2_err < 1.0e-14);
    assert!(forbidden_max < 1.0e-14);
    assert!((wall_m0_n3_amp - 0.25).abs() < 1.0e-14);
    assert!((wall_mass_drift - 0.25).abs() < 1.0e-14);
    println!("ALL HELGASON-LUDWIG RADON RANGE & WALL CHECKS PASSED");
}
