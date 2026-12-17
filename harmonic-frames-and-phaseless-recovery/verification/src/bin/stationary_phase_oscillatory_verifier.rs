// Pure-Rust exact numerical oracle for Wave-21 Batch 1 Suite 1:
// Riemann-Lebesgue Oscillatory Decay, Kelvin Stationary Phase & Degenerate Cubic Airy Wall
// Zero external crates; deterministic IEEE-754 f64 arithmetic.

use std::f64::consts::PI;

fn osc_integral(lam: f64, phase: impl Fn(f64) -> f64, a: f64, b: f64, n: usize) -> (f64, f64) {
    // Composite midpoint quadrature on [a, b]
    let h = (b - a) / (n as f64);
    let mut re = 0.0_f64;
    let mut im = 0.0_f64;
    for k in 0..n {
        let x = a + ((k as f64) + 0.5) * h;
        let ph = lam * phase(x);
        re += ph.cos();
        im += ph.sin();
    }
    (re * h, im * h)
}

fn main() {
    let lam = 400.0_f64;

    // 1. Non-stationary linear phase phi(x) = x on [0, 1]:
    // Exact |int_0^1 e^{i lam x} dx| = |e^{i lam} - 1| / lam <= 2 / lam = 0.005 (O(lam^{-1})!)
    let (re_lin, im_lin) = osc_integral(lam, |x| x, 0.0, 1.0, 20000);
    let mag_lin = (re_lin * re_lin + im_lin * im_lin).sqrt();
    let exact_re_lin = lam.sin() / lam;
    let exact_im_lin = (1.0 - lam.cos()) / lam;
    let exact_mag_lin = (exact_re_lin * exact_re_lin + exact_im_lin * exact_im_lin).sqrt();
    let lin_err = (mag_lin - exact_mag_lin).abs();
    let lin_ub = 2.0 / lam; // 0.005

    // 2. Non-degenerate quadratic stationary phase phi(x) = x^2 on [-1, 1] (critical point x = 0, phi''(0) = 2):
    // Kelvin asymptotic: |int_{-1}^1 e^{i lam x^2} dx| ~ sqrt(pi / lam) = sqrt(pi) / 20 = 0.0886227
    let (re_q, im_q) = osc_integral(lam, |x| x * x, -1.0, 1.0, 40000);
    let mag_quad = (re_q * re_q + im_q * im_q).sqrt();
    let kelvin_asym = (PI / lam).sqrt(); // 0.0886226925
    let kelvin_rel_err = (mag_quad - kelvin_asym).abs() / kelvin_asym;

    // 3. Honest Failure Wall: Degenerate cubic Airy critical point phi(x) = x^3 on [-1, 1] (phi'(0)=phi''(0)=0)!
    // Decay slows to O(lam^{-1/3}): exact asymptotic 2 * Gamma(4/3) * cos(pi/6) * lam^{-1/3} = 1.54666 * lam^{-1/3}
    // At lam = 400: lam^{-1/3} = 0.13572 => |I_cubic| ~ 0.2099 >> 0.0886 (quad) >> 0.005 (non-stationary bound)!
    let (re_c, im_c) = osc_integral(lam, |x| x * x * x, -1.0, 1.0, 40000);
    let mag_cubic = (re_c * re_c + im_c * im_c).sqrt();
    let cubic_vs_quad = mag_cubic / mag_quad;   // > 2.3x larger than quadratic!
    let cubic_vs_lin_ub = mag_cubic / lin_ub;   // > 40x larger than non-stationary O(1/lam) bound!

    println!("mag_lin          = {:.12} (err = {:.3e}, ub = {:.6})", mag_lin, lin_err, lin_ub);
    println!("mag_quad         = {:.12} (kelvin = {:.12}, rel_err = {:.3e})", mag_quad, kelvin_asym, kelvin_rel_err);
    println!("wall_mag_cubic   = {:.12}", mag_cubic);
    println!("wall_cubic_quad  = {:.6}", cubic_vs_quad);
    println!("wall_cubic_linub = {:.6}", cubic_vs_lin_ub);

    assert!(lin_err < 1e-6 && mag_lin <= lin_ub + 1e-9, "Riemann-Lebesgue linear bound failed");
    assert!(kelvin_rel_err < 0.02, "Kelvin stationary phase asymptotic mismatch");
    assert!(mag_cubic > 0.20 && cubic_vs_quad > 2.2 && cubic_vs_lin_ub > 40.0, "Wall: degenerate cubic phase failed");
    println!("PASS: stationary_phase_oscillatory_oracle");
}
