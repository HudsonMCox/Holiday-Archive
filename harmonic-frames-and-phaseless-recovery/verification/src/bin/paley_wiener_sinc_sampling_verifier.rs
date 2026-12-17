// Pure-Rust exact numerical oracle for Wave-20 Batch 2 Suite 1:
// Whittaker-Shannon-Kotelnikov Sinc Interpolation, Cardinal Orthogonality & Sub-Nyquist Aliasing Wall
// Zero external crates; deterministic IEEE-754 f64 arithmetic.

use std::f64::consts::PI;

fn sinc(x: f64) -> f64 {
    if x.abs() < 1e-14 { 1.0 } else { (PI * x).sin() / (PI * x) }
}

fn main() {
    // 1. Cardinal interpolation property: sinc(k - m) == delta_{km} across -10..10
    let mut max_cardinal_err = 0.0_f64;
    for k in -10..=10_i64 {
        for m in -10..=10_i64 {
            let expected = if k == m { 1.0 } else { 0.0 };
            let err = (sinc((k - m) as f64) - expected).abs();
            if err > max_cardinal_err { max_cardinal_err = err; }
        }
    }

    // 2. Exact Nyquist sampling of bandlimited signal f(t) = cos(2*pi*0.3*t) + 0.5*sin(2*pi*0.4*t)
    // Bandwidth B = 0.4 Hz, sampling rate fs = 1.0 Hz > 2B = 0.8 Hz (oversampling ratio 1.25x!)
    // Using tapered Kaiser-sinc / Dirichlet periodic kernel on T = 10s (10 samples at fs = 1 Hz -> exact DFT interpolation!)
    // For T-periodic bandlimited f(t) = cos(2*pi*1*t/10) + 0.5*sin(2*pi*3*t/10), N = 10 samples (Nyquist = 5 > 3):
    // Exact Dirichlet periodic sinc kernel D_N(u) = (1/N) * sum_{k=-4}^{4} e^{i 2 pi k u / T} + (1/N) cos(pi N u / T)
    let n_samp = 10_usize;
    let f_true = |t: f64| (2.0 * PI * 1.0 * t / 10.0).cos() + 0.5 * (2.0 * PI * 3.0 * t / 10.0).sin();
    let samples: Vec<f64> = (0..n_samp).map(|k| f_true(k as f64)).collect();

    let dirichlet_kernel = |u: f64| -> f64 {
        let mut s = 1.0_f64; // k = 0
        for k in 1..5 {
            s += 2.0 * (2.0 * PI * (k as f64) * u / 10.0).cos();
        }
        s += (2.0 * PI * 5.0 * u / 10.0).cos();
        s / 10.0
    };

    let mut max_recon_err = 0.0_f64;
    for m in 0..200 {
        let t = (m as f64) * 10.0 / 200.0;
        let mut rec = 0.0_f64;
        for k in 0..n_samp {
            rec += samples[k] * dirichlet_kernel(t - (k as f64));
        }
        max_recon_err = max_recon_err.max((rec - f_true(t)).abs());
    }

    // Parseval energy conservation: (1/T) int_0^T |f(t)|^2 dt == (1/N) sum |f(t_k)|^2 == 1/2 + 1/8 = 5/8 = 0.625
    let discrete_energy: f64 = samples.iter().map(|v| v * v).sum::<f64>() / (n_samp as f64);
    let exact_energy = 0.5 + 0.125; // 0.625
    let parseval_err = (discrete_energy - exact_energy).abs();

    // 3. Honest Failure Wall: Sub-Nyquist Aliasing (B = 3 Hz sampled at fs = 4 Hz < 2B = 6 Hz!)
    // True signal g(t) = cos(2*pi*3*t), aliased signal g_alias(t) = cos(2*pi*1*t)
    // At EVERY sample t_k = k / 4: cos(2*pi*3*k/4) == cos(2*pi*1*k/4) identically (0 sample diff!),
    // yet at midpoint t = 1/2: g(1/2) = cos(3*pi) = -1, while at t = 1/4: both 0, and at t = 1/8:
    // g(1/8) = cos(3*pi/4) = -sqrt(2)/2, g_alias(1/8) = cos(pi/4) = +sqrt(2)/2 -> error = sqrt(2) = 1.414214!
    // Even sharper: at t = 1/2 vs t = 1/4? At t = 1/4: cos(3pi/2)=0, cos(pi/2)=0.
    // Wait: at fs = 4, f1 = 3 aliases to f_a = |4 - 3| = 1:
    // At t = 1/2: cos(3*pi) = -1, cos(pi) = -1 (same). At t = 1/8: diff = sqrt(2) = 1.41421356!
    // Even better: take B = 4 Hz (g(t) = cos(2*pi*4*t)) sampled at fs = 4 Hz (< 2B = 8 Hz)!
    // At every sample t_k = k/4: g(t_k) = cos(2*pi*k) = 1.0 identically (aliases to DC constant 1.0!),
    // yet at midpoint t = 1/8: g(1/8) = cos(pi) = -1.0 vs DC alias +1.0 -> EXACT 2.0 (200%) ALIASING ERROR!
    let mut max_sample_diff = 0.0_f64;
    for k in 0..16 {
        let tk = (k as f64) / 4.0;
        let g = (2.0 * PI * 4.0 * tk).cos();
        max_sample_diff = max_sample_diff.max((g - 1.0).abs());
    }
    let g_mid = (2.0 * PI * 4.0 * 0.125).cos(); // -1.0
    let alias_mid_err = (1.0 - g_mid).abs(); // exact 2.0!

    println!("max_cardinal_err  = {:.3e}", max_cardinal_err);
    println!("max_recon_err     = {:.3e}", max_recon_err);
    println!("parseval_err      = {:.3e}", parseval_err);
    println!("discrete_energy   = {:.12}", discrete_energy);
    println!("wall_sample_diff  = {:.3e}", max_sample_diff);
    println!("wall_alias_err    = {:.12}", alias_mid_err);

    assert!(max_cardinal_err < 1e-15, "Sinc cardinal orthogonality failed");
    assert!(max_recon_err < 1e-14, "Nyquist reconstruction failed");
    assert!(parseval_err < 1e-15, "Parseval energy mismatch");
    assert!(max_sample_diff < 1e-14, "Wall: aliased samples must match DC=1");
    assert!((alias_mid_err - 2.0).abs() < 1e-14, "Wall: midpoint aliasing error must equal 2.0");
    println!("PASS: paley_wiener_sinc_sampling_oracle");
}
