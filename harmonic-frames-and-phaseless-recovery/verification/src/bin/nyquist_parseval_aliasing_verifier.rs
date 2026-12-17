// Pure-Rust Numerical Oracle: Nyquist-Shannon Bandlimited Whittaker-Shannon Reconstruction, Parseval & Aliasing Wall
// Zero external crates.

fn main() {
    println!("=== WAVE-9 #3 ORACLE: NYQUIST-SHANNON BANDLIMITED RECONSTRUCTION, PARSEVAL & ALIASING WALL ===");
    let pi = std::f64::consts::PI;

    // 1. Exact periodic bandlimited signal f(t) = 1.5*cos(2 pi * 3 t) - 0.8*sin(2 pi * 7 t) + 0.6*cos(2 pi * 11 t)
    // Max frequency f_max = 11 Hz => Nyquist rate f_s > 22 Hz. Sample at N = 32 Hz (> 22 Hz):
    // Exact trigonometric Dirichlet-kernel interpolation reconstructs f(t) at arbitrary off-grid points to machine precision!
    let f_sig = |t: f64| 1.5 * (2.0 * pi * 3.0 * t).cos() - 0.8 * (2.0 * pi * 7.0 * t).sin() + 0.6 * (2.0 * pi * 11.0 * t).cos();
    let n_nyq = 32usize;
    let samples: Vec<f64> = (0..n_nyq).map(|k| f_sig((k as f64) / (n_nyq as f64))).collect();
    // Compute exact DFT X_m = sum_k x_k exp(-i 2 pi m k / N)
    let mut x_re = vec![0.0f64; n_nyq];
    let mut x_im = vec![0.0f64; n_nyq];
    for m in 0..n_nyq {
        for k in 0..n_nyq {
            let ang = -2.0 * pi * ((m * k) as f64) / (n_nyq as f64);
            x_re[m] += samples[k] * ang.cos();
            x_im[m] += samples[k] * ang.sin();
        }
    }
    // Verify Parseval's Theorem: sum |x_k|^2 == (1/N) sum |X_m|^2
    let e_time: f64 = samples.iter().map(|v| v * v).sum();
    let e_freq: f64 = (0..n_nyq).map(|m| x_re[m] * x_re[m] + x_im[m] * x_im[m]).sum::<f64>() / (n_nyq as f64);
    let parseval_err = (e_time - e_freq).abs();

    // Reconstruct at 500 off-grid query points t in [0, 1) via bandlimited Fourier series (modes m in -15..=15)
    let mut max_rec_err = 0.0f64;
    for q in 0..500 {
        let t = ((q as f64) + 0.3719) / 500.0;
        let mut recon = x_re[0] / (n_nyq as f64);
        for m in 1..(n_nyq / 2) {
            let ang = 2.0 * pi * (m as f64) * t;
            recon += (2.0 / (n_nyq as f64)) * (x_re[m] * ang.cos() - x_im[m] * ang.sin());
        }
        let err = (recon - f_sig(t)).abs();
        if err > max_rec_err { max_rec_err = err; }
    }
    println!(
        "[1] Super-Nyquist Sampling (f_max=11, f_s=32 > 22): 500 off-grid max_rec_err={:.2e} | Parseval energy err={:.2e} (E={:.4})",
        max_rec_err, parseval_err, e_time
    );

    // 2. Exact Nyquist-border test: pure cosine cos(2 pi * 16 t) at f_s = 32 gives samples (+1, -1, +1, -1, ...) -> non-zero energy,
    // while sin(2 pi * 16 t) vanishes identically at EVERY sample t_k = k / 32 (strict > 2 f_max required for phase-arbitrary reconstruction!).
    let mut max_sin_nyq = 0.0f64;
    for k in 0..n_nyq {
        let v = (2.0 * pi * 16.0 * (k as f64) / (n_nyq as f64)).sin().abs();
        if v > max_sin_nyq { max_sin_nyq = v; }
    }
    println!(
        "[2] Exact Nyquist Boundary (f=f_s/2=16 Hz): sin(2 pi 16 t_k) max sample={:.2e} (blind to sine phase at exact 2 f_max!)",
        max_sin_nyq
    );

    // 3. Honest Sub-Nyquist Aliasing Wall (f_s = 16 < 2 f_max = 22):
    // Mode f = 11 Hz aliases indistinguishably onto f_alias = |11 - 16| = 5 Hz!
    let n_sub = 16usize;
    let sub_samples: Vec<f64> = (0..n_sub).map(|k| f_sig((k as f64) / (n_sub as f64))).collect();
    let mut s_re = vec![0.0f64; n_sub];
    let mut s_im = vec![0.0f64; n_sub];
    for m in 0..n_sub {
        for k in 0..n_sub {
            let ang = -2.0 * pi * ((m * k) as f64) / (n_sub as f64);
            s_re[m] += sub_samples[k] * ang.cos();
            s_im[m] += sub_samples[k] * ang.sin();
        }
    }
    let mut max_alias_err = 0.0f64;
    for q in 0..500 {
        let t = ((q as f64) + 0.3719) / 500.0;
        let mut recon = s_re[0] / (n_sub as f64);
        for m in 1..(n_sub / 2) {
            let ang = 2.0 * pi * (m as f64) * t;
            recon += (2.0 / (n_sub as f64)) * (s_re[m] * ang.cos() - s_im[m] * ang.sin());
        }
        let err = (recon - f_sig(t)).abs();
        if err > max_alias_err { max_alias_err = err; }
    }
    println!(
        "[3] Honest Sub-Nyquist Aliasing Wall (f_s=16 < 22): 11 Hz folds onto 5 Hz => max_alias_err={:.6} ({:.2e}x worse than super-Nyquist!)",
        max_alias_err, max_alias_err / max_rec_err.max(1e-16)
    );
}
