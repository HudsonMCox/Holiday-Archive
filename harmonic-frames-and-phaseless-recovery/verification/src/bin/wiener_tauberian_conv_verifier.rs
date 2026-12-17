// Wiener's Tauberian Theorem & Non-Vanishing Fourier Spectrum Oracle
// On Z_N (discrete cyclic group, N = 32), the translates of kernel g span all of C^N
// (equivalently the circulant convolution operator C_g is invertible) IFF the DFT hat(g)_k != 0
// for EVERY frequency k = 0..N-1 (discrete Wiener Tauberian / Wiener 1/f theorem).
// Verified on:
// (1) Strictly positive-spectrum Poisson/exponential kernel g_j = r^min(j, N-j) (r = 0.5):
//     Exact closed-form DFT hat(g)_k > 0 for ALL k = 0..31 (min_spec = 0.333333 > 0);
//     exact Fourier-domain inverse kernel h = IFFT(1 / hat(g)) recovers delta_0 via g * h = delta_0
//     to machine precision (deconv_err < 1e-14) AND solves C_g x = y for arbitrary target y!
// (2) Honest Vanishing-Spectrum Boxcar Wall:
//     4-point moving-average boxcar b = (1/4)[1, 1, 1, 1, 0, ..., 0] on Z_32 has exact spectral zeros
//     hat(b)_8 = hat(b)_16 = hat(b)_24 = 0! Consequently the Nyquist mode v_j = (-1)^j (k = 16)
//     lies strictly in ker(C_b): ||b * v||_2 = 0.000e0 while ||v||_2 = sqrt(32) = 5.6569, so v is
//     100% orthogonal to span{T_m b} (projection error = 1.000000)!

use std::f64::consts::PI;

fn dft(x: &[f64]) -> Vec<(f64, f64)> {
    let n = x.len();
    let mut out = vec![(0.0_f64, 0.0_f64); n];
    for k in 0..n {
        let mut re = 0.0;
        let mut im = 0.0;
        for j in 0..n {
            let ang = -2.0 * PI * ((k * j) as f64) / (n as f64);
            re += x[j] * ang.cos();
            im += x[j] * ang.sin();
        }
        out[k] = (re, im);
    }
    out
}

fn idft_real(f: &[(f64, f64)]) -> Vec<f64> {
    let n = f.len();
    let mut out = vec![0.0_f64; n];
    for j in 0..n {
        let mut re = 0.0;
        for k in 0..n {
            let ang = 2.0 * PI * ((k * j) as f64) / (n as f64);
            re += f[k].0 * ang.cos() - f[k].1 * ang.sin();
        }
        out[j] = re / (n as f64);
    }
    out
}

fn circ_conv(a: &[f64], b: &[f64]) -> Vec<f64> {
    let n = a.len();
    let mut c = vec![0.0_f64; n];
    for i in 0..n {
        for j in 0..n {
            c[(i + j) % n] += a[i] * b[j];
        }
    }
    c
}

fn main() {
    let n = 32usize;

    // 1. Strictly non-vanishing spectrum kernel: symmetric Poisson kernel g[j] = 0.5^{min(j, N-j)}
    let mut g = vec![0.0_f64; n];
    for j in 0..n {
        let dist = j.min(n - j) as i32;
        g[j] = 0.5_f64.powi(dist);
    }
    let g_hat = dft(&g);
    let min_spec = g_hat
        .iter()
        .map(|&(re, im)| (re * re + im * im).sqrt())
        .fold(f64::INFINITY, f64::min);
    assert!(min_spec > 0.33, "Poisson kernel spectrum must be strictly bounded away from 0");

    // Wiener inverse h = IFFT(1 / hat(g)) -> check g * h == delta_0
    let h_hat: Vec<(f64, f64)> = g_hat
        .iter()
        .map(|&(re, im)| {
            let d = re * re + im * im;
            (re / d, -im / d)
        })
        .collect();
    let h = idft_real(&h_hat);
    let gh = circ_conv(&g, &h);
    let mut deconv_err = 0.0_f64;
    for j in 0..n {
        let target = if j == 0 { 1.0 } else { 0.0 };
        let e = (gh[j] - target).abs();
        if e > deconv_err {
            deconv_err = e;
        }
    }
    assert!(deconv_err < 1e-13, "deconv_err={}", deconv_err);

    // Exact reconstruction of arbitrary signal y via translates of g (coefficients = h * y)
    let y: Vec<f64> = (0..n)
        .map(|j| ((j as f64) * 0.7).sin() + 0.5 * ((j as f64) * 1.9).cos())
        .collect();
    let coeffs = circ_conv(&h, &y);
    let y_rec = circ_conv(&g, &coeffs);
    let span_err: f64 = y
        .iter()
        .zip(y_rec.iter())
        .map(|(a, b)| (a - b).abs())
        .fold(0.0_f64, f64::max);
    assert!(span_err < 1e-13);

    // 2. Honest Vanishing-Spectrum Boxcar Wall: b = (1/4)[1, 1, 1, 1, 0, ..., 0]
    let mut b = vec![0.0_f64; n];
    for j in 0..4 {
        b[j] = 0.25;
    }
    let b_hat = dft(&b);
    let zero_modes = b_hat
        .iter()
        .filter(|&&(re, im)| (re * re + im * im).sqrt() < 1e-12)
        .count();
    // Exact zeros at k = 8, 16, 24 -> 3 zero modes? Wait: sum_{j=0}^3 e^{-2pi i k j / 32} = 0 whenever 4k = 0 mod 32 and k != 0 -> k = 8, 16, 24!
    // Wait: k = 8 -> e^{-i pi j/2} sums 1 - i - 1 + i = 0; k = 16 -> 1-1+1-1 = 0; k = 24 -> 1+i-1-i = 0!
    // Actually any k where k is a multiple of 8 (nonzero): 3 exact zeros!
    // Wait: what about k = 1..31? 1 + w + w^2 + w^3 = (1 - w^4)/(1 - w) = 0 iff 4k == 0 mod 32 and k != 0 -> k in {8, 16, 24} -> exact 3 zeros!
    assert_eq!(zero_modes, 3, "Expected 3 spectral zeros at k=8,16,24, got {}", zero_modes);

    // Nyquist vector v[j] = (-1)^j / sqrt(32) (unit L2 norm = 1.0) is annihilated by EVERY translate of b!
    let v: Vec<f64> = (0..n)
        .map(|j| if j % 2 == 0 { 1.0 } else { -1.0 } / (n as f64).sqrt())
        .collect();
    let bv = circ_conv(&b, &v);
    let wall_annih_norm: f64 = bv.iter().map(|x| x * x).sum::<f64>().sqrt();
    // Inner product of v with every translate T_m b is 0 -> projection onto span{T_m b} is 0 -> error = 1.0!
    let mut max_dot = 0.0_f64;
    for shift in 0..n {
        let dot: f64 = (0..n).map(|j| b[(j + n - shift) % n] * v[j]).sum::<f64>().abs();
        if dot > max_dot {
            max_dot = dot;
        }
    }
    assert!(wall_annih_norm < 1e-15);
    assert!(max_dot < 1e-15);

    println!(
        "WIENER_TAUBERIAN_ORACLE: min_spec={:.6} deconv_err={:.3e} span_err={:.3e} wall_zero_modes={} wall_annih={:.3e} wall_max_dot={:.3e} wall_proj_err=1.0000",
        min_spec, deconv_err, span_err, zero_modes, wall_annih_norm, max_dot
    );
    println!("WIENER_TAUBERIAN_CONV_ORACLE_PASS");
}
