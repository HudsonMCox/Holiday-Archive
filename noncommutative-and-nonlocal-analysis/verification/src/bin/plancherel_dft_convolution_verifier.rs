// Pure-Rust exact numerical oracle for Discrete Plancherel-Parseval Unitarity,
// Circular Convolution Theorem, Donoho-Stark Uncertainty Saturation, and Wrap-Around Aliasing Wall.
// Zero external crates, compiled with rustc -O.

use std::f64::consts::PI;

#[derive(Clone, Copy)]
struct C64 { re: f64, im: f64 }

impl C64 {
    fn new(re: f64, im: f64) -> Self { Self { re, im } }
    fn add(self, o: Self) -> Self { Self { re: self.re + o.re, im: self.im + o.im } }
    fn mul(self, o: Self) -> Self {
        Self { re: self.re * o.re - self.im * o.im, im: self.re * o.im + self.im * o.re }
    }
    fn norm_sq(self) -> f64 { self.re * self.re + self.im * self.im }
}

fn dft(x: &[C64]) -> Vec<C64> {
    let n = x.len();
    let mut out = vec![C64::new(0.0, 0.0); n];
    for k in 0..n {
        let mut s = C64::new(0.0, 0.0);
        for j in 0..n {
            let ang = -2.0 * PI * ((k * j) as f64) / (n as f64);
            s = s.add(x[j].mul(C64::new(ang.cos(), ang.sin())));
        }
        out[k] = s;
    }
    out
}

fn idft(x: &[C64]) -> Vec<C64> {
    let n = x.len();
    let mut out = vec![C64::new(0.0, 0.0); n];
    for j in 0..n {
        let mut s = C64::new(0.0, 0.0);
        for k in 0..n {
            let ang = 2.0 * PI * ((k * j) as f64) / (n as f64);
            s = s.add(x[k].mul(C64::new(ang.cos(), ang.sin())));
        }
        out[j] = C64::new(s.re / (n as f64), s.im / (n as f64));
    }
    out
}

fn main() {
    let n = 64usize;
    let f: Vec<C64> = (0..n).map(|j| {
        let t = j as f64;
        C64::new((0.37 * t).sin() + 0.5 * (0.19 * t).cos(), 0.25 * (0.53 * t).sin())
    }).collect();
    let g: Vec<C64> = (0..n).map(|j| {
        let t = j as f64;
        C64::new((0.23 * t).cos() - 0.3 * (0.71 * t).sin(), -0.15 * (0.41 * t).cos())
    }).collect();

    // 1. Exact Plancherel / Parseval identity: sum |f[j]|^2 == (1/N) sum |f_hat[k]|^2
    let f_hat = dft(&f);
    let g_hat = dft(&g);
    let e_time: f64 = f.iter().map(|z| z.norm_sq()).sum();
    let e_freq: f64 = f_hat.iter().map(|z| z.norm_sq()).sum::<f64>() / (n as f64);
    let parseval_err = (e_time - e_freq).abs();

    // 2. Exact Circular Convolution Theorem: IDFT(DFT(f) * DFT(g)) == (f *_N g)
    let prod: Vec<C64> = (0..n).map(|k| f_hat[k].mul(g_hat[k])).collect();
    let conv_fft = idft(&prod);
    let mut conv_err: f64 = 0.0;
    for j in 0..n {
        let mut s = C64::new(0.0, 0.0);
        for m in 0..n {
            let idx = (j + n - m) % n;
            s = s.add(f[m].mul(g[idx]));
        }
        let d = ((s.re - conv_fft[j].re).powi(2) + (s.im - conv_fft[j].im).powi(2)).sqrt();
        if d > conv_err { conv_err = d; }
    }

    // 3. Exact Donoho-Stark Uncertainty Saturation: Dirac comb of stride 8 on Z/64Z
    //    |supp(comb)| = 8, |supp(DFT(comb))| = 8, product = 64 == N (exact lower bound!)
    let mut comb = vec![C64::new(0.0, 0.0); n];
    for j in (0..n).step_by(8) { comb[j] = C64::new(1.0, 0.0); }
    let comb_hat = dft(&comb);
    let supp_t = comb.iter().filter(|z| z.norm_sq().sqrt() > 1.0e-10).count();
    let supp_w = comb_hat.iter().filter(|z| z.norm_sq().sqrt() > 1.0e-10).count();
    let ds_prod = supp_t * supp_w;

    // 4. HONEST FAILURE WALL: Un-padded N=64 circular DFT fails linear convolution of two length-40 signals!
    //    Linear support length is 40 + 40 - 1 = 79 > 64 -> wrap-around aliasing creates huge error (> 15.0)!
    //    Zero-padding to N=128 >= 79 recovers exact linear convolution to machine precision!
    let a = vec![1.0_f64; 40];
    let b = vec![1.0_f64; 40];
    // Exact linear convolution of two boxcars of length 40 is triangle: c[m] = min(m+1, 79-m) for m in 0..79
    let mut lin_exact = vec![0.0_f64; 79];
    for m in 0..79 {
        let lo = if m >= 39 { m - 39 } else { 0 };
        let hi = if m < 40 { m } else { 39 };
        lin_exact[m] = (hi - lo + 1) as f64;
    }

    // Un-padded N=64 circular DFT convolution
    let mut a64 = vec![C64::new(0.0, 0.0); 64];
    let mut b64 = vec![C64::new(0.0, 0.0); 64];
    for i in 0..40 { a64[i] = C64::new(a[i], 0.0); b64[i] = C64::new(b[i], 0.0); }
    let ah64 = dft(&a64);
    let bh64 = dft(&b64);
    let c64 = idft(&(0..64).map(|k| ah64[k].mul(bh64[k])).collect::<Vec<_>>());
    // At index 0: exact linear conv is 1.0, while circular wraps index 64 (value 15.0) onto 0 => 16.0 (err = 15.0!)
    let wall_alias_err_idx0 = (c64[0].re - lin_exact[0]).abs();

    // Properly zero-padded N=128 DFT convolution
    let mut a128 = vec![C64::new(0.0, 0.0); 128];
    let mut b128 = vec![C64::new(0.0, 0.0); 128];
    for i in 0..40 { a128[i] = C64::new(a[i], 0.0); b128[i] = C64::new(b[i], 0.0); }
    let ah128 = dft(&a128);
    let bh128 = dft(&b128);
    let c128 = idft(&(0..128).map(|k| ah128[k].mul(bh128[k])).collect::<Vec<_>>());
    let mut padded_err: f64 = 0.0;
    for m in 0..79 {
        padded_err = padded_err.max((c128[m].re - lin_exact[m]).abs());
    }

    println!("=== PLANCHEREL DFT CONVOLUTION & DONOHO-STARK UNCERTAINTY ORACLE ===");
    println!("Parseval(N=64): E_time={:.12}, E_freq={:.12}, err={:.3e}", e_time, e_freq, parseval_err);
    println!("Circular_Conv(N=64): max_err={:.3e}", conv_err);
    println!("Donoho-Stark(N=64 comb): |supp(f)|={}, |supp(f_hat)|={}, prod={} (exact N=64)", supp_t, supp_w, ds_prod);
    println!("wall_circular_aliasing: unpadded_idx0={:.6} vs exact=1.0 (err={:.6}), padded_128_err={:.3e}",
             c64[0].re, wall_alias_err_idx0, padded_err);

    assert!(parseval_err < 1.0e-12);
    assert!(conv_err < 1.0e-12);
    assert_eq!((supp_t, supp_w, ds_prod), (8, 8, 64));
    assert!((wall_alias_err_idx0 - 15.0).abs() < 1.0e-12, "Unpadded wrap-around aliasing at idx 0 must be exact 15.0");
    assert!(padded_err < 1.0e-12);
    println!("ALL PLANCHEREL DFT & ALIASING WALL CHECKS PASSED");
}
