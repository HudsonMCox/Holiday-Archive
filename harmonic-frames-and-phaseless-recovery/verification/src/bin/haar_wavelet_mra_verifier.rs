// Pure-Rust exact numerical oracle for Haar Orthogonal Multiresolution Analysis (MRA),
// Fast Wavelet Transform Parseval Unitarity, and Single-Vanishing-Moment Quadratic Wall.
// Zero external crates, compiled with rustc -O.

use std::f64::consts::SQRT_2;

// Full orthogonal multi-level 1D Haar Fast Wavelet Transform (length N = 2^k)
fn haar_fwt(sig: &[f64]) -> Vec<f64> {
    let mut a = sig.to_vec();
    let mut len = a.len();
    let inv_s2 = 1.0 / SQRT_2;
    while len >= 2 {
        let half = len / 2;
        let mut tmp = vec![0.0_f64; len];
        for i in 0..half {
            tmp[i] = (a[2 * i] + a[2 * i + 1]) * inv_s2;
            tmp[half + i] = (a[2 * i] - a[2 * i + 1]) * inv_s2;
        }
        for i in 0..len { a[i] = tmp[i]; }
        len = half;
    }
    a
}

fn haar_ifwt(coeffs: &[f64]) -> Vec<f64> {
    let mut a = coeffs.to_vec();
    let n = a.len();
    let mut len = 2usize;
    let inv_s2 = 1.0 / SQRT_2;
    while len <= n {
        let half = len / 2;
        let mut tmp = vec![0.0_f64; len];
        for i in 0..half {
            tmp[2 * i] = (a[i] + a[half + i]) * inv_s2;
            tmp[2 * i + 1] = (a[i] - a[half + i]) * inv_s2;
        }
        for i in 0..len { a[i] = tmp[i]; }
        len *= 2;
    }
    a
}

fn main() {
    let n = 64usize;

    // 1. Exact Parseval unitarity & perfect reconstruction on arbitrary smooth + step signal
    let sig: Vec<f64> = (0..n).map(|i| {
        let t = (i as f64) / (n as f64);
        (6.28318530718 * t).sin() + if i < 32 { 2.0 } else { -1.0 }
    }).collect();
    let w = haar_fwt(&sig);
    let rec = haar_ifwt(&w);

    let e_in: f64 = sig.iter().map(|v| v * v).sum();
    let e_wav: f64 = w.iter().map(|v| v * v).sum();
    let parseval_err = (e_in - e_wav).abs();
    let recon_err = sig.iter().zip(rec.iter()).map(|(a, b)| (a - b).abs()).fold(0.0_f64, f64::max);

    // 2. Exact sparse step-function compression:
    //    Piecewise-constant step with jump at non-dyadic index 21 (binary 010101):
    //    At EVERY level of the 6-level Haar pyramid, at most 1 wavelet crosses the jump => at most 7 nonzeros out of 64!
    let step: Vec<f64> = (0..n).map(|i| if i < 21 { 1.0 } else { 0.0 }).collect();
    let w_step = haar_fwt(&step);
    let nnz_step = w_step.iter().filter(|&&v| v.abs() > 1.0e-12).count();

    // 3. Exact 1st-moment check on constant signal (0 detail coeffs!) vs linear signal (NONZERO details!)
    //    Constant f(t) = 5.0: ALL 63 Haar detail coefficients vanish identically (1 vanishing moment!).
    let c_sig = vec![5.0_f64; n];
    let w_const = haar_fwt(&c_sig);
    let const_detail_max = w_const[1..].iter().map(|v| v.abs()).fold(0.0_f64, f64::max);

    // 4. HONEST FAILURE WALL: Haar has ONLY 1 vanishing moment (int t * psi(t) dt = -1/4 != 0),
    //    so keeping the coarsest 8 scaling coeffs on smooth quadratic f(t) = t^2 leaves a large staircase L2 error!
    let quad: Vec<f64> = (0..n).map(|i| {
        let t = ((i as f64) + 0.5) / (n as f64);
        t * t
    }).collect();
    let mut w_quad = haar_fwt(&quad);
    // Zero out all 56 fine detail coeffs (indices 8..64)
    for idx in 8..n { w_quad[idx] = 0.0; }
    let quad_approx = haar_ifwt(&w_quad);
    let wall_quad_l2_err = (quad.iter().zip(quad_approx.iter()).map(|(a, b)| (a - b).powi(2)).sum::<f64>() / (n as f64)).sqrt();
    // Exact 1st moment of Haar mother wavelet on [0, 1]: int_0^{1/2} t dt - int_{1/2}^1 t dt = 1/8 - 3/8 = -1/4 != 0!
    let wall_haar_m1: f64 = (1.0 / 8.0) - (3.0 / 8.0); // exact -0.25!

    println!("=== HAAR MRA WAVELET UNITARITY & VANISHING-MOMENT WALL ORACLE ===");
    println!("Parseval(N=64): E_in={:.12}, E_wav={:.12}, err={:.3e}, recon_err={:.3e}",
             e_in, e_wav, parseval_err, recon_err);
    println!("Sparse step(jump=21): nnz = {} / 64 (exact <= 7); const_detail_max = {:.3e}",
             nnz_step, const_detail_max);
    println!("wall_1_vanishing_moment: int t*psi(t) dt = {:.4} (!=0), 8-term Haar RMS err on t^2 = {:.6} > 0.035",
             wall_haar_m1, wall_quad_l2_err);

    assert!(parseval_err < 1.0e-12);
    assert!(recon_err < 1.0e-13);
    assert!(nnz_step <= 7, "Step jump at idx 21 must have <= 7 nonzero Haar coeffs");
    assert!(const_detail_max < 1.0e-14);
    assert!((wall_haar_m1 + 0.25).abs() < 1.0e-14);
    assert!(wall_quad_l2_err > 0.035, "Haar 8-term staircase approximation on t^2 must have RMS error > 0.035");
    println!("ALL HAAR MRA WAVELET & VANISHING-MOMENT WALL CHECKS PASSED");
}
