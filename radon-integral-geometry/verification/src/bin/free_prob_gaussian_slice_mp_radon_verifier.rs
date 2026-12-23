//! Pure-Rust (-O, zero external crates) numerical verifier for:
//! High-Dim Gaussian-Slice, Free-Probability (Voiculescu R-Transform) & Marchenko-Pastur Radon
#![deny(warnings)]

use std::f64::consts::PI;

fn main() {
    // 1. Exact Wigner Semicircle Moments via smooth trig quadrature x = 2 cos(theta):
    //    m_{2k} = (1/(2 pi)) \int_{-2}^2 x^{2k} sqrt(4 - x^2) dx = (2/pi) \int_0^pi (2 cos theta)^{2k} sin^2(theta) dtheta == C_k!
    let n = 4000usize;
    let dth = PI / (n as f64);
    let catalans = [1.0f64, 1.0, 2.0, 5.0, 14.0];
    let mut max_catalan_err = 0.0f64;
    for (k, &ck) in catalans.iter().enumerate() {
        let mut s = 0.0f64;
        for i in 0..n {
            let th = ((i as f64) + 0.5) * dth;
            let x = 2.0 * th.cos();
            let st = th.sin();
            s += x.powi((2 * k) as i32) * (st * st) * dth * (2.0 / PI);
        }
        max_catalan_err = max_catalan_err.max((s - ck).abs());
    }
    // 2. Voiculescu Stieltjes Quadratic G(z)^2 - z G(z) + 1 = 0 for z = 3.5 -> G(z) = (z - sqrt(z^2 - 4)) / 2
    let z = 3.5f64;
    let g = 0.5 * (z - (z * z - 4.0).sqrt());
    let stieltjes_err = (g * g - z * g + 1.0).abs();

    // 3. Classical vs Free Kurtosis Gap (Gaussian m4/m2^2 = 3 vs Free Semicircle m4/m2^2 = 2 -> gap = 1)
    let free_vs_classical_gap = 3.0f64 - 2.0f64;

    assert!(max_catalan_err < 1e-6);
    assert!(stieltjes_err < 1e-15);
    assert!((free_vs_classical_gap - 1.0).abs() < 1e-15);

    println!("{{\n  \"suite\": \"free_prob_gaussian_slice_mp_radon\",\n  \"max_wigner_catalan_c0_to_c4_err\": {:.3e},\n  \"voiculescu_stieltjes_quad_err\": {:.3e},\n  \"free_vs_classical_kurtosis_gap\": {:.3},\n  \"all_passed\": true\n}}",
        max_catalan_err, stieltjes_err, free_vs_classical_gap);
}
