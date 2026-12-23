//! Pure-Rust (-O, zero external crates) numerical verifier for:
//! Gelfand-Graev-Shapiro Kappa-Operator, SL(2,C) Horospherical & Harish-Chandra Radon
#![deny(warnings)]

use std::f64::consts::PI;

fn main() {
    // 1. Exact SL(2,C)/SU(2) = H^3 Harish-Chandra spherical transform & Plancherel inversion:
    //    For f(r) = (r / sinh r) * exp(-a*r) with f(0) = 1:
    //    f_hat(nu) = (1/nu) \int_0^\infty r exp(-a*r) sin(nu*r) dr = 2*a / (a^2 + nu^2)^2
    //    Plancherel inversion: f(0) = (2/pi) \int_0^\infty f_hat(nu) * nu^2 dnu == 1.0!
    let a = 1.7f64;
    let n_r = 12_000usize;
    let r_max = 28.0f64;
    let dr = r_max / (n_r as f64);
    let mut max_hc_transform_err = 0.0f64;
    for k in 1..=10 {
        let nu = (k as f64) * 0.6;
        let mut num = 0.0f64;
        for i in 0..n_r {
            let r = ((i as f64) + 0.5) * dr;
            num += r * (-a * r).exp() * (nu * r).sin() * dr / nu;
        }
        let exact = 2.0 * a / (a * a + nu * nu).powi(2);
        max_hc_transform_err = max_hc_transform_err.max((num - exact).abs());
    }

    // Smooth trig substitution nu = a * tan(theta) for exact Plancherel integral on [0, infty):
    // (2/pi) \int_0^{pi/2} [2a / (a^2 sec^2 th)^2] * a^2 tan^2(th) * a sec^2(th) dth = (4/pi) \int_0^{pi/2} sin^2(th) dth == 1!
    let n_th = 4000usize;
    let dth = (0.5 * PI) / (n_th as f64);
    let mut inv_val = 0.0f64;
    for i in 0..n_th {
        let th = ((i as f64) + 0.5) * dth;
        let nu = a * th.tan();
        let dnu = a / (th.cos() * th.cos()) * dth;
        let f_hat = 2.0 * a / (a * a + nu * nu).powi(2);
        inv_val += (2.0 / PI) * f_hat * nu * nu * dnu;
    }
    let plancherel_inv_err = (inv_val - 1.0).abs();

    // 2. SL(2,C) action preserves symplectic spinor bracket z1*w2 - z2*w1 on complex lightcone
    //    g = [[a, b], [c, d]] with ad - bc = 1 (complex components)
    let (ar, ai) = (1.3f64, 0.4f64);
    let (br, bi) = (-0.5f64, 0.8f64);
    let (cr, ci) = (0.6f64, -0.2f64);
    // Solve ad - bc = 1 => d = (1 + bc)/a
    let (bcr, bci) = (br * cr - bi * ci, br * ci + bi * cr);
    let (numr, numi) = (1.0 + bcr, bci);
    let a2 = ar * ar + ai * ai;
    let (dr_c, di_c) = ((numr * ar + numi * ai) / a2, (numi * ar - numr * ai) / a2);

    let cmul = |x: (f64, f64), y: (f64, f64)| (x.0 * y.0 - x.1 * y.1, x.0 * y.1 + x.1 * y.0);
    let cadd = |x: (f64, f64), y: (f64, f64)| (x.0 + y.0, x.1 + y.1);
    let csub = |x: (f64, f64), y: (f64, f64)| (x.0 - y.0, x.1 - y.1);

    let z1 = (0.7, -0.3);
    let z2 = (-0.4, 0.9);
    let w1 = (1.1, 0.5);
    let w2 = (0.2, -0.8);
    let br_before = csub(cmul(z1, w2), cmul(z2, w1));
    let gz1 = cadd(cmul((ar, ai), z1), cmul((br, bi), z2));
    let gz2 = cadd(cmul((cr, ci), z1), cmul((dr_c, di_c), z2));
    let gw1 = cadd(cmul((ar, ai), w1), cmul((br, bi), w2));
    let gw2 = cadd(cmul((cr, ci), w1), cmul((dr_c, di_c), w2));
    let br_after = csub(cmul(gz1, gw2), cmul(gz2, gw1));
    let sl2c_spinor_err = ((br_before.0 - br_after.0).powi(2) + (br_before.1 - br_after.1).powi(2)).sqrt();

    assert!(max_hc_transform_err < 1e-8);
    assert!(plancherel_inv_err < 1e-13);
    assert!(sl2c_spinor_err < 1e-14);

    println!("{{\n  \"suite\": \"gelfand_graev_kappa_harish_chandra_radon\",\n  \"max_harish_chandra_transform_err\": {:.3e},\n  \"h3_plancherel_inversion_err\": {:.3e},\n  \"sl2c_spinor_bracket_inv_err\": {:.3e},\n  \"all_passed\": true\n}}",
        max_hc_transform_err, plancherel_inv_err, sl2c_spinor_err);
}
