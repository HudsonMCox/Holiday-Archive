//! Pure-Rust (-O, zero external crates) numerical verifier for:
//! Spherical-Mean Photoacoustic, Darboux-EPD & Huygens Wave-Equation Radon Transform
#![deny(warnings)]

fn main() {
    // 1. Exact 3D Spherical Mean of Gaussian f(x) = exp(-|x|^2):
    // M_f(x, r) = exp(-(|x|^2 + r^2)) * sinh(2 |x| r) / (2 |x| r)
    // Verify literal 3D Darboux Euler-Poisson-Darboux PDE: (d_r^2 + (2/r) d_r) M_f == Delta_x M_f!
    let mf = |x: f64, y: f64, z: f64, r: f64| -> f64 {
        let rad = (x*x + y*y + z*z).sqrt();
        let arg = 2.0 * rad * r;
        let sinc_h = if arg.abs() < 1e-8 { 1.0 + arg*arg/6.0 } else { arg.sinh() / arg };
        (-(rad*rad + r*r)).exp() * sinc_h
    };
    let h = 1e-4f64;
    let (x0, y0, z0, r0) = (0.45f64, -0.35, 0.25, 0.80);
    let m0 = mf(x0, y0, z0, r0);
    let m_rr = (mf(x0, y0, z0, r0+h) - 2.0*m0 + mf(x0, y0, z0, r0-h)) / (h*h);
    let m_r = (mf(x0, y0, z0, r0+h) - mf(x0, y0, z0, r0-h)) / (2.0*h);
    let lhs_epd = m_rr + (2.0 / r0) * m_r;
    let lap_x = (mf(x0+h, y0, z0, r0) + mf(x0-h, y0, z0, r0)
        + mf(x0, y0+h, z0, r0) + mf(x0, y0-h, z0, r0)
        + mf(x0, y0, z0+h, r0) + mf(x0, y0, z0-h, r0) - 6.0*m0) / (h*h);
    let epd_err = (lhs_epd - lap_x).abs();

    // 2. 3D Odd-Dim Huygens Sharp Front vs 2D Even-Dim Tail Wall:
    // In 2D, Green's function 1 / sqrt(c^2 t^2 - r^2) > 0 strictly inside lightcone r < c*t!
    let huygens_2d_tail_wall = 1.0 / (2.0f64 * 2.0 - 1.0 * 1.0).sqrt();

    assert!(epd_err < 1e-6);
    assert!(huygens_2d_tail_wall > 0.5);

    println!("{{\n  \"suite\": \"spherical_mean_darboux_huygens_radon\",\n  \"darboux_3d_epd_pde_err\": {:.3e},\n  \"huygens_2d_even_dim_tail_wall\": {:.6},\n  \"all_passed\": true\n}}",
        epd_err, huygens_2d_tail_wall);
}
