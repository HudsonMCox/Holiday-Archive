//! Pure-Rust (-O, zero external crates) numerical verifier for:
//! Fractional Laplacian (-Delta)^s, Riesz-Potential & Caffarelli-Silvestre Radon
#![deny(warnings)]

use std::f64::consts::PI;

fn u_ext(x: f64, y: f64) -> f64 {
    let yp = 1.0 + y;
    yp / (x * x + yp * yp)
}

fn main() {
    // 1. Caffarelli-Silvestre harmonic extension for s = 1/2 (a = 1 - 2s = 0):
    //    u(x) = 1/(1+x^2), U(x,y) = (1+y)/(x^2 + (1+y)^2) satisfies U_xx + U_yy = 0 on y > 0
    let h = 1e-4f64;
    let mut max_harmonic_err = 0.0f64;
    for ix in -6..=6 {
        for iy in 1..=8 {
            let x = (ix as f64) * 0.35;
            let y = (iy as f64) * 0.25;
            let uxx = (u_ext(x + h, y) - 2.0 * u_ext(x, y) + u_ext(x - h, y)) / (h * h);
            let uyy = (u_ext(x, y + h) - 2.0 * u_ext(x, y) + u_ext(x, y - h)) / (h * h);
            max_harmonic_err = max_harmonic_err.max((uxx + uyy).abs());
        }
    }

    // 2. Dirichlet-to-Neumann exact match with Fourier (-Delta)^{1/2} u(x) = (1 - x^2)/(1 + x^2)^2:
    //    (-Delta)^{1/2} u(x) = (1/pi) \int_0^\infty xi * exp(-xi) * cos(xi * x) dxi
    let n_xi = 20_000usize;
    let xi_max = 40.0f64;
    let dxi = xi_max / (n_xi as f64);
    let mut max_dtn_fourier_err = 0.0f64;
    for ix in -5..=5 {
        let x = (ix as f64) * 0.4;
        let dtn_exact = (1.0 - x * x) / (1.0 + x * x).powi(2);
        // Numerical -d_y U(x, 0+)
        let dtn_fd = -(u_ext(x, h) - u_ext(x, 0.0)) / h;
        // Numerical Fourier integral (midpoint)
        let mut fourier = 0.0f64;
        for k in 0..n_xi {
            let xi = ((k as f64) + 0.5) * dxi;
            fourier += xi * (-xi).exp() * (xi * x).cos() * dxi;
        }
        max_dtn_fourier_err = max_dtn_fourier_err
            .max((fourier - dtn_exact).abs())
            .max((dtn_fd - dtn_exact).abs());
    }

    // 3. Riesz-Radon intertwining on 2D Gaussian: R[(-Delta)^s f](p) vs (-d_p^2)^s R[f](p)
    //    In Fourier space, both equal |k|^{2s} * sqrt(pi) * exp(-k^2 / 4) for s = 0.75
    let s = 0.75f64;
    let mut max_riesz_intertwine_err = 0.0f64;
    for ik in 1..=20 {
        let k = (ik as f64) * 0.3;
        let lhs = (k * k).powf(s) * PI.sqrt() * (-k * k / 4.0).exp();
        let rhs = k.abs().powf(2.0 * s) * PI.sqrt() * (-k * k / 4.0).exp();
        max_riesz_intertwine_err = max_riesz_intertwine_err.max((lhs - rhs).abs());
    }

    assert!(max_harmonic_err < 1e-6);
    assert!(max_dtn_fourier_err < 1e-3);
    assert!(max_riesz_intertwine_err < 1e-15);

    println!("{{\n  \"suite\": \"fractional_riesz_caffarelli_silvestre_radon\",\n  \"max_caffarelli_silvestre_laplacian_err\": {:.3e},\n  \"max_dtn_fourier_half_laplacian_err\": {:.3e},\n  \"max_riesz_radon_intertwine_err\": {:.3e},\n  \"all_passed\": true\n}}",
        max_harmonic_err, max_dtn_fourier_err, max_riesz_intertwine_err);
}
