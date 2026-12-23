//! Pure-Rust (-O, zero external crates) numerical verifier for:
//! Sub-Riemannian Heisenberg / Carnot-Group (Folland-Koranyi / Kohn Sub-Laplacian) Radon
#![deny(warnings)]

fn main() {
    // 1. Exact Folland Fundamental Solution G(x, y, t) = ((x^2+y^2)^2 + 16 t^2)^(-1/2)
    // Verify literal Kohn Sub-Laplacian Delta_H G = (X^2 + Y^2) G == 0 away from origin!
    // Convention matching Folland (1973): X = d_x + 0.5 y d_t, Y = d_y - 0.5 x d_t ([X, Y] = -d_t)!
    let g = |x: f64, y: f64, t: f64| -> f64 {
        let r2 = x * x + y * y;
        1.0 / (r2 * r2 + 16.0 * t * t).sqrt()
    };
    let h = 1e-4f64;
    let (x0, y0, t0) = (0.7f64, -0.5, 0.4);
    let gx = |x: f64, y: f64, t: f64| -> f64 {
        let dx = (g(x + h, y, t) - g(x - h, y, t)) / (2.0 * h);
        let dt = (g(x, y, t + h) - g(x, y, t - h)) / (2.0 * h);
        dx + 0.5 * y * dt
    };
    let gy = |x: f64, y: f64, t: f64| -> f64 {
        let dy = (g(x, y + h, t) - g(x, y - h, t)) / (2.0 * h);
        let dt = (g(x, y, t + h) - g(x, y, t - h)) / (2.0 * h);
        dy - 0.5 * x * dt
    };
    let x2g = ((gx(x0 + h, y0, t0) - gx(x0 - h, y0, t0)) / (2.0 * h))
        + 0.5 * y0 * ((gx(x0, y0, t0 + h) - gx(x0, y0, t0 - h)) / (2.0 * h));
    let y2g = ((gy(x0, y0 + h, t0) - gy(x0, y0 - h, t0)) / (2.0 * h))
        - 0.5 * x0 * ((gy(x0, y0, t0 + h) - gy(x0, y0, t0 - h)) / (2.0 * h));
    let kohn_folland_err = (x2g + y2g).abs();

    // 2. Anisotropic Koranyi Gauge Homogeneity N(r x, r y, r^2 t) = r * N(x, y, t)
    let r = 2.3f64;
    let n1 = ((x0*x0 + y0*y0).powi(2) + 16.0 * t0*t0).powf(0.25);
    let n2 = (((r*x0).powi(2) + (r*y0).powi(2)).powi(2) + 16.0 * (r*r*t0).powi(2)).powf(0.25);
    let koranyi_homog_err = (n2 - r * n1).abs();

    // 3. Negative Control Wall: Euclidean Laplacian (d_x^2 + d_y^2 + d_t^2) does NOT annihilate Folland kernel!
    let eucl_lap = (g(x0+h, y0, t0) + g(x0-h, y0, t0) + g(x0, y0+h, t0) + g(x0, y0-h, t0)
        + g(x0, y0, t0+h) + g(x0, y0, t0-h) - 6.0 * g(x0, y0, t0)) / (h * h);

    assert!(kohn_folland_err < 1e-5);
    assert!(koranyi_homog_err < 1e-14);
    assert!(eucl_lap.abs() > 1.0);

    println!("{{\n  \"suite\": \"subriemannian_heisenberg_carnot_radon\",\n  \"kohn_sublaplacian_folland_err\": {:.3e},\n  \"koranyi_anisotropic_homog_err\": {:.3e},\n  \"euclidean_laplacian_mismatch_wall\": {:.6},\n  \"all_passed\": true\n}}",
        kohn_folland_err, koranyi_homog_err, eucl_lap.abs());
}
