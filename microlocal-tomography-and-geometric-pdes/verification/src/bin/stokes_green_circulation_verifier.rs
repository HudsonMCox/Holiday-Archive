// Pure-Rust exact numerical oracle for Wave-14 Batch 1 (Suite 157):
// Green-Stokes Circulation Theorem, Conservative Path Independence & Aharonov-Bohm Punctured-Plane Wall
// Zero external crates; compiles with `rustc -O`.

use std::f64::consts::PI;

// Smooth non-conservative vector field F(x,y) = (x^2 y - y^3, x^3 + 2 x y^2)
// Curl: dF_y/dx - dF_x/dy = (3x^2 + 2y^2) - (x^2 - 3y^2) = 2x^2 + 5y^2
fn field_f(x: f64, y: f64) -> (f64, f64) {
    (x * x * y - y * y * y, x * x * x + 2.0 * x * y * y)
}

fn curl_f(x: f64, y: f64) -> f64 {
    2.0 * x * x + 5.0 * y * y
}

// Conservative gradient field G(x,y) = grad(phi), phi(x,y) = exp(0.3*x)*cos(y) + x^2*y
fn grad_phi(x: f64, y: f64) -> (f64, f64) {
    (0.3 * (0.3 * x).exp() * y.cos() + 2.0 * x * y, -(0.3 * x).exp() * y.sin() + x * x)
}

// Punctured-plane Aharonov-Bohm / vortex 1-form: omega = (-y dx + x dy) / (x^2 + y^2)
fn vortex_field(x: f64, y: f64) -> (f64, f64) {
    let r2 = x * x + y * y;
    (-y / r2, x / r2)
}

fn line_integral_ellipse<F>(a: f64, b: f64, cx: f64, cy: f64, n: usize, f: F) -> f64
where
    F: Fn(f64, f64) -> (f64, f64),
{
    let dt = 2.0 * PI / (n as f64);
    let mut sum = 0.0;
    for k in 0..n {
        let t = (k as f64) * dt;
        let x = cx + a * t.cos();
        let y = cy + b * t.sin();
        let dx = -a * t.sin();
        let dy = b * t.cos();
        let (fx, fy) = f(x, y);
        sum += (fx * dx + fy * dy) * dt;
    }
    sum
}

fn main() {
    // 1. Green-Stokes on ellipse (x/a)^2 + (y/b)^2 <= 1, a=1.6, b=0.9
    // Analytic area integral of curl_f = 2x^2 + 5y^2 over ellipse:
    // int_E x^2 dA = pi * a^3 * b / 4, int_E y^2 dA = pi * a * b^3 / 4
    // => exact = pi * a * b * (2*a^2 + 5*b^2) / 4
    let a = 1.6_f64;
    let b = 0.9_f64;
    let exact_stokes = PI * a * b * (2.0 * a * a + 5.0 * b * b) / 4.0;
    let circ_ellipse = line_integral_ellipse(a, b, 0.0, 0.0, 2048, field_f);
    let stokes_err = (circ_ellipse - exact_stokes).abs();

    // Also verify via polar-elliptic numerical 2D quadrature of curl_f
    let nr = 1000;
    let nt = 256;
    let dr = 1.0 / (nr as f64);
    let dt = 2.0 * PI / (nt as f64);
    let mut area_int = 0.0;
    for ir in 0..nr {
        let r = (ir as f64 + 0.5) * dr;
        for it in 0..nt {
            let t = (it as f64) * dt;
            let x = a * r * t.cos();
            let y = b * r * t.sin();
            area_int += curl_f(x, y) * (a * b * r) * dr * dt;
        }
    }
    let quad_err = (area_int - exact_stokes).abs();

    // 2. Conservative gradient field: circulation vanishes identically on any closed loop
    let cons_circ = line_integral_ellipse(1.4, 0.8, 0.3, -0.2, 2048, grad_phi);

    // 3. Green's theorem on annulus R_in=0.7 <= r <= R_out=1.8:
    // outer_circ - inner_circ == int_annulus (2x^2 + 5y^2) dA = pi * (7/4) * (R_out^4 - R_in^4)
    let r_in = 0.7_f64;
    let r_out = 1.8_f64;
    let annulus_boundary = line_integral_ellipse(r_out, r_out, 0.0, 0.0, 2048, field_f)
        - line_integral_ellipse(r_in, r_in, 0.0, 0.0, 2048, field_f);
    let annulus_exact = PI * 1.75 * (r_out.powi(4) - r_in.powi(4));
    let annulus_err = (annulus_boundary - annulus_exact).abs();

    // 4. Honest Topological Failure Wall: Aharonov-Bohm / punctured-plane vortex 1-form
    // Locally curl-free everywhere on R^2 \ {0}:
    let mut max_local_curl = 0.0_f64;
    let h = 1e-6;
    for k in 0..16 {
        let th = 2.0 * PI * (k as f64) / 16.0;
        let x = 1.3 * th.cos();
        let y = 1.3 * th.sin();
        let dfy_dx = (vortex_field(x + h, y).1 - vortex_field(x - h, y).1) / (2.0 * h);
        let dfx_dy = (vortex_field(x, y + h).0 - vortex_field(x, y - h).0) / (2.0 * h);
        max_local_curl = max_local_curl.max((dfy_dx - dfx_dy).abs());
    }
    // Loop NOT enclosing origin: circulation = 0
    let vortex_outside = line_integral_ellipse(0.5, 0.4, 2.0, 0.3, 2048, vortex_field);
    // Loop ENCLOSING origin (arbitrary off-center ellipse): circulation = 2*pi != 0!
    let vortex_enclosing = line_integral_ellipse(1.5, 0.8, 0.4, -0.2, 2048, vortex_field);
    let vortex_2pi_err = (vortex_enclosing - 2.0 * PI).abs();

    assert!(stokes_err < 1e-12, "stokes_err={}", stokes_err);
    assert!(quad_err < 1e-5, "quad_err={}", quad_err);
    assert!(cons_circ.abs() < 1e-13, "cons_circ={}", cons_circ);
    assert!(annulus_err < 1e-12, "annulus_err={}", annulus_err);
    assert!(max_local_curl < 1e-9, "max_local_curl={}", max_local_curl);
    assert!(vortex_outside.abs() < 1e-12, "vortex_outside={}", vortex_outside);
    assert!(vortex_2pi_err < 1e-12, "vortex_2pi_err={}", vortex_2pi_err);

    println!(
        "STOKES_GREEN_CIRCULATION_ORACLE PASS | exact_stokes={:.8} stokes_err={:.3e} quad_err={:.3e} cons_circ={:.3e} annulus_err={:.3e} | WALL_AHARONOV_BOHM max_local_curl={:.3e} vortex_outside={:.3e} vortex_enclosing={:.8} vortex_2pi_err={:.3e}",
        exact_stokes, stokes_err, quad_err, cons_circ, annulus_err, max_local_curl, vortex_outside, vortex_enclosing, vortex_2pi_err
    );
}
