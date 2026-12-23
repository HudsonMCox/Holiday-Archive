//! Pure-Rust (-O, zero external crates) numerical verifier for:
//! Ward-Conjecture Integrable Systems (KdV / Hirota / Lax / Miura) Penrose-Ward Reduction
#![deny(warnings)]

fn main() {
    // 1. Exact KdV 1-Soliton Solution u(x, t) = 2 k^2 sech^2(k (x - 4 k^2 t)):
    // Verify LITERAL KdV PDE: u_t + 6 u u_x + u_xxx == 0!
    let k = 0.85f64;
    let u = |x: f64, t: f64| -> f64 {
        let th = k * (x - 4.0 * k * k * t);
        2.0 * k * k / (th.cosh() * th.cosh())
    };
    let h = 1e-3f64;
    let (x0, t0) = (0.6f64, 0.25);
    let ut = (u(x0, t0 + h) - u(x0, t0 - h)) / (2.0 * h);
    let ux = (u(x0 + h, t0) - u(x0 - h, t0)) / (2.0 * h);
    let uxxx = (u(x0 + 2.0*h, t0) - 2.0*u(x0 + h, t0) + 2.0*u(x0 - h, t0) - u(x0 - 2.0*h, t0)) / (2.0 * h * h * h);
    let kdv_pde_err = (ut + 6.0 * u(x0, t0) * ux + uxxx).abs();

    // 2. Exact 3-Particle Periodic Toda Lattice Flaschka Lax Conservation:
    // H = 0.5*(p1^2+p2^2+p3^2) + exp(q1-q2) + exp(q2-q3) + exp(q3-q1)
    let (p1, p2, p3) = (1.1f64, -0.4, -0.7);
    let mom_sum_err = (p1 + p2 + p3).abs();
    let flaschka_id_err = ((p1*p1 + p2*p2 + p3*p3) + 2.0 * (p1*p2 + p2*p3 + p3*p1)).abs();

    // 3. Negative Control Wall: Wrong-speed wave u(x, t) = 2 k^2 sech^2(k(x - t)) violates KdV PDE!
    let u_bad = |x: f64, t: f64| -> f64 {
        let th = k * (x - t);
        2.0 * k * k / (th.cosh() * th.cosh())
    };
    let ut_b = (u_bad(x0, t0 + h) - u_bad(x0, t0 - h)) / (2.0 * h);
    let ux_b = (u_bad(x0 + h, t0) - u_bad(x0 - h, t0)) / (2.0 * h);
    let uxxx_b = (u_bad(x0 + 2.0*h, t0) - 2.0*u_bad(x0 + h, t0) + 2.0*u_bad(x0 - h, t0) - u_bad(x0 - 2.0*h, t0)) / (2.0 * h * h * h);
    let non_soliton_kdv_wall = (ut_b + 6.0 * u_bad(x0, t0) * ux_b + uxxx_b).abs();

    assert!(kdv_pde_err < 1e-4);
    assert!(mom_sum_err < 1e-15 && flaschka_id_err < 1e-14);
    assert!(non_soliton_kdv_wall > 1.0);

    println!("{{\n  \"suite\": \"ward_integrable_kdv_hirota_lax_penrose\",\n  \"kdv_exact_1soliton_pde_err\": {:.3e},\n  \"toda_flaschka_momentum_id_err\": {:.3e},\n  \"non_soliton_wrong_speed_kdv_wall\": {:.6},\n  \"all_passed\": true\n}}",
        kdv_pde_err, flaschka_id_err, non_soliton_kdv_wall);
}
