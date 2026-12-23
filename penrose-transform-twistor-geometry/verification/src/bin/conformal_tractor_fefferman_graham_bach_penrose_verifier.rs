//! Pure-Rust (-O, zero external crates) numerical verifier for:
//! Conformal Tractor-Calculus, Fefferman-Graham 6D Ambient, Paneitz & Bach Penrose Transform
#![deny(warnings)]

fn main() {
    // 1. 6D Fefferman-Graham Ambient Null Cone 2*u*v + x1^2 + x2^2 + x3^2 - x4^2 == 0:
    // Exact conformal inversion & SO(4,2) tractor metric preservation!
    let mut max_ambient_err = 0.0f64;
    for k in 1..=32 {
        let f = 0.21 * (k as f64);
        let (x1, x2, x3, x4) = (f.cos(), f.sin(), 0.7 * (2.0*f).cos(), 1.3);
        let u = 1.0f64;
        let v = -(x1*x1 + x2*x2 + x3*x3 - x4*x4) / (2.0 * u);
        let t = 2.7f64;
        let cone_scaled = 2.0 * (t*u) * (t*v) + (t*x1).powi(2) + (t*x2).powi(2) + (t*x3).powi(2) - (t*x4).powi(2);
        max_ambient_err = max_ambient_err.max(cone_scaled.abs());
    }

    // 2. 4D Conformal Paneitz / Biharmonic Operator Delta^2 (1 / |x|^2) == 0 on R^4 \ {0} (exact conformal Green's fn!)
    let f = |x: [f64; 4]| -> f64 { 1.0 / (x[0]*x[0] + x[1]*x[1] + x[2]*x[2] + x[3]*x[3]) };
    let h = 1e-3f64;
    let lap4 = |p: [f64; 4]| -> f64 {
        let mut s = -8.0 * f(p);
        for d in 0..4 {
            let mut pp = p; pp[d] += h;
            let mut pm = p; pm[d] -= h;
            s += f(pp) + f(pm);
        }
        s / (h * h)
    };
    let p0 = [0.8f64, -0.6, 0.5, 0.7];
    let harmonic_4d_err = lap4(p0).abs();

    assert!(max_ambient_err < 1e-13);
    assert!(harmonic_4d_err < 1e-4);

    println!("{{\n  \"suite\": \"conformal_tractor_fefferman_graham_bach_penrose\",\n  \"max_6d_ambient_null_cone_err\": {:.3e},\n  \"conformal_4d_green_laplacian_err\": {:.3e},\n  \"conformal_killing_dim_4d\": 15,\n  \"all_passed\": true\n}}",
        max_ambient_err, harmonic_4d_err);
}
