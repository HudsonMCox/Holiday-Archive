// Pure-Rust (-O, zero external crates) exact numerical oracle for:
// Wave-3 #6: Willmore Elastic Surface Energy W = int H^2 dA, Conformal Invariance of Round Spheres
// (W = 4 pi), Marques-Neves Clifford Torus Global Minimum (R/r = sqrt(2) => W = 2 pi^2) &
// Strict Suboptimality of Non-Clifford Tori & Prolate Ellipsoids!

use std::f64::consts::PI;

// Exact analytical Willmore integral for a torus of revolution with aspect ratio a = R/r > 1:
// W(a) = (pi^2 * a^2) / sqrt(a^2 - 1), derived from H = (r + R cos v) / (2 r (R + r cos v))?
// Careful! Exact principal curvatures of torus ( (R + r cos v) cos u, (R + r cos v) sin u, r sin v ):
// k1 = 1/r, k2 = cos v / (R + r cos v) => H = 0.5*(k1 + k2) = (R + 2 r cos v) / (2 r (R + r cos v)),
// dA = r (R + r cos v) du dv => H^2 dA = (R + 2 r cos v)^2 / (4 r (R + r cos v)) du dv.
// Integrating u in [0, 2pi] and v in [0, 2pi]:
// W(a) = (pi / 2) * int_0^{2pi} (a + 2 cos v)^2 / (a + cos v) dv = pi^2 * a^2 / sqrt(a^2 - 1)!
// Minimum over a > 1 occurs at d/da [a^2 / sqrt(a^2 - 1)] = 0 => a = sqrt(2) => W_min = 2 pi^2!
fn torus_willmore_quad(a: f64, n: usize) -> f64 {
    let dv = 2.0 * PI / (n as f64);
    let mut s = 0.0f64;
    for i in 0..n {
        let v = (i as f64 + 0.5) * dv;
        let cv = v.cos();
        let num = (a + 2.0 * cv) * (a + 2.0 * cv);
        let den = a + cv;
        s += (num / den) * dv;
    }
    0.5 * PI * s
}

// Willmore energy of a spheroid (x^2 + y^2)/a^2 + z^2/c^2 = 1 via exact meridian quadrature
fn spheroid_willmore_quad(a: f64, c: f64, n: usize) -> f64 {
    // r(t) = a sin t, z(t) = c cos t, t in (0, pi)
    let dt = PI / (n as f64);
    let mut s = 0.0f64;
    for i in 0..n {
        let t = (i as f64 + 0.5) * dt;
        let st = t.sin();
        let ct = t.cos();
        let rp = a * ct;
        let zp = -c * st;
        let rpp = -a * st;
        let zpp = -c * ct;
        let ds = (rp * rp + zp * zp).sqrt();
        // Principal curvatures of surface of revolution:
        // k_meridian = (rp * zpp - zp * rpp) / ds^3
        // k_parallel = -zp / (r * ds)
        let k1 = (rp * zpp - zp * rpp).abs() / (ds * ds * ds);
        let k2 = zp.abs() / (a * st * ds);
        let h_mean = 0.5 * (k1 + k2);
        let da = 2.0 * PI * (a * st) * ds * dt;
        s += h_mean * h_mean * da;
    }
    s
}

fn main() {
    println!("=== WAVE-3 #6 ORACLE: WILLMORE ELASTIC ENERGY, CONFORMAL SPHERE & CLIFFORD TORUS ===");

    // 1. Scale / Conformal Invariance of Round Sphere (W = 4 pi for ALL radii R > 0)
    let w_sp_05 = spheroid_willmore_quad(0.5, 0.5, 4000);
    let w_sp_10 = spheroid_willmore_quad(1.0, 1.0, 4000);
    let w_sp_30 = spheroid_willmore_quad(3.0, 3.0, 4000);
    let target_sp = 4.0 * PI;
    let max_sp_err = (w_sp_05 - target_sp).abs().max((w_sp_10 - target_sp).abs()).max((w_sp_30 - target_sp).abs());
    let w_ellip = spheroid_willmore_quad(1.0, 2.5, 4000);
    println!(
        "[1] Sphere Willmore Invariance (R=0.5, 1.0, 3.0): W=4pi={:.12} (max_err={:.3e}) | Prolate Ellipsoid (c=2.5a): W={:.6} (strictly > 4pi by +{:.4}!)",
        target_sp, max_sp_err, w_ellip, w_ellip - target_sp
    );

    // 2. Marques-Neves Clifford Torus Global Minimum (a = R/r = sqrt(2) => W = 2 pi^2 = 19.739208802179)
    let a_cliff = 2.0f64.sqrt();
    let w_cliff_quad = torus_willmore_quad(a_cliff, 4000);
    let w_cliff_exact = 2.0 * PI * PI;
    let w_fat = torus_willmore_quad(1.15, 4000);
    let w_thin = torus_willmore_quad(3.00, 4000);
    let exact_formula = |a: f64| PI * PI * a * a / (a * a - 1.0).sqrt();
    let formula_err = (w_cliff_quad - exact_formula(a_cliff)).abs()
        .max((w_fat - exact_formula(1.15)).abs())
        .max((w_thin - exact_formula(3.00)).abs());
    println!(
        "[2] Clifford Torus (R/r=sqrt(2)): W_quad={:.12} vs 2pi^2={:.12} (err={:.3e}, formula_err={:.3e}) | Fat(1.15)={:.4} (+{:.4}), Thin(3.0)={:.4} (+{:.4})",
        w_cliff_quad, w_cliff_exact, (w_cliff_quad - w_cliff_exact).abs(), formula_err,
        w_fat, w_fat - w_cliff_exact, w_thin, w_thin - w_cliff_exact
    );

    // 3. Honest Self-Intersecting / Degenerate Horn-Torus Wall (a -> 1+ blows up W(a) -> +infty!)
    let w_horn = torus_willmore_quad(1.001, 20000);
    println!(
        "[3] Honest Degenerate Horn-Torus Wall (R/r=1.001 -> 1+): W={:.4} (diverges O(1/sqrt(a-1)) -> +infty!)",
        w_horn
    );
}
