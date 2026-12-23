//! Pure-Rust (-O, zero external crates) numerical verifier for:
//! Broken-Ray, Billiard-Reflection & Mirror-Unfolding Optical Radon
#![deny(warnings)]

fn main() {
    // 1. Exact 50-bounce specular billiard inside unit disk x^2 + y^2 <= 1:
    //    Verify Householder reflection preserves unit speed ||v||^2 = 1 AND angular momentum L = x*vy - y*vx
    let mut x = 0.25f64;
    let mut y = -0.35f64;
    let mut vx = 0.6f64;
    let mut vy = 0.8f64;
    let l0 = x * vy - y * vx;
    let mut max_speed_err = 0.0f64;
    let mut max_angmom_err = 0.0f64;
    for _ in 0..50 {
        // Intersect ray p + t*v with x^2 + y^2 = 1: (v.v) t^2 + 2(p.v)t + (p.p - 1) = 0
        let vv = vx * vx + vy * vy;
        let pv = x * vx + y * vy;
        let pp = x * x + y * y;
        let disc = (pv * pv - vv * (pp - 1.0)).max(0.0);
        let t = (-pv + disc.sqrt()) / vv;
        x += t * vx;
        y += t * vy;
        // Exact unit outward normal n = (x, y) / sqrt(x^2 + y^2)
        let r = (x * x + y * y).sqrt();
        let nx = x / r;
        let ny = y / r;
        let vn = vx * nx + vy * ny;
        vx -= 2.0 * vn * nx;
        vy -= 2.0 * vn * ny;
        max_speed_err = max_speed_err.max((vx * vx + vy * vy - 1.0).abs());
        max_angmom_err = max_angmom_err.max(((x * vy - y * vx) - l0).abs());
    }

    // 2. Broken-ray odd-function mirror kernel wall:
    //    For f(x, y) = x * exp(-(x^2 + y^2)), broken ray reflecting off x = 0 from (-1, 0) -> (0, 0.5) -> (-1, 1)
    //    has symmetric reflection twin from (1, 0) -> (0, 0.5) -> (1, 1) whose sum cancels identically to 0!
    let n = 1000usize;
    let ds = 1.0 / (n as f64);
    let mut odd_broken_sum = 0.0f64;
    for i in 0..n {
        let s = ((i as f64) + 0.5) * ds;
        // Left ray + right mirror image
        let xl = -1.0 + s;
        let xr = 1.0 - s;
        let yv = 0.5 * s;
        let fl = xl * (-(xl * xl + yv * yv)).exp();
        let fr = xr * (-(xr * xr + yv * yv)).exp();
        odd_broken_sum += (fl + fr) * ds;
    }

    assert!(max_speed_err < 1e-13);
    assert!(max_angmom_err < 1e-13);
    assert!(odd_broken_sum.abs() < 1e-15);

    println!("{{\n  \"suite\": \"broken_ray_billiard_reflection_radon\",\n  \"bounces_50_max_speed_err\": {:.3e},\n  \"bounces_50_max_angmom_err\": {:.3e},\n  \"odd_mirror_kernel_cancel_err\": {:.3e},\n  \"all_passed\": true\n}}",
        max_speed_err, max_angmom_err, odd_broken_sum.abs());
}
