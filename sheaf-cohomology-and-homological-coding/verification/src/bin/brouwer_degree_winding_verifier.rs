// Pure-Rust exact numerical oracle for Wave-16 Batch 1 (Suite 171):
// Topological Winding Number, Rouche Fundamental Theorem of Algebra & Origin-Crossing Jump Wall
// Zero external crates; compiles with `rustc -O`.

use std::f64::consts::PI;

fn winding_number<F>(n_pts: usize, gamma: F) -> f64
where
    F: Fn(f64) -> (f64, f64),
{
    let dt = 2.0 * PI / (n_pts as f64);
    let mut sum = 0.0;
    for k in 0..n_pts {
        let t = (k as f64) * dt;
        let (x, y) = gamma(t);
        let h = 1e-6;
        let (xp, yp) = gamma(t + h);
        let (xm, ym) = gamma(t - h);
        let dx = (xp - xm) / (2.0 * h);
        let dy = (yp - ym) / (2.0 * h);
        let r2 = x * x + y * y;
        sum += ((x * dy - y * dx) / r2) * dt;
    }
    sum / (2.0 * PI)
}

fn c_pow(re: f64, im: f64, n: i32) -> (f64, f64) {
    let r = re.hypot(im);
    let th = im.atan2(re);
    let rn = r.powi(n);
    let nth = (n as f64) * th;
    (rn * nth.cos(), rn * nth.sin())
}

fn main() {
    // 1. Exact winding numbers of z -> z^n on unit circle for n in {1, 2, 3, -2}
    let w1 = winding_number(1024, |t| c_pow(t.cos(), t.sin(), 1));
    let w2 = winding_number(1024, |t| c_pow(t.cos(), t.sin(), 2));
    let w3 = winding_number(1024, |t| c_pow(t.cos(), t.sin(), 3));
    let wm2 = winding_number(1024, |t| c_pow(t.cos(), t.sin(), -2));
    let max_pow_err = (w1 - 1.0)
        .abs()
        .max((w2 - 2.0).abs())
        .max((w3 - 3.0).abs())
        .max((wm2 + 2.0).abs());

    // 2. Homotopy invariance under strongly eccentric elliptic + harmonic deformation of z^3
    let w3_deformed = winding_number(2048, |t| {
        let rx = (1.8 + 0.3 * (2.0 * t).cos()) * t.cos();
        let ry = (0.7 + 0.2 * (3.0 * t).sin()) * t.sin();
        c_pow(rx, ry, 3)
    });
    let homotopy_err = (w3_deformed - 3.0).abs();

    // 3. Fundamental Theorem of Algebra via Rouche winding jump for p(z) = z^3 - 1:
    // On |z| = 0.5 (inside all 3 roots), W = 0; on |z| = 1.5 (enclosing all 3 roots), W = 3!
    let w_fta_in = winding_number(2048, |t| {
        let (re, im) = c_pow(0.5 * t.cos(), 0.5 * t.sin(), 3);
        (re - 1.0, im)
    });
    let w_fta_out = winding_number(2048, |t| {
        let (re, im) = c_pow(1.5 * t.cos(), 1.5 * t.sin(), 3);
        (re - 1.0, im)
    });
    let fta_jump = w_fta_out - w_fta_in;

    // 4. Honest Topological Failure Wall: Discontinuous Jump Across Singular Origin
    // Circle gamma_c(t) = (c + cos t, sin t) crosses origin at c = 1:
    // For c = 0.99 (< 1): W = +1; for c = 1.01 (> 1): W = 0 -> discontinuous jump of -1.0 across Delta c = 0.02!
    let w_before = winding_number(4096, |t| (0.99 + t.cos(), t.sin()));
    let w_after = winding_number(4096, |t| (1.01 + t.cos(), t.sin()));
    let jump_gap = (w_before - w_after).abs();

    assert!(max_pow_err < 1e-9, "max_pow_err={}", max_pow_err);
    assert!(homotopy_err < 1e-8, "homotopy_err={}", homotopy_err);
    assert!(w_fta_in.abs() < 1e-9);
    assert!((w_fta_out - 3.0).abs() < 1e-9);
    assert!((w_before - 1.0).abs() < 1e-6);
    assert!(w_after.abs() < 1e-6);
    assert!((jump_gap - 1.0).abs() < 1e-6);

    println!(
        "BROUWER_DEGREE_WINDING_ORACLE PASS | max_pow_err={:.3e} homotopy_err={:.3e} w_fta_in={:.3e} w_fta_out={:.6} fta_jump={:.6} | WALL_ORIGIN_JUMP w_before={:.6} w_after={:.3e} jump_gap={:.6}",
        max_pow_err, homotopy_err, w_fta_in, w_fta_out, fta_jump, w_before, w_after, jump_gap
    );
}
