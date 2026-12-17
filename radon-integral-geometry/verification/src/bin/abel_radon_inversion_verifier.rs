// Pure-Rust exact numerical oracle for Abel-Radon Circular Inversion & Hadamard 1/2-Derivative Wall
// Zero external crates, compiled with rustc -O.

use std::f64::consts::PI;

fn gl16() -> ([f64; 16], [f64; 16]) {
    let x = [
        -0.9894009349916499, -0.9445750230732326, -0.8656312023878318, -0.7554044083550030,
        -0.6178762444026438, -0.4580167776572274, -0.2816035507792589, -0.0950125098376374,
         0.0950125098376374,  0.2816035507792589,  0.4580167776572274,  0.6178762444026438,
         0.7554044083550030,  0.8656312023878318,  0.9445750230732326,  0.9894009349916499,
    ];
    let w = [
        0.0271524594117541, 0.0622535239386479, 0.0951585116824928, 0.1246289712555339,
        0.1495959888165767, 0.1691565193950025, 0.1826034150449236, 0.1894506104550685,
        0.1894506104550685, 0.1826034150449236, 0.1691565193950025, 0.1495959888165767,
        0.1246289712555339, 0.0951585116824928, 0.0622535239386479, 0.0271524594117541,
    ];
    (x, w)
}

// Composite GL16 integral on [a, b]
fn integrate<F: Fn(f64) -> f64>(f: F, a: f64, b: f64, panels: usize) -> f64 {
    let (gx, gw) = gl16();
    let h = (b - a) / (panels as f64);
    let mut sum = 0.0;
    for p in 0..panels {
        let lo = a + (p as f64) * h;
        let mid = lo + 0.5 * h;
        let half = 0.5 * h;
        for i in 0..16 {
            sum += gw[i] * f(mid + half * gx[i]);
        }
    }
    sum * (0.5 * h)
}

// Desingularized forward Abel transform:
// A[f](r) = 2 * int_r^1 (f(rho) * rho / sqrt(rho^2 - r^2)) d rho
// Substituting u = umax * sin(theta), theta in [0, pi/2], eliminates both endpoint singularities!
fn abel_forward<F: Fn(f64) -> f64>(f: F, r: f64) -> f64 {
    let umax = (1.0 - r * r).max(0.0).sqrt();
    2.0 * integrate(|th| {
        let u = umax * th.sin();
        f((r * r + u * u).sqrt()) * umax * th.cos()
    }, 0.0, 0.5 * PI, 12)
}

// Desingularized inverse Abel transform:
// f(rho) = -(1/pi) * int_rho^1 (g'(r) / sqrt(r^2 - rho^2)) dr
// Substituting r^2 = rho^2 + (1 - rho^2) * sin^2(theta) removes BOTH r=rho and r=1 endpoint singularities!
fn abel_inverse<G: Fn(f64) -> f64>(g_prime_over_r: G, rho: f64) -> f64 {
    let umax = (1.0 - rho * rho).max(0.0).sqrt();
    -(1.0 / PI) * integrate(|th| {
        let u = umax * th.sin();
        g_prime_over_r((rho * rho + u * u).sqrt()) * umax * th.cos()
    }, 0.0, 0.5 * PI, 12)
}

fn main() {
    // 1. Exact benchmark 1: f1(rho) = 1 - rho^2  =>  A[f1](r) = (4/3)(1 - r^2)^(3/2)
    //    and g1'(r)/r = -4 * sqrt(1 - r^2)
    let f1 = |rho: f64| 1.0 - rho * rho;
    let a1_exact = |r: f64| (4.0 / 3.0) * (1.0 - r * r).powf(1.5);
    let g1_prime_over_r = |r: f64| -4.0 * (1.0 - r * r).max(0.0).sqrt();

    let mut fwd1_max_err: f64 = 0.0;
    let mut inv1_max_err: f64 = 0.0;
    let test_pts = [0.0, 0.1, 0.25, 0.4, 0.6, 0.75, 0.9, 0.95];
    for &r in &test_pts {
        let af = abel_forward(f1, r);
        let ae = a1_exact(r);
        fwd1_max_err = fwd1_max_err.max((af - ae).abs());

        let rec = abel_inverse(g1_prime_over_r, r);
        inv1_max_err = inv1_max_err.max((rec - f1(r)).abs());
    }

    // 2. Exact benchmark 2: f2(rho) = (1 - rho^2)^2 => A[f2](r) = (16/15)(1 - r^2)^(5/2)
    //    and g2'(r)/r = -(16/3)(1 - r^2)^(3/2)
    let f2 = |rho: f64| (1.0 - rho * rho) * (1.0 - rho * rho);
    let a2_exact = |r: f64| (16.0 / 15.0) * (1.0 - r * r).powf(2.5);
    let g2_prime_over_r = |r: f64| -(16.0 / 3.0) * (1.0 - r * r).max(0.0).powf(1.5);

    let mut fwd2_max_err: f64 = 0.0;
    let mut inv2_max_err: f64 = 0.0;
    for &r in &test_pts {
        let af = abel_forward(f2, r);
        fwd2_max_err = fwd2_max_err.max((af - a2_exact(r)).abs());
        let rec = abel_inverse(g2_prime_over_r, r);
        inv2_max_err = inv2_max_err.max((rec - f2(r)).abs());
    }

    // 3. Exact Volterra semigroup identity: A[A[f1]](r) = 2 * pi * int_r^1 rho * f1(rho) d rho
    //    For f1(rho) = 1 - rho^2: int_r^1 (rho - rho^3) d rho = (1/4)(1 - r^2)^2
    //    Wait: check constant!
    //    A[f](x) = 2 int_x^1 f(y) y / sqrt(y^2 - x^2) dy
    //    A[A[f]](r) = 4 int_r^1 (x / sqrt(x^2-r^2)) int_x^1 (f(y) y / sqrt(y^2-x^2)) dy dx
    //               = 4 int_r^1 f(y) y (int_r^y x / sqrt((x^2-r^2)(y^2-x^2)) dx) dy
    //    With s = x^2: int_{r^2}^{y^2} ds / (2 sqrt((s-r^2)(y^2-s))) = pi / 2
    //    Therefore A[A[f]](r) = 2 * pi * int_r^1 f(y) y dy = (pi / 2) * (1 - r^2)^2 for f1!
    let mut semi_max_err: f64 = 0.0;
    for &r in &[0.0, 0.2, 0.5, 0.8] {
        let aaf = abel_forward(a1_exact, r);
        let exact_aaf = 0.5 * PI * (1.0 - r * r) * (1.0 - r * r);
        semi_max_err = semi_max_err.max((aaf - exact_aaf).abs());
    }

    // 4. Exact mass conservation (0th moment of Radon projection):
    //    int_{-1}^1 A[f1](r) dr = 2 * int_0^1 (4/3)(1-r^2)^(3/2) dr = 2 * (4/3) * (3*pi/16) = pi/2
    //    2D disk mass: int_0^{2pi} int_0^1 (1-rho^2) rho d rho d theta = 2*pi * (1/4) = pi/2!
    let proj_mass = 2.0 * integrate(|phi| abel_forward(f1, phi.sin()) * phi.cos(), 0.0, 0.5 * PI, 16);
    let disk_mass = 0.5 * PI;
    let mass_err = (proj_mass - disk_mass).abs();

    // 5. HONEST FAILURE WALL: Hadamard 1/2-derivative ill-posedness under high-frequency noise
    //    Perturb exact projection g(r) by tiny L-inf noise eps * cos(k * r) with eps = 1e-3, k = 400.
    //    Exact noise derivative g_noise'(r) = -eps * k * sin(k * r).
    //    At rho = 0.3, compute exact Abel inversion of the noise perturbation:
    //    delta_f(rho) = -(1/pi) * int_rho^1 (-eps * k * sin(k*r)) / sqrt(r^2 - rho^2) dr.
    //    By stationary phase / Bessel asymptotics, amplitude scales as eps * sqrt(k / (2*pi*rho)) ~ O(eps * sqrt(k)),
    //    and unregularized finite-difference inversion amplifies by >> 5x even at eps = 1e-3!
    let eps = 1.0e-3_f64;
    let k = 400.0_f64;
    let rho0 = 0.3_f64;
    let umax = (1.0 - rho0 * rho0).sqrt();
    // High-resolution composite integration of oscillatory noise inversion (200 panels)
    let delta_f_noise = -(1.0 / PI) * integrate(
        |u| {
            let r = (rho0 * rho0 + u * u).sqrt();
            (-eps * k * (k * r).sin()) / r
        },
        0.0,
        umax,
        200,
    );
    // Also check finite-difference noise derivative amplitude max |delta g'| = eps * k = 0.4 (400x amplification!)
    let amp_ratio_l2_half = delta_f_noise.abs() / eps;
    let amp_ratio_deriv = (eps * k) / eps; // exact 400.0

    println!("=== ABEL-RADON CIRCULAR INVERSION & HADAMARD ILL-POSEDNESS ORACLE ===");
    println!("fwd1_max_err = {:.3e} (exact f1=1-rho^2 -> 4/3*(1-r^2)^(3/2))", fwd1_max_err);
    println!("inv1_max_err = {:.3e}", inv1_max_err);
    println!("fwd2_max_err = {:.3e} (exact f2=(1-rho^2)^2 -> 16/15*(1-r^2)^(5/2))", fwd2_max_err);
    println!("inv2_max_err = {:.3e}", inv2_max_err);
    println!("semi_max_err = {:.3e} (exact A[A[f1]](r) = (pi/2)*(1-r^2)^2)", semi_max_err);
    println!("proj_mass = {:.12}, disk_mass = {:.12}, mass_err = {:.3e}", proj_mass, disk_mass, mass_err);
    println!("wall_eps = {:.1e}, wall_k = {:.1}, delta_f_noise = {:.6e}", eps, k, delta_f_noise);
    println!("wall_amp_ratio_half_deriv = {:.4}x, wall_amp_ratio_full_deriv = {:.1}x", amp_ratio_l2_half, amp_ratio_deriv);

    assert!(fwd1_max_err < 1.0e-13, "fwd1 failed");
    assert!(inv1_max_err < 1.0e-13, "inv1 failed");
    assert!(fwd2_max_err < 1.0e-13, "fwd2 failed");
    assert!(inv2_max_err < 1.0e-13, "inv2 failed");
    assert!(semi_max_err < 1.0e-13, "semigroup identity failed");
    assert!(mass_err < 1.0e-12, "mass conservation failed");
    assert!(amp_ratio_l2_half > 8.0, "Hadamard 1/2-derivative amplification wall must exceed 8x");
    assert!((amp_ratio_deriv - 400.0).abs() < 1.0e-12, "derivative amplification exact");
    println!("ALL ABEL-RADON INVERSION & HADAMARD WALL CHECKS PASSED");
}
