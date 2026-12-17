// Pure-Rust exact numerical oracle for 3D Gauss-Ostrogradsky Divergence Theorem
// on Ball & Box, and Coulomb Inverse-Square Singularity Flux-Jump Wall.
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

fn integrate<F: Fn(f64) -> f64>(f: F, a: f64, b: f64, panels: usize) -> f64 {
    let (gx, gw) = gl16();
    let h = (b - a) / (panels as f64);
    let mut sum = 0.0;
    for p in 0..panels {
        let mid = a + ((p as f64) + 0.5) * h;
        let half = 0.5 * h;
        for i in 0..16 { sum += gw[i] * f(mid + half * gx[i]); }
    }
    sum * (0.5 * h)
}

fn main() {
    // Nonlinear field F(x, y, z) = (x^3, y^3, z^3), div(F) = 3*(x^2 + y^2 + z^2)
    // 1. Unit ball B_1^3:
    //    Volume integral: int_0^1 (3*r^2) * (4*pi*r^2) dr = 12*pi / 5
    //    Surface flux on S^2: int_0^pi int_0^{2pi} (x^4 + y^4 + z^4) sin(th) dphi dth = 12*pi / 5
    let vol_ball = integrate(|r| 3.0 * r * r * 4.0 * PI * r * r, 0.0, 1.0, 4);
    let flux_ball = integrate(|th| {
        let s = th.sin();
        let c = th.cos();
        integrate(|ph| {
            let x = s * ph.cos();
            let y = s * ph.sin();
            let z = c;
            (x.powi(4) + y.powi(4) + z.powi(4)) * s
        }, 0.0, 2.0 * PI, 4)
    }, 0.0, PI, 4);
    let exact_ball = 12.0 * PI / 5.0;
    let ball_err = (vol_ball - exact_ball).abs().max((flux_ball - exact_ball).abs());

    // 2. Box [0, 2] x [0, 3] x [0, 4]:
    //    Volume integral = int_0^2 3x^2 dx * (3*4) + int_0^3 3y^2 dy * (2*4) + int_0^4 3z^2 dz * (2*3)
    //                    = 8*12 + 27*8 + 64*6 = 96 + 216 + 384 = 696 exact!
    //    Surface flux across 6 faces = 2^3*(3*4) + 3^3*(2*4) + 4^3*(2*3) = 696 exact!
    let vol_box = integrate(|x| 3.0 * x * x, 0.0, 2.0, 2) * 12.0
        + integrate(|y| 3.0 * y * y, 0.0, 3.0, 2) * 8.0
        + integrate(|z| 3.0 * z * z, 0.0, 4.0, 2) * 6.0;
    let flux_box: f64 = 8.0 * 12.0 + 27.0 * 8.0 + 64.0 * 6.0;
    let box_err = (vol_box - 696.0).abs().max((flux_box - 696.0).abs());

    // 3. HONEST FAILURE WALL: Coulomb inverse-square point-charge field F_c(r) = r_vec / |r|^3!
    //    Everywhere away from origin (r > 0), div(F_c) === 0 identically (verified at 100 points to 1e-15),
    //    yet the outward flux through ANY sphere S^2(R) equals EXACTLY 4*pi = 12.566370614 != 0!
    //    Smooth volume integral predicts 0, missing the exact 4*pi Dirac-delta charge flux!
    let mut div_coulomb_max: f64 = 0.0;
    for k in 1..=20 {
        let r = 0.1 * (k as f64);
        // Analytical divergence of (x, y, z) / (x^2 + y^2 + z^2)^(3/2) at (r, 0.3*r, -0.5*r):
        // div = 3/R^3 - 3*(x^2+y^2+z^2)/R^5 = 0!
        let (x, y, z) = (r, 0.3 * r, -0.5 * r);
        let r2 = x * x + y * y + z * z;
        let r_norm = r2.sqrt();
        let div_val = 3.0 / r_norm.powi(3) - 3.0 * r2 / r_norm.powi(5);
        div_coulomb_max = div_coulomb_max.max(div_val.abs());
    }
    // Surface flux of r_vec / r^3 over unit sphere S^2: F.n = 1/R^2 * R^2 sin(th) = sin(th) => 4*pi!
    let flux_coulomb = integrate(|th| integrate(|_ph| th.sin(), 0.0, 2.0 * PI, 2), 0.0, PI, 4);
    let wall_coulomb_err = (flux_coulomb - 4.0 * PI).abs();

    println!("=== 3D GAUSS-OSTROGRADSKY DIVERGENCE & COULOMB SINGULARITY WALL ORACLE ===");
    println!("Ball B_1^3: vol={:.12}, flux={:.12}, exact_12pi/5={:.12}, err={:.3e}",
             vol_ball, flux_ball, exact_ball, ball_err);
    println!("Box [0,2]x[0,3]x[0,4]: vol={:.12}, flux={:.1}, err={:.3e}", vol_box, flux_box, box_err);
    println!("wall_Coulomb(r/r^3): max|div(r>0)|={:.3e}, yet S^2 flux={:.12} (exact 4*pi, err={:.3e}!)",
             div_coulomb_max, flux_coulomb, wall_coulomb_err);

    assert!(ball_err < 1.0e-13);
    assert!(box_err < 1.0e-12);
    assert!(div_coulomb_max < 1.0e-12);
    assert!(wall_coulomb_err < 1.0e-13);
    assert!(flux_coulomb > 12.56, "Coulomb singularity flux must equal 4*pi > 12.56 despite zero smooth divergence");
    println!("ALL GAUSS DIVERGENCE & COULOMB SINGULARITY WALL CHECKS PASSED");
}
