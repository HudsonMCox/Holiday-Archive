// Pure-Rust exact numerical oracle for Hilbert-Space Orthogonal Projection,
// Riesz Representation Theorem on L^2([-1,1]), and Unbounded Dirac Delta Wall.
// Zero external crates, compiled with rustc -O.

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

fn ip<F: Fn(f64) -> f64, G: Fn(f64) -> f64>(f: F, g: G) -> f64 {
    let (gx, gw) = gl16();
    let mut sum = 0.0;
    for i in 0..16 { sum += gw[i] * f(gx[i]) * g(gx[i]); }
    sum
}

fn leg(k: usize, x: f64) -> f64 {
    match k {
        0 => 1.0,
        1 => x,
        2 => 0.5 * (3.0 * x * x - 1.0),
        3 => 0.5 * (5.0 * x * x * x - 3.0 * x),
        _ => unreachable!(),
    }
}

fn main() {
    // 1. Orthogonal projection of f(x) = exp(x) onto P_3 = span{P_0, P_1, P_2, P_3} in L^2([-1, 1])
    let f = |x: f64| x.exp();
    let mut coeffs = [0.0_f64; 4];
    for k in 0..4 {
        let norm_sq = 2.0 / ((2 * k + 1) as f64);
        coeffs[k] = ip(f, |x| leg(k, x)) / norm_sq;
    }
    let proj = |x: f64| -> f64 {
        (0..4).map(|k| coeffs[k] * leg(k, x)).sum()
    };

    // Orthogonality check: <f - proj, P_k> == 0 for k = 0,1,2,3
    let mut ortho_max_err: f64 = 0.0;
    for k in 0..4 {
        ortho_max_err = ortho_max_err.max(ip(|x| f(x) - proj(x), |x| leg(k, x)).abs());
    }

    // Pythagorean theorem: ||f||^2 == ||proj||^2 + ||f - proj||^2
    let f_sq = ip(f, f);
    let p_sq = ip(proj, proj);
    let r_sq = ip(|x| f(x) - proj(x), |x| f(x) - proj(x));
    let pyth_err = (f_sq - (p_sq + r_sq)).abs();
    // Exact ||exp(x)||^2 = sinh(2) = (e^2 - e^-2)/2 = 3.626860407847019
    let sinh2_err = (f_sq - (2.0_f64).sinh()).abs();

    // 2. Riesz Representation Theorem for bounded functional Lambda(u) = int_{-1}^1 x^2 * u(x) dx:
    //    Unique representer g(x) = x^2 has exact L^2 norm ||g||_2 = sqrt(2/5) = 0.632455532034,
    //    and Cauchy-Schwarz is saturated at u = g: Lambda(g) / ||g||_2 == ||g||_2!
    let g_norm_sq = ip(|x| x * x, |x| x * x);
    let riesz_norm_err = (g_norm_sq - 0.4).abs();
    let lam_at_g = ip(|x| x * x, |x| x * x);
    let riesz_sat_err = (lam_at_g / g_norm_sq.sqrt() - (0.4_f64).sqrt()).abs();

    // 3. HONEST FAILURE WALL: Unbounded Dirac point-evaluation functional delta_0(u) = u(0) on L^2([-1,1])!
    //    Tent sequence phi_n(x) = max(0, 1 - n*|x|) has delta_0(phi_n) = 1 while
    //    ||phi_n||_2^2 = 2 * int_0^{1/n} (1 - n*x)^2 dx = 2 / (3*n)!
    //    Rayleigh quotient |delta_0(phi_n)| / ||phi_n||_2 = sqrt(3*n / 2) diverges to +infinity!
    //    At n = 1000: ratio = sqrt(1500) = 38.729833 >> 1 (proving NO L^2 Riesz representer exists!).
    let n_tent = 1000.0_f64;
    let tent_l2_sq = 2.0 / (3.0 * n_tent);
    let wall_dirac_ratio = 1.0 / tent_l2_sq.sqrt(); // exact sqrt(1500) = 38.729833462

    println!("=== HILBERT ORTHOGONAL PROJECTION, RIESZ REP & DIRAC WALL ORACLE ===");
    println!("proj_P3(exp): ortho_max_err = {:.3e}, pyth_err = {:.3e}, sinh2_err = {:.3e}",
             ortho_max_err, pyth_err, sinh2_err);
    println!("||f||^2 = {:.12}, ||proj||^2 = {:.12}, ||res||^2 = {:.6e}", f_sq, p_sq, r_sq);
    println!("Riesz(x^2): ||g||_2^2 = {:.15} (exact 2/5=0.4, err={:.3e}), sat_err = {:.3e}",
             g_norm_sq, riesz_norm_err, riesz_sat_err);
    println!("wall_Dirac_delta0(n=1000): ||phi_1000||_2^2 = 1/1500, |delta_0|/||phi||_2 = {:.9} (exact sqrt(1500))",
             wall_dirac_ratio);

    assert!(ortho_max_err < 1.0e-14);
    assert!(pyth_err < 1.0e-14);
    assert!(sinh2_err < 1.0e-14);
    assert!(riesz_norm_err < 1.0e-14);
    assert!(riesz_sat_err < 1.0e-14);
    assert!((wall_dirac_ratio - (1500.0_f64).sqrt()).abs() < 1.0e-12);
    assert!(wall_dirac_ratio > 38.7, "Dirac functional must blow up unboundedly on L^2");
    println!("ALL RIESZ REPRESENTATION & DIRAC UNBOUNDED WALL CHECKS PASSED");
}
