// Pure-Rust exact numerical oracle for Prekopa-Leindler Functional Brunn-Minkowski Inequality,
// Exact Gaussian AM-GM Verification, and Non-Log-Concave Bimodal Mixture Failure Wall.
// Zero external crates, compiled with rustc -O.

use std::f64::consts::PI;

fn main() {
    // 1. Prekopa-Leindler Inequality at lambda = 1/2:
    //    If h((x + y)/2) >= sqrt(f(x) * g(y)) for all x, y, then int h >= sqrt(int f * int g)!
    //    Choose Gaussians f(x) = exp(-x^2 / (2*s1^2)), g(y) = exp(-y^2 / (2*s2^2)) with s1 = 1.0, s2 = 3.0!
    //    Exact sup_{(x+y)/2 = z} sqrt(f(x) * g(y)) = exp(-z^2 / (s1^2 + s2^2)) = exp(-z^2 / 10)!
    //    Exact integrals:
    //      I_f = sqrt(2*pi) * 1.0, I_g = sqrt(2*pi) * 3.0 => RHS = sqrt(I_f * I_g) = sqrt(6*pi) = 4.341607527!
    //      I_h = sqrt(10*pi) = 5.604991216!
    //      Ratio I_h / RHS = sqrt(10 / 6) = sqrt(5 / 3) = 1.290994449 > 1.0 (STRICT AM-GM SURPLUS!)
    //    Equal-variance saturation (s1 = s2 = 2.0): I_h = sqrt(8*pi) === RHS = sqrt(8*pi) (RATIO = 1.000000 EXACT!)
    let n = 4000usize;
    let xmax = 24.0_f64;
    let dx = (2.0 * xmax) / (n as f64);
    let quad_gauss = |alpha: f64| -> f64 {
        let mut s = 0.0_f64;
        for k in 0..=n {
            let x = -xmax + (k as f64) * dx;
            let w = if k == 0 || k == n { 0.5 } else { 1.0 };
            s += w * (-alpha * x * x).exp();
        }
        s * dx
    };

    let int_f = quad_gauss(0.5);       // s1 = 1 => alpha = 1/2
    let int_g = quad_gauss(1.0 / 18.0); // s2 = 3 => alpha = 1/18
    let int_h = quad_gauss(0.1);        // s1^2 + s2^2 = 10 => alpha = 1/10
    let pl_rhs = (int_f * int_g).sqrt();
    let pl_ratio = int_h / pl_rhs;
    let pl_ratio_exact = (5.0_f64 / 3.0).sqrt();
    let pl_err = (pl_ratio - pl_ratio_exact).abs();

    // Equal-variance saturation check: s1 = s2 = 2 => alpha_f = alpha_g = alpha_h = 1/8
    let int_eq = quad_gauss(0.125);
    let eq_err = (int_eq - (8.0 * PI).sqrt()).abs();

    // 2. HONEST FAILURE WALL: Bimodal Mixture Breaks Log-Concavity Midpoint Condition!
    //    m(x) = 0.5 * exp(-(x - 3)^2 / 2) + 0.5 * exp(-(x + 3)^2 / 2):
    //    At x = -3 and y = +3, midpoint z = 0:
    //      m(-3) = m(+3) = 0.5 * (1 + exp(-18)) = 0.500000008
    //      m(0) = exp(-4.5) = 0.011108997
    //    Midpoint concavity requires m(0) >= sqrt(m(-3) * m(+3)) = 0.500000,
    //    YET sqrt(m(-3)*m(+3)) / m(0) = 45.008568x VIOLATION (bimodal valley destroys log-concavity!)
    let mix = |x: f64| 0.5 * (-0.5 * (x - 3.0).powi(2)).exp() + 0.5 * (-0.5 * (x + 3.0).powi(2)).exp();
    let wall_m_mid = mix(0.0);
    let wall_geom_end = (mix(-3.0) * mix(3.0)).sqrt();
    let wall_viol_ratio = wall_geom_end / wall_m_mid;

    println!("=== PREKOPA-LEINDLER FUNCTIONAL BRUNN-MINKOWSKI & BIMODAL WALL ORACLE ===");
    println!("Gaussian(s1=1, s2=3): I_h={:.9} >= RHS={:.9}, ratio={:.9} (sqrt(5/3) err={:.3e})",
             int_h, pl_rhs, pl_ratio, pl_err);
    println!("Equal-variance saturation(s=2): I={:.12} vs sqrt(8pi)={:.12} (err={:.3e})",
             int_eq, (8.0 * PI).sqrt(), eq_err);
    println!("wall_bimodal_nonlogconcave: m(0)={:.6} << sqrt(m(-3)m(3))={:.6} ({:.2}x VIOLATION!)",
             wall_m_mid, wall_geom_end, wall_viol_ratio);

    assert!(pl_err < 1.0e-12 && pl_ratio > 1.29);
    assert!(eq_err < 1.0e-12);
    assert!(wall_viol_ratio > 44.0);
    println!("ALL PREKOPA-LEINDLER & BIMODAL LOG-CONCAVITY WALL CHECKS PASSED");
}
