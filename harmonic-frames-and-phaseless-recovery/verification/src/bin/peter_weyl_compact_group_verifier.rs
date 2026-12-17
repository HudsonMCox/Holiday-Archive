// Peter-Weyl Theorem and Weyl Integration Formula on Compact Lie Group SU(2):
// 1. Exact orthogonality of irreducible spin-j characters chi_j(theta) = sin((2j+1)theta)/sin(theta)
//    under the normalized Haar conjugacy measure (2/pi) sin^2(theta) dtheta on [0, pi].
// 2. Exact Clebsch-Gordan character product identity chi_1(theta)^2 = chi_0 + chi_1 + chi_2.
// 3. Flat-measure boundary: replacing Haar weight (2/pi) sin^2(theta) with flat (1/pi) breaks
//    character orthogonality (<chi_0, chi_1>_flat = 1 != 0, <chi_1, chi_1>_flat = 2 != 1).

use std::f64::consts::PI;

fn chi_half_int(two_j: usize, theta: f64) -> f64 {
    let n = (two_j + 1) as f64;
    if theta.sin().abs() < 1e-12 {
        if theta < 0.5 * PI { n } else if two_j % 2 == 0 { n } else { -n }
    } else {
        (n * theta).sin() / theta.sin()
    }
}

fn simpson(a: f64, b: f64, n: usize, f: impl Fn(f64) -> f64) -> f64 {
    let h = (b - a) / (n as f64);
    let mut sum = f(a) + f(b);
    for i in 1..n {
        let x = a + (i as f64) * h;
        sum += if i % 2 == 1 { 4.0 * f(x) } else { 2.0 * f(x) };
    }
    sum * h / 3.0
}

fn main() {
    let steps = 4000usize;
    let mut max_orth_err = 0.0_f64;

    // Test all pairs of 2j in 0..=5 (spins 0, 1/2, 1, 3/2, 2, 5/2; dimensions 1..=6)
    for a in 0..=5 {
        for b in 0..=5 {
            let ip = simpson(0.0, PI, steps, |t| {
                let s = t.sin();
                (2.0 / PI) * s * s * chi_half_int(a, t) * chi_half_int(b, t)
            });
            let target = if a == b { 1.0 } else { 0.0 };
            let err = (ip - target).abs();
            if err > max_orth_err {
                max_orth_err = err;
            }
        }
    }
    assert!(max_orth_err < 1e-12);

    // Clebsch-Gordan character decomposition: chi_{j=1}^2 = chi_0 + chi_1 + chi_2 (2j = 2 -> 0, 2, 4)
    let mut max_cg_err = 0.0_f64;
    for k in 1..200 {
        let t = PI * (k as f64) / 200.0;
        let lhs = chi_half_int(2, t).powi(2);
        let rhs = chi_half_int(0, t) + chi_half_int(2, t) + chi_half_int(4, t);
        let err = (lhs - rhs).abs();
        if err > max_cg_err {
            max_cg_err = err;
        }
    }
    assert!(max_cg_err < 1e-12);

    // Wrong-measure boundary: flat measure (1/pi) dtheta instead of Haar (2/pi) sin^2(theta) dtheta
    // chi_0 = 1, chi_1 = 1 + 2 cos(2 theta) -> <chi_0, chi_1>_flat = 1 != 0, <chi_1, chi_1>_flat = 3 != 1
    let flat_01 = simpson(0.0, PI, steps, |t| (1.0 / PI) * chi_half_int(0, t) * chi_half_int(2, t));
    let flat_11 = simpson(0.0, PI, steps, |t| (1.0 / PI) * chi_half_int(2, t) * chi_half_int(2, t));
    assert!((flat_01 - 1.0).abs() < 1e-12);
    assert!((flat_11 - 3.0).abs() < 1e-12);

    println!(
        "PETER_WEYL_SU2_PASS pairs=36 orth_err={:.3e} cg_err={:.3e} flat_01={:.6} flat_11={:.6}",
        max_orth_err, max_cg_err, flat_01, flat_11
    );
}
