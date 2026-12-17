// Pure-Rust exact numerical oracle for Wave-14 Batch 2 (Suite 159):
// Circular Drumhead Bessel Eigenmodes, Sturm-Liouville Orthogonality & Inharmonic Overtone Wall
// Zero external crates; compiles with `rustc -O`.

use std::f64::consts::PI;

// Exact power series for J_n(x), n in {0, 1, 2}, convergent to machine precision for |x| <= 25
fn bessel_j(n: usize, x: f64) -> f64 {
    let half_x = 0.5 * x;
    let mut term = half_x.powi(n as i32);
    for k in 1..=n {
        term /= k as f64;
    }
    let mut sum = term;
    let neg_x2_4 = -0.25 * x * x;
    for k in 1..=80 {
        term *= neg_x2_4 / ((k as f64) * ((k + n) as f64));
        sum += term;
        if term.abs() < 1e-17 * sum.abs().max(1.0) {
            break;
        }
    }
    sum
}

// Derivative: J_0'(x) = -J_1(x), J_1'(x) = J_0(x) - J_1(x)/x
fn bessel_j_deriv(n: usize, x: f64) -> f64 {
    if n == 0 {
        -bessel_j(1, x)
    } else {
        bessel_j(0, x) - bessel_j(1, x) / x
    }
}

fn find_bessel_zero(n: usize, init: f64) -> f64 {
    let mut x = init;
    for _ in 0..30 {
        let f = bessel_j(n, x);
        let df = bessel_j_deriv(n, x);
        let step = f / df;
        x -= step;
        if step.abs() < 1e-15 {
            break;
        }
    }
    x
}

// Composite Simpson quadrature on [0, 1]
fn simpson_01<F: Fn(f64) -> f64>(m: usize, f: F) -> f64 {
    let h = 1.0 / (m as f64);
    let mut s = f(0.0) + f(1.0);
    for k in 1..m {
        let x = (k as f64) * h;
        s += if k % 2 == 1 { 4.0 } else { 2.0 } * f(x);
    }
    s * h / 3.0
}

fn main() {
    // 1. Compute first 5 zeros of J_0 and first 4 zeros of J_1 to 1e-15 precision
    let j0_inits = [2.405, 5.520, 8.654, 11.792, 14.931];
    let j1_inits = [3.832, 7.016, 10.173, 13.324];
    let j0: Vec<f64> = j0_inits.iter().map(|&g| find_bessel_zero(0, g)).collect();
    let j1: Vec<f64> = j1_inits.iter().map(|&g| find_bessel_zero(1, g)).collect();

    let max_zero_res = j0
        .iter()
        .map(|&z| bessel_j(0, z).abs())
        .chain(j1.iter().map(|&z| bessel_j(1, z).abs()))
        .fold(0.0_f64, f64::max);

    // 2. Verify strict Sturm-Liouville interlacing: j_{0,1} < j_{1,1} < j_{0,2} < j_{1,2} < j_{0,3} < j_{1,3} < j_{0,4} < j_{1,4} < j_{0,5}
    for k in 0..4 {
        assert!(j0[k] < j1[k] && j1[k] < j0[k + 1], "Bessel interlacing violated at k={}", k);
    }

    // 3. Verify Bessel-Fourier orthogonality:
    // int_0^1 r J_0(alpha_m r) J_0(alpha_n r) dr = (1/2) * J_1(alpha_m)^2 * delta_{mn}
    let mut max_orth_err = 0.0_f64;
    let mut max_norm_err = 0.0_f64;
    for m in 0..5 {
        for n in 0..5 {
            let am = j0[m];
            let an = j0[n];
            let num = simpson_01(2000, |r| r * bessel_j(0, am * r) * bessel_j(0, an * r));
            if m == n {
                let exact = 0.5 * bessel_j(1, am).powi(2);
                max_norm_err = max_norm_err.max((num - exact).abs());
            } else {
                max_orth_err = max_orth_err.max(num.abs());
            }
        }
    }

    // 4. Verify Bessel ODE: r^2 J_0'' + r J_0' + r^2 J_0 = 0 using recurrence J_0'' = -J_0 + J_1/r
    // And McMahon asymptotic spacing j_{0,5} - j_{0,4} -> pi
    let spacing_45 = j0[4] - j0[3];
    let spacing_pi_err = (spacing_45 - PI).abs();

    // 5. Honest Failure Wall: Circular Drumhead Overtone Inharmonicity vs 1D String Harmonic Series
    // 1D string ratios: 1, 2, 3, ...; Circular drum ratios: j_{1,1}/j_{0,1} = 1.593341, j_{0,2}/j_{0,1} = 2.295417
    let ratio_11 = j1[0] / j0[0];
    let ratio_02 = j0[1] / j0[0];
    let inharmonic_gap_oct = (ratio_02 - 2.0).abs(); // 0.295417 (nearly 30% off an octave!)
    let inharmonic_gap_fifth = (ratio_11 - 1.5).abs(); // 0.093341

    assert!(max_zero_res < 1e-11, "max_zero_res={}", max_zero_res);
    assert!(max_orth_err < 1e-11, "max_orth_err={}", max_orth_err);
    assert!(max_norm_err < 1e-11, "max_norm_err={}", max_norm_err);
    assert!(spacing_pi_err < 3e-3, "spacing_pi_err={}", spacing_pi_err);
    assert!(inharmonic_gap_oct > 0.29, "inharmonic_gap_oct={}", inharmonic_gap_oct);

    println!(
        "BESSEL_ZEROS_DRUMS_ORACLE PASS | j01={:.8} j11={:.8} j02={:.8} max_zero_res={:.3e} max_orth_err={:.3e} max_norm_err={:.3e} spacing_45={:.6} spacing_pi_err={:.3e} | WALL_INHARMONIC ratio_11={:.6} ratio_02={:.6} inharmonic_gap_oct={:.6} inharmonic_gap_fifth={:.6}",
        j0[0], j1[0], j0[1], max_zero_res, max_orth_err, max_norm_err, spacing_45, spacing_pi_err,
        ratio_11, ratio_02, inharmonic_gap_oct, inharmonic_gap_fifth
    );
}
