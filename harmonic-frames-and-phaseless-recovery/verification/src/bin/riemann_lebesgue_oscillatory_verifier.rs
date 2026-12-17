use std::f64::consts::PI;

fn main() {
    // 1. Riemann-Lebesgue decay hierarchy on [0, 2*pi]:
    // (a) C^infty periodic f(x) = exp(cos x): Fourier coeff (1/2pi) int exp(cos x) cos(w x) dx = I_w(1) decays super-polynomially!
    let m = 4096usize;
    let dx = (2.0 * PI) / (m as f64);
    let mut c_inf_20 = 0.0_f64;
    for k in 0..m {
        let x = (k as f64) * dx;
        c_inf_20 += x.cos().exp() * (20.0 * x).cos() * dx / (2.0 * PI);
    }
    let smooth_decay_20 = c_inf_20.abs();

    // (b) Discontinuous L^1 indicator 1_{[0, pi]}: exact |int_0^pi e^{-i w x} dx| = 2 / w for odd w!
    let ws = [11usize, 21, 41, 81];
    let mut max_step_err = 0.0_f64;
    let mut last_step_mag = 0.0_f64;
    for &w in &ws {
        // Exact integral over [0, pi] using 16384 Simpson points
        let nq = 16384usize;
        let h = PI / (nq as f64);
        let mut re = 0.0_f64;
        let mut im = 0.0_f64;
        for j in 0..=nq {
            let x = (j as f64) * h;
            let wt = if j == 0 || j == nq { 1.0 } else if j % 2 == 1 { 4.0 } else { 2.0 };
            re += wt * (h / 3.0) * ((w as f64) * x).cos();
            im += -wt * (h / 3.0) * ((w as f64) * x).sin();
        }
        let mag = re.hypot(im);
        let exact = 2.0 / (w as f64);
        max_step_err = max_step_err.max((mag - exact).abs());
        last_step_mag = mag;
    }

    // (c) C^0 continuous triangle wave f(x) = 1 - |x - pi|/pi: exact O(w^{-2}) decay,
    // |int_0^{2pi} f(x) cos(w x) dx| = 4 / (pi * w^2) for odd w!
    let mut max_tri_err = 0.0_f64;
    for &w in &[9usize, 19, 39] {
        let nq = 16384usize;
        let h = (2.0 * PI) / (nq as f64);
        let mut re = 0.0_f64;
        for j in 0..=nq {
            let x = (j as f64) * h;
            let fx = 1.0 - (x - PI).abs() / PI;
            let wt = if j == 0 || j == nq { 1.0 } else if j % 2 == 1 { 4.0 } else { 2.0 };
            re += wt * (h / 3.0) * fx * ((w as f64) * x).cos();
        }
        let exact = 4.0 / (PI * ((w * w) as f64));
        max_tri_err = max_tri_err.max((re.abs() - exact).abs());
    }

    // 2. Honest Failure Wall: Singular Dirac probability measure delta_0 (not in L^1!):
    // |delta_0_hat(w)| = |e^{-i w * 0}| = 1.0000 for ALL w -> infinity (never decays!)
    let wall_dirac_1001 = (0.0_f64).cos().hypot((0.0_f64).sin()); // 1.0
    let step_1001 = 2.0 / 1001.0;
    let wall_ratio_1001 = wall_dirac_1001 / step_1001; // 500.5x!

    println!(
        "RIEMANN_LEBESGUE_ORACLE: smooth20={:.3e} step_err={:.3e} step81={:.6} tri_err={:.3e} wall_dirac={:.4} wall_ratio={:.2}",
        smooth_decay_20, max_step_err, last_step_mag, max_tri_err, wall_dirac_1001, wall_ratio_1001
    );

    assert!(smooth_decay_20 < 1e-13);
    assert!(max_step_err < 1e-11);
    assert!(max_tri_err < 1e-10);
    assert!((wall_dirac_1001 - 1.0).abs() < 1e-15);
    assert!((wall_ratio_1001 - 500.5).abs() < 1e-12);
    println!("RIEMANN_LEBESGUE_OSCILLATORY_ORACLE_PASS");
}
