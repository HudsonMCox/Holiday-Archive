use std::f64::consts::PI;

fn cheb_t(n: usize, x: f64) -> f64 {
    if n == 0 { return 1.0; }
    if n == 1 { return x; }
    let mut t0 = 1.0;
    let mut t1 = x;
    for _ in 2..=n {
        let t2 = 2.0 * x * t1 - t0;
        t0 = t1;
        t1 = t2;
    }
    t1
}

fn cheb_t_deriv(n: usize, x: f64) -> f64 {
    // T_n'(x) = n * U_{n-1}(x)
    if n == 0 { return 0.0; }
    if n == 1 { return 1.0; }
    let mut u0 = 1.0;
    let mut u1 = 2.0 * x;
    for _ in 2..n {
        let u2 = 2.0 * x * u1 - u0;
        u0 = u1;
        u1 = u2;
    }
    (n as f64) * u1
}

fn main() {
    // 1. Bernstein trigonometric inequality: ||T_n'||_inf <= n ||T_n||_inf
    // Test across trigonometric polynomials of degree n = 8: T(t) = sum_{k=1}^8 (c_k cos(kt) + s_k sin(kt))
    let n_trig = 8usize;
    let coeffs = [(0.3, -0.2), (-0.4, 0.5), (0.2, 0.1), (-0.1, 0.3), (0.5, -0.4), (0.2, 0.2), (-0.3, -0.1), (0.4, 0.3)];
    let m = 16384usize;
    let mut max_f = 0.0_f64;
    let mut max_fp = 0.0_f64;
    for j in 0..m {
        let t = 2.0 * PI * (j as f64) / (m as f64);
        let mut f = 0.0;
        let mut fp = 0.0;
        for (idx, &(ck, sk)) in coeffs.iter().enumerate() {
            let k = (idx + 1) as f64;
            f += ck * (k * t).cos() + sk * (k * t).sin();
            fp += -ck * k * (k * t).sin() + sk * k * (k * t).cos();
        }
        max_f = max_f.max(f.abs());
        max_fp = max_fp.max(fp.abs());
    }
    let bern_ratio = max_fp / ((n_trig as f64) * max_f);

    // 2. Markov Brothers algebraic inequality: ||P_n'||_{[-1,1]} <= n^2 ||P_n||_{[-1,1]},
    // SATURATED EXACTLY by Chebyshev T_n(x) at x = 1: ||T_n|| = 1, T_n'(1) = n^2!
    let mut max_markov_err = 0.0_f64;
    for n in [4usize, 8, 12, 16] {
        let val1 = cheb_t(n, 1.0);
        let der1 = cheb_t_deriv(n, 1.0);
        let target = (n * n) as f64;
        max_markov_err = max_markov_err.max((val1 - 1.0).abs()).max((der1 - target).abs());
    }

    // 3. Honest Failure Wall (Boundary Failure of Interior Bernstein Bound n / sqrt(1 - x^2) -> O(n)):
    // At x = 0 (interior), |T_16'(0)| <= 16 = n (exact 0 for even n; |T_15'(0)| = 15 = n).
    // At boundary x = 1, |T_16'(1)| = 256 = n^2 = 16x LARGER than the naive O(n) Bernstein bound!
    let n_wall = 16usize;
    let interior_t15_0 = cheb_t_deriv(15, 0.0).abs(); // 15.0
    let boundary_t16_1 = cheb_t_deriv(n_wall, 1.0).abs(); // 256.0
    let wall_boundary_amp = boundary_t16_1 / (n_wall as f64); // 16.0x!

    println!(
        "BERNSTEIN_MARKOV_ORACLE: bern_ratio={:.6} markov_err={:.3e} t15_0={:.1} t16_1={:.1} wall_amp={:.1}x",
        bern_ratio, max_markov_err, interior_t15_0, boundary_t16_1, wall_boundary_amp
    );

    assert!(bern_ratio <= 1.0 + 1e-12);
    assert!(max_markov_err < 1e-12);
    assert!((interior_t15_0 - 15.0).abs() < 1e-12);
    assert!((boundary_t16_1 - 256.0).abs() < 1e-12);
    assert!((wall_boundary_amp - 16.0).abs() < 1e-12);
    println!("BERNSTEIN_MARKOV_POLY_INEQ_ORACLE_PASS");
}
