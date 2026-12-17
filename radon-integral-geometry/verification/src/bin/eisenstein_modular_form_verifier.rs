// Eisenstein Modular Forms E_4, E_6, Discriminant Identity E_4^3 - E_6^2 = 1728 Delta, & Quasi-Modular E_2 Boundary
// (1) Exact i128 q-expansion verification up to q^16:
//     E_4(q) = 1 + 240 sum sigma_3(n) q^n, E_6(q) = 1 - 504 sum sigma_5(n) q^n,
//     Delta(q) = q prod (1 - q^n)^24.
//     Verifies E_4(q)^3 - E_6(q)^2 == 1728 * Delta(q) identically across ALL 17 coefficients q^0..q^16 (0 viols)!
// (2) Analytic S-inversion on the imaginary axis tau = i y (y in {0.6, 0.8, 1.0, 1.5, 2.0}):
//     E_4(i/y) = y^4 E_4(i y) and E_6(i/y) = -y^6 E_6(i y) (hence E_6(i) = 0 exactly!) to < 1e-13!
// (3) Boundary counterexample (Quasi-modular weight-2 E_2(q) = 1 - 24 sum sigma_1(n) q^n):
//     E_2 fails strict weight-2 modularity by the exact holomorphic anomaly -6y/pi:
//     E_2(i/y) - y^2 E_2(i y) = -6 y / pi (at y = 2: anomaly = -12/pi = -3.819719, matching to < 1e-13)!

use std::f64::consts::PI;

fn sigma_k(n: usize, k: u32) -> i128 {
    let mut s = 0i128;
    for d in 1..=n {
        if n % d == 0 {
            s += (d as i128).pow(k);
        }
    }
    s
}

fn poly_mul(a: &[i128], b: &[i128], max_deg: usize) -> Vec<i128> {
    let mut c = vec![0i128; max_deg + 1];
    for i in 0..=max_deg {
        for j in 0..=(max_deg - i) {
            c[i + j] += a[i] * b[j];
        }
    }
    c
}

fn eval_e_k(y: f64, coeff: f64, k: u32) -> f64 {
    let q = (-2.0 * PI * y).exp();
    let mut sum = 1.0_f64;
    let mut qn = q;
    for n in 1..=60 {
        let sk = sigma_k(n, k) as f64;
        let term = coeff * sk * qn;
        sum += term;
        if term.abs() < 1e-17 {
            break;
        }
        qn *= q;
    }
    sum
}

fn main() {
    let deg = 16usize;

    // 1. Exact i128 coefficient identity: E_4^3 - E_6^2 = 1728 * Delta up to q^16
    let mut e4 = vec![0i128; deg + 1];
    let mut e6 = vec![0i128; deg + 1];
    e4[0] = 1;
    e6[0] = 1;
    for n in 1..=deg {
        e4[n] = 240 * sigma_k(n, 3);
        e6[n] = -504 * sigma_k(n, 5);
    }
    let e4_sq = poly_mul(&e4, &e4, deg);
    let e4_cu = poly_mul(&e4_sq, &e4, deg);
    let e6_sq = poly_mul(&e6, &e6, deg);

    // Compute Delta(q) = q prod (1 - q^k)^24 up to q^deg
    let mut prod = vec![0i128; deg];
    prod[0] = 1;
    for k in 1..deg {
        for _ in 0..24 {
            for i in (k..deg).rev() {
                prod[i] -= prod[i - k];
            }
        }
    }
    let mut delta = vec![0i128; deg + 1];
    for n in 1..=deg {
        delta[n] = prod[n - 1];
    }

    let mut id_viols = 0usize;
    for n in 0..=deg {
        if e4_cu[n] - e6_sq[n] != 1728 * delta[n] {
            id_viols += 1;
        }
    }
    assert_eq!(id_viols, 0, "E4^3 - E6^2 == 1728 Delta violated");
    // Exact j-invariant constant term check: E_4^3 / Delta = q^{-1} + 744 + 196884 q + ...
    // Coefficient of q^1 in E_4^3 is 3 * 240 = 720; Delta = q - 24 q^2 + ... -> 720 - (-24) = 744!
    let j_const = e4_cu[1] - delta[2];
    assert_eq!(j_const, 744);

    // 2. Analytic modular S-inversion on tau = i y
    let mut max_e4_err = 0.0_f64;
    let mut max_e6_err = 0.0_f64;
    for &y in &[0.6_f64, 0.8, 1.0, 1.5, 2.0] {
        let lhs4 = eval_e_k(1.0 / y, 240.0, 3);
        let rhs4 = y.powi(4) * eval_e_k(y, 240.0, 3);
        max_e4_err = max_e4_err.max((lhs4 - rhs4).abs() / rhs4.abs().max(1.0));

        let lhs6 = eval_e_k(1.0 / y, -504.0, 5);
        let rhs6 = -y.powi(6) * eval_e_k(y, -504.0, 5);
        max_e6_err = max_e6_err.max((lhs6 - rhs6).abs() / rhs6.abs().max(1.0));
    }
    let e6_at_i = eval_e_k(1.0, -504.0, 5).abs();
    assert!(max_e4_err < 1e-13, "max_e4_err={}", max_e4_err);
    assert!(max_e6_err < 1e-13, "max_e6_err={}", max_e6_err);
    assert!(e6_at_i < 1e-13, "E_6(i) should vanish, got {}", e6_at_i);

    // 3. Boundary counterexample: Quasi-modular weight-2 Eisenstein series E_2
    //    E_2(-1/tau) = tau^2 E_2(tau) + (6 / (pi i)) tau
    //    For tau = i y: -1/tau = i/y, tau^2 = -y^2, (6/(pi i))(i y) = 6 y / pi
    //    So E_2(i/y) = -y^2 E_2(i y) + 6 y / pi  (strict modularity E_2(i/y) + y^2 E_2(i y) = 0 fails by exact 6y/pi!)
    let y_anom = 2.0_f64;
    let e2_inv = eval_e_k(1.0 / y_anom, -24.0, 1);
    let e2_dir = eval_e_k(y_anom, -24.0, 1);
    let anom_obs = e2_inv + y_anom * y_anom * e2_dir;
    let anom_exact = 6.0 * y_anom / PI; // 12 / pi = 3.8197186342
    let anom_err = (anom_obs - anom_exact).abs();
    assert!(anom_err < 1e-13, "anom_err={}", anom_err);
    assert!(anom_obs > 3.81);

    println!(
        "EISENSTEIN_MODULAR_VERIFIER: id_viols={} j_const={} e4_err={:.3e} e6_err={:.3e} e6_i={:.3e} e2_anom={:.6} anom_err={:.3e}",
        id_viols, j_const, max_e4_err, max_e6_err, e6_at_i, anom_obs, anom_err
    );
    println!("EISENSTEIN_MODULAR_FORM_VERIFIER_PASS");
}
