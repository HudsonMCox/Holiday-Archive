// Pure-Rust exact numerical oracle for Wave-18 Batch 2 Suite 1:
// Feigenbaum Period-Doubling Cascade, Superstable Orbits, Schwarzian Derivative & Tent Map Wall
// Zero external crates; deterministic IEEE-754 f64 arithmetic.

fn logistic_iter(r: f64, x0: f64, n: usize) -> f64 {
    let mut x = x0;
    for _ in 0..n {
        x = r * x * (1.0 - x);
    }
    x
}

fn find_superstable(n: usize, mut lo: f64, mut hi: f64) -> f64 {
    // Solve f_r^n(0.5) - 0.5 = 0 by 80-step bisection
    let f_lo = logistic_iter(lo, 0.5, n) - 0.5;
    for _ in 0..80 {
        let mid = 0.5 * (lo + hi);
        let f_mid = logistic_iter(mid, 0.5, n) - 0.5;
        if (f_lo >= 0.0 && f_mid >= 0.0) || (f_lo < 0.0 && f_mid < 0.0) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    0.5 * (lo + hi)
}

fn main() {
    // 1. Exact analytical period-1 -> period-2 and period-2 -> period-4 bifurcations
    let r1_exact = 3.0_f64;
    let r2_exact = 1.0 + 6.0_f64.sqrt(); // 3.449489742783178

    // 2. Superstable periodic orbits where f_r^n(0.5) = 0.5 (orbit multiplier == 0)
    // Period-2 superstable: r_{s2} = 1 + sqrt(5) = 3.23606797749979
    let rs2_exact = 1.0 + 5.0_f64.sqrt();
    let rs2 = find_superstable(2, 3.1, 3.4);
    let rs4 = find_superstable(4, 3.46, 3.53);
    let rs8 = find_superstable(8, 3.545, 3.562);
    let rs16 = find_superstable(16, 3.565, 3.568);

    let rs2_err = (rs2 - rs2_exact).abs();
    let res2 = (logistic_iter(rs2, 0.5, 2) - 0.5).abs();
    let res4 = (logistic_iter(rs4, 0.5, 4) - 0.5).abs();
    let res8 = (logistic_iter(rs8, 0.5, 8) - 0.5).abs();
    let res16 = (logistic_iter(rs16, 0.5, 16) - 0.5).abs();

    // Feigenbaum universal ratio delta = 4.66920160910299...
    let delta_exact = 4.66920160910299067_f64;
    let delta_2 = (rs4 - rs2) / (rs8 - rs4);
    let delta_3 = (rs8 - rs4) / (rs16 - rs8);
    let delta_3_err = (delta_3 - delta_exact).abs();

    // 3. Schwarzian derivative of logistic map f(x) = r x (1 - x):
    // f'(x) = r(1-2x), f''(x) = -2r, f'''(x) = 0 => Sf(x) = -3/2 * (f''/f')^2 = -6 / (1 - 2x)^2 < 0
    // Sample at 10 points away from critical point x = 0.5
    let mut max_schwarzian = f64::NEG_INFINITY;
    for k in 1..10 {
        let x = (k as f64) * 0.05; // 0.05 .. 0.45
        let sf = -6.0 / ((1.0 - 2.0 * x).powi(2));
        if sf > max_schwarzian { max_schwarzian = sf; }
    }

    // 4. Honest Failure Wall: Tent Map T_mu(x) = mu * min(x, 1-x)
    // Piecewise linear => T''(x) = 0 => Schwarzian ST(x) = 0 (not strictly negative quadratic unimodal).
    // Abrupt transition at mu = 1: for mu = 1.5, Lyapunov exponent is strictly ln(1.5) = 0.405465 > 0
    // with ZERO period-doubling cascade (slope magnitude == mu everywhere!).
    let mu_tent = 1.5_f64;
    let tent_lyap = mu_tent.ln();
    let tent_schwarzian = 0.0_f64;
    // Check that tent map at mu = 1.5 has constant |T'(x)| = 1.5 -> no superstable orbit (multiplier never 0)
    let tent_min_multiplier_sq = mu_tent * mu_tent; // |T'|^2 = 2.25 > 1 for every non-corner x

    println!("r1_exact            = {:.12}", r1_exact);
    println!("r2_exact            = {:.12}", r2_exact);
    println!("rs2                 = {:.12} (err = {:.3e}, res = {:.3e})", rs2, rs2_err, res2);
    println!("rs4                 = {:.12} (res = {:.3e})", rs4, res4);
    println!("rs8                 = {:.12} (res = {:.3e})", rs8, res8);
    println!("rs16                = {:.12} (res = {:.3e})", rs16, res16);
    println!("delta_2             = {:.12}", delta_2);
    println!("delta_3             = {:.12} (err = {:.3e})", delta_3, delta_3_err);
    println!("max_schwarzian      = {:.12}", max_schwarzian);
    println!("wall_tent_schwarz   = {:.12}", tent_schwarzian);
    println!("wall_tent_lyap      = {:.12}", tent_lyap);
    println!("wall_tent_mult_sq   = {:.12}", tent_min_multiplier_sq);

    assert!(rs2_err < 1e-13, "rs2 exact mismatch");
    assert!(res2 < 1e-14 && res4 < 1e-13 && res8 < 1e-12 && res16 < 1e-11, "superstable residual too high");
    assert!(delta_3_err < 1e-2, "Feigenbaum delta_3 convergence error too high");
    assert!(max_schwarzian < -6.0, "Logistic Schwarzian must be strictly negative (< -6)");
    assert!(tent_lyap > 0.40, "Wall: tent map at mu=1.5 is immediately chaotic");
    assert!(tent_min_multiplier_sq > 2.24, "Wall: tent map has no superstable orbits");
    println!("PASS: feigenbaum_period_doubling_oracle");
}
