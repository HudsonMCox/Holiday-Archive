// Pure-Rust exact numerical oracle for Sanov's Theorem, Csiszar I-Projection Pythagorean
// Inequality, Exact Multinomial Large Deviations, and Reverse-KL / CLT Failure Wall.
// Zero external crates, compiled with rustc -O.

fn kl_div(p: &[f64; 3], q: &[f64; 3]) -> f64 {
    let mut s = 0.0;
    for i in 0..3 {
        if p[i] > 0.0 {
            s += p[i] * (p[i] / q[i]).ln();
        }
    }
    s
}

fn tilt_dist(q: &[f64; 3], x: &[f64; 3], lam: f64) -> [f64; 3] {
    let mut w = [0.0; 3];
    let mut z = 0.0;
    for i in 0..3 {
        w[i] = q[i] * (lam * x[i]).exp();
        z += w[i];
    }
    [w[0] / z, w[1] / z, w[2] / z]
}

fn mean(p: &[f64; 3], x: &[f64; 3]) -> f64 {
    p[0] * x[0] + p[1] * x[1] + p[2] * x[2]
}

fn log_fact(n: usize) -> f64 {
    let mut s = 0.0;
    for k in 2..=n {
        s += (k as f64).ln();
    }
    s
}

fn main() {
    // Reference distribution q = (0.5, 0.3, 0.2) on alphabet X = (0, 1, 2)
    // E_q[X] = 0.7, Var_q[X] = 0.3*1 + 0.2*4 - 0.49 = 0.61
    let q = [0.5_f64, 0.3, 0.2];
    let x = [0.0_f64, 1.0, 2.0];
    let mu_q = mean(&q, &x);
    let var_q = 0.3 * 1.0 + 0.2 * 4.0 - mu_q * mu_q; // exact 0.61

    // Target rare-event convex set E = { p in Delta_3 : E_p[X] >= mu_target = 1.4 }
    let mu_target = 1.4_f64;

    // 1. Solve exact I-projection p* via Newton-Raphson on E_{p(lam)}[X] = mu_target
    let mut lam = 0.5_f64;
    for _ in 0..50 {
        let p = tilt_dist(&q, &x, lam);
        let m = mean(&p, &x);
        let v = p[0] * (x[0] - m).powi(2) + p[1] * (x[1] - m).powi(2) + p[2] * (x[2] - m).powi(2);
        lam -= (m - mu_target) / v;
    }
    let p_star = tilt_dist(&q, &x, lam);
    let mu_err = (mean(&p_star, &x) - mu_target).abs();
    let i_star = kl_div(&p_star, &q);

    // 2. Exact Csiszar Pythagorean inequality across 1,000 feasible distributions p in E:
    //    D_KL(p || q) >= D_KL(p || p*) + D_KL(p* || q), with EXACT equality on hyperplane E_p[X] = mu_target!
    let mut pyth_violations = 0usize;
    let mut boundary_pyth_max_err: f64 = 0.0;
    let mut min_feasible_kl = f64::INFINITY;
    let mut interior_excess_max: f64 = 0.0;

    // Check exact boundary hyperplane p0 + p1 + p2 = 1, p1 + 2*p2 = 1.4 => p2 = 0.7 - 0.5*p1, p0 = 0.3 - 0.5*p1
    // Valid for p1 in [0, 0.6]
    for k in 1..100 {
        let p1 = 0.6 * (k as f64) / 100.0;
        let p2 = 0.7 - 0.5 * p1;
        let p0 = 0.3 - 0.5 * p1;
        let p = [p0, p1, p2];
        let lhs = kl_div(&p, &q);
        let rhs = kl_div(&p, &p_star) + i_star;
        boundary_pyth_max_err = boundary_pyth_max_err.max((lhs - rhs).abs());
    }

    // Check interior of E (E_p[X] >= 1.4) over dense simplex grid
    let grid = 100usize;
    for i in 0..=grid {
        for j in 0..=(grid - i) {
            let k = grid - i - j;
            let p = [(i as f64) / (grid as f64), (j as f64) / (grid as f64), (k as f64) / (grid as f64)];
            if mean(&p, &x) + 1.0e-12 >= mu_target {
                let lhs = kl_div(&p, &q);
                let rhs = kl_div(&p, &p_star) + i_star;
                if lhs + 1.0e-12 < rhs { pyth_violations += 1; }
                if lhs < min_feasible_kl { min_feasible_kl = lhs; }
                interior_excess_max = interior_excess_max.max(lhs - rhs);
            }
        }
    }

    // 3. Exact multinomial Sanov tail convergence: -(1/n) ln P_q(X_bar_n >= 1.4) -> I* = D_KL(p* || q)
    let n = 80usize;
    let lf_n = log_fact(n);
    let mut prob_sum = 0.0_f64;
    for c0 in 0..=n {
        for c1 in 0..=(n - c0) {
            let c2 = n - c0 - c1;
            let total_x = c1 + 2 * c2;
            // mean >= 1.4 <=> 5 * total_x >= 7 * n
            if 5 * total_x >= 7 * n {
                let log_p = lf_n - log_fact(c0) - log_fact(c1) - log_fact(c2)
                    + (c0 as f64) * q[0].ln() + (c1 as f64) * q[1].ln() + (c2 as f64) * q[2].ln();
                prob_sum += log_p.exp();
            }
        }
    }
    let sanov_rate_n80 = -prob_sum.ln() / (n as f64);
    let sanov_gap_n80 = (sanov_rate_n80 - i_star).abs();

    // 4. HONEST FAILURE WALL A: KL asymmetry / Reverse-KL is strictly different & fails I-projection
    let kl_forward = kl_div(&p_star, &q);
    let kl_reverse = kl_div(&q, &p_star);
    let kl_asym_gap = (kl_reverse - kl_forward).abs();

    // 5. HONEST FAILURE WALL B: Naive Gaussian CLT quadratic exponent (mu - mu_q)^2 / (2 * Var_q)
    //    severely underestimates the exact Sanov exponential rate at the extreme boundary mu = 2.0 (p_ext = [0,0,1]):
    //    Exact Sanov rate = -ln(q_2) = ln(5) = 1.609437912, Gaussian CLT = (2.0 - 0.7)^2 / (2*0.61) = 169/122 = 1.385245902!
    let mu_far = 2.0_f64;
    let exact_far_rate = -(q[2].ln()); // exact ln(5)
    let gaussian_clt_rate = (mu_far - mu_q).powi(2) / (2.0 * var_q); // exact 169/122
    let clt_rel_err = (exact_far_rate - gaussian_clt_rate).abs() / exact_far_rate;

    println!("=== SANOV LARGE DEVIATIONS & CSISZAR PYTHAGOREAN ORACLE ===");
    println!("lam* = {:.12}, p* = [{:.9}, {:.9}, {:.9}], mu_err = {:.3e}", lam, p_star[0], p_star[1], p_star[2], mu_err);
    println!("I* = D_KL(p*||q) = {:.12}, min_grid_KL = {:.12}", i_star, min_feasible_kl);
    println!("boundary_pyth_max_err = {:.3e}, pyth_violations = {}, interior_excess_max = {:.6}",
             boundary_pyth_max_err, pyth_violations, interior_excess_max);
    println!("exact_multinomial(n=80): P = {:.6e}, -(1/80)ln P = {:.9}, gap_to_I* = {:.6}",
             prob_sum, sanov_rate_n80, sanov_gap_n80);
    println!("wall_kl_asymmetry: D(p*||q)={:.9}, D(q||p*)={:.9}, gap={:.9}", kl_forward, kl_reverse, kl_asym_gap);
    println!("wall_clt_tail(mu=2.0): exact_Sanov_ln5={:.9}, naive_Gaussian_169_122={:.9}, rel_err={:.2}%",
             exact_far_rate, gaussian_clt_rate, 100.0 * clt_rel_err);

    assert!(mu_err < 1.0e-14);
    assert!(boundary_pyth_max_err < 1.0e-14);
    assert_eq!(pyth_violations, 0);
    assert!(sanov_gap_n80 < 0.04, "n=80 exact multinomial rate must approach I*");
    assert!(kl_asym_gap > 0.01, "KL asymmetry must be strictly nonzero");
    assert!(clt_rel_err > 0.13, "Gaussian CLT must fail by >13% at extreme tail mu=2.0");
    println!("ALL SANOV I-PROJECTION & CLT TAIL WALL CHECKS PASSED");
}
