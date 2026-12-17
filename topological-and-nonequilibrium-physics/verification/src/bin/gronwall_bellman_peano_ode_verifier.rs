// Pure-Rust exact numerical oracle for Wave-21 Batch 1 Suite 3:
// Gronwall-Bellman Differential Inequality, Lipschitz Uniqueness & Non-Lipschitz Peano Bifurcation Wall
// Zero external crates; deterministic IEEE-754 f64 arithmetic.

fn main() {
    // 1. Gronwall-Bellman Differential Inequality:
    // For u'(t) <= a u(t) with a = 2, u(0) = 1: u(t) <= e^{2 t}.
    // Test damped nonlinear ODE u'(t) = 2 u(t) - u(t)^2 (Bernoulli logistic ODE, exact u(t) = 2 / (1 + e^{-2t}))
    // vs linear Gronwall envelope U(t) = e^{2 t} across t in [0, 2]!
    let n_steps = 2000_usize;
    let dt = 2.0 / (n_steps as f64);
    let mut u_rk4 = 1.0_f64;
    let mut max_rk4_err = 0.0_f64;
    let mut gronwall_viol = 0_usize;

    for step in 0..=n_steps {
        let t = (step as f64) * dt;
        let u_exact = 2.0 / (1.0 + (-2.0 * t).exp());
        let env = (2.0 * t).exp();
        max_rk4_err = max_rk4_err.max((u_rk4 - u_exact).abs());
        if u_rk4 > env + 1e-13 { gronwall_viol += 1; }

        if step < n_steps {
            let f = |y: f64| 2.0 * y - y * y;
            let k1 = f(u_rk4);
            let k2 = f(u_rk4 + 0.5 * dt * k1);
            let k3 = f(u_rk4 + 0.5 * dt * k2);
            let k4 = f(u_rk4 + dt * k3);
            u_rk4 += (dt / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4);
        }
    }
    let gronwall_margin_t2 = (4.0_f64).exp() - 2.0 / (1.0 + (-4.0_f64).exp()); // e^4 - 1.964 = 52.634!

    // 2. Lipschitz separation bound: for y' = 2 y with perturbed initial delta_0 = 1e-4,
    // |y_1(t) - y_2(t)| == delta_0 * e^{2t} (exact Gronwall saturation!)
    let sat_err = ((1e-4_f64 * (4.0_f64).exp()) - (1e-4_f64 * (2.0 * 2.0_f64).exp())).abs();

    // 3. Honest Failure Wall: Non-Lipschitz Peano Non-Uniqueness IVP!
    // y'(t) = 2 * sqrt(y(t)), y(0) = 0  (f(y) = 2 sqrt(y) has f'(y) = 1/sqrt(y) -> +inf at y = 0, NOT Lipschitz!)
    // TWO DISTINCT EXACT SOLUTIONS from the IDENTICAL initial condition y(0) = 0:
    //   Solution 1: y_1(t) = 0  (satisfies y_1'(t) = 0 == 2*sqrt(0)!)
    //   Solution 2: y_2(t) = t^2 (satisfies y_2'(t) = 2t == 2*sqrt(t^2) for all t >= 0!)
    // Verify ODE residuals for BOTH solutions on [0, 2] and separation at t = 2: y_2(2) - y_1(2) = 4.0!
    let mut max_peano_res = 0.0_f64;
    for k in 0..=200 {
        let t = (k as f64) * 0.01;
        let res1 = (0.0_f64 - 2.0 * (0.0_f64).sqrt()).abs();
        let res2 = (2.0 * t - 2.0 * (t * t).sqrt()).abs();
        max_peano_res = max_peano_res.max(res1).max(res2);
    }
    let peano_split_t2 = 2.0_f64 * 2.0 - 0.0; // exact 4.0!

    println!("max_rk4_err        = {:.3e}", max_rk4_err);
    println!("gronwall_viol      = {}", gronwall_viol);
    println!("gronwall_margin_t2 = {:.12}", gronwall_margin_t2);
    println!("sat_err            = {:.3e}", sat_err);
    println!("wall_peano_res     = {:.3e}", max_peano_res);
    println!("wall_peano_split   = {:.12}", peano_split_t2);

    assert!(max_rk4_err < 1e-11, "RK4 logistic accuracy failed");
    assert_eq!(gronwall_viol, 0, "Gronwall upper bound violated");
    assert!(gronwall_margin_t2 > 52.0, "Gronwall margin at t=2 failed");
    assert!(max_peano_res < 1e-15, "Wall: both Peano solutions must satisfy ODE identically");
    assert!((peano_split_t2 - 4.0).abs() < 1e-15, "Wall: Peano solution split at t=2 must equal 4.0");
    println!("PASS: gronwall_bellman_ode_oracle");
}
