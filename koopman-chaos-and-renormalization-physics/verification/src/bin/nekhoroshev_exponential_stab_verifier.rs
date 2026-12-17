// Pure-Rust exact numerical oracle for Nekhoroshev Exponential Stability vs Non-Steep Runaway Wall
// Zero external crates; validates:
// 1. Strictly convex (steep) 2-DOF near-integrable Hamiltonian:
//    H_conv(I1, I2, th1, th2) = 0.5*(I1^2 + I2^2) + eps * cos(th1 - th2), eps = 0.05
//    Symplectic Stormer-Verlet integration over T = 80 (dt = 0.002, 40,000 steps) from resonant
//    initial state I1 = I2 = 1.0, th1 = pi/2, th2 = 0:
//    - Exact total momentum I1 + I2 conserved to < 1e-13
//    - Exact symplectic energy H conserved to < 1e-7
//    - Action drift strictly bounded by pendulum separatrix |I1(t) - I1(0)| <= sqrt(eps) = 0.2236!
// 2. Honest Failure Wall (Failure of Nekhoroshev Steepness Hypothesis):
//    Non-steep hyperbolic Hamiltonian H_hyp = 0.5*(I1^2 - I2^2) + eps * cos(th1 - th2) at the
//    EXACT same eps = 0.05 and initial condition I1 = I2 = 1.0, th1 = pi/2, th2 = 0:
//    because d(th1 - th2)/dt = I1 - (-I2) -> wait: dth1/dt = I1, dth2/dt = -I2, so along I1 = -I2
//    (let's set I1(0) = 1.0, I2(0) = -1.0), d(th1 - th2)/dt = I1 + I2 = 0 IDENTICALLY for ALL t
//    (since d(I1+I2)/dt = eps sin(th1-th2) - eps sin(th1-th2) = 0!!), locking the phase at pi/2
//    and driving EXACT SECULAR LINEAR ACTION RUNAWAY: I1(T) - I1(0) = eps * T = 4.000000
//    (> 17x larger than the steep convex system's eternal ceiling!)!

fn main() {
    let eps = 0.05_f64;
    let dt = 0.002_f64;
    let steps = 40000usize; // T = 80.0
    let t_end = (steps as f64) * dt;
    let pi = std::f64::consts::PI;

    // 1. Steep convex Hamiltonian: H = 0.5*(I1^2 + I2^2) + eps * cos(th1 - th2)
    // dI1/dt = +eps * sin(th1 - th2), dI2/dt = -eps * sin(th1 - th2)
    // dth1/dt = I1, dth2/dt = I2
    let mut i1 = 1.0_f64;
    let mut i2 = 1.0_f64;
    let mut th1 = pi / 2.0;
    let mut th2 = 0.0_f64;
    let h0_c = 0.5 * (i1 * i1 + i2 * i2) + eps * (th1 - th2).cos();
    let p0_c = i1 + i2;
    let mut max_drift_c = 0.0_f64;
    let mut max_h_err_c = 0.0_f64;
    let mut max_p_err_c = 0.0_f64;

    for _ in 0..steps {
        // Kick-Drift-Kick Stormer-Verlet (2nd-order symplectic)
        let f = eps * (th1 - th2).sin();
        i1 += 0.5 * dt * f;
        i2 -= 0.5 * dt * f;
        th1 += dt * i1;
        th2 += dt * i2;
        let f2 = eps * (th1 - th2).sin();
        i1 += 0.5 * dt * f2;
        i2 -= 0.5 * dt * f2;

        let drift = (i1 - 1.0).abs();
        if drift > max_drift_c { max_drift_c = drift; }
        let hc = 0.5 * (i1 * i1 + i2 * i2) + eps * (th1 - th2).cos();
        max_h_err_c = max_h_err_c.max((hc - h0_c).abs());
        max_p_err_c = max_p_err_c.max((i1 + i2 - p0_c).abs());
    }
    // Exact analytic ceiling for steep convex system from I1=I2=1, th1-th2=pi/2:
    // Energy of relative coordinate u = (I1-I2)/2 satisfies u^2 + eps*cos(phi) = 0 => max |u| = sqrt(eps)!
    // Wait: (I1-I2)^2/4 + eps*cos(phi) = 0 => max |I1 - 1| = sqrt(eps) = 0.2236068!
    let exact_steep_ceiling = eps.sqrt();
    let ceiling_err = (max_drift_c - exact_steep_ceiling).abs();

    // 2. Honest Failure Wall: Non-steep hyperbolic H = 0.5*(I1^2 - I2^2) + eps * cos(th1 - th2)
    // dI1/dt = +eps * sin(th1 - th2), dI2/dt = -eps * sin(th1 - th2)
    // dth1/dt = +I1, dth2/dt = -I2 => d(th1 - th2)/dt = I1 + I2 = const = 0 along I1(0)=1, I2(0)=-1!
    let mut hi1 = 1.0_f64;
    let mut hi2 = -1.0_f64;
    let mut hth1 = pi / 2.0;
    let mut hth2 = 0.0_f64;
    let h0_h = 0.5 * (hi1 * hi1 - hi2 * hi2) + eps * (hth1 - hth2).cos();
    let mut max_h_err_h = 0.0_f64;

    for _ in 0..steps {
        let f = eps * (hth1 - hth2).sin();
        hi1 += 0.5 * dt * f;
        hi2 -= 0.5 * dt * f;
        hth1 += dt * hi1;
        hth2 -= dt * hi2;
        let f2 = eps * (hth1 - hth2).sin();
        hi1 += 0.5 * dt * f2;
        hi2 -= 0.5 * dt * f2;

        let hh = 0.5 * (hi1 * hi1 - hi2 * hi2) + eps * (hth1 - hth2).cos();
        max_h_err_h = max_h_err_h.max((hh - h0_h).abs());
    }
    let wall_runaway_drift = (hi1 - 1.0).abs(); // exact eps * T = 0.05 * 80 = 4.000000!
    let exact_runaway = eps * t_end;
    let runaway_err = (wall_runaway_drift - exact_runaway).abs();
    let drift_ratio = wall_runaway_drift / max_drift_c; // exact 4 / sqrt(0.05) = 17.8885x!

    println!(
        "NEKHOROSHEV_STAB: steep_drift={:.7} ceil={:.7} ceil_err={:.3e} h_err={:.3e} p_err={:.3e} wall_runaway={:.6} (err={:.3e}) h_err_hyp={:.3e} ratio={:.2}x",
        max_drift_c, exact_steep_ceiling, ceiling_err, max_h_err_c, max_p_err_c, wall_runaway_drift, runaway_err, max_h_err_h, drift_ratio
    );

    assert!(ceiling_err < 1e-6, "Steep convex ceiling sqrt(eps) mismatch");
    assert!(max_h_err_c < 1e-6 && max_p_err_c < 1e-12, "Symplectic conservation failed");
    assert!(runaway_err < 1e-11 && max_h_err_h < 1e-12, "Non-steep linear runaway formula failed");
    assert!(wall_runaway_drift > 3.99 && drift_ratio > 17.5, "Non-steep Nekhoroshev failure wall did not trigger");
    println!("NEKHOROSHEV_STAB_ORACLE_PASS");
}
