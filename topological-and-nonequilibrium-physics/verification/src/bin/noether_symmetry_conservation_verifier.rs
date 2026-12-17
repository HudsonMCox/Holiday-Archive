// Pure-Rust Numerical Oracle: Noether's Theorem (Translation/Rotation/Time Symmetry <-> Momentum/L/Energy) & Breaking Wall
// Zero external crates, exact Velocity-Verlet symplectic integration of 2-body coupled spring-pendulum system.

fn main() {
    println!("=== WAVE-9 #1 ORACLE: NOETHER SYMMETRY CONSERVATION (P, L, E) & SYMMETRY-BREAKING WALL ===");
    // 1. Translation-invariant & rotation-invariant 2-body central harmonic system in 2D:
    // V(r1, r2) = 0.5 * k * ||r1 - r2||^2 (depends ONLY on ||r1 - r2|| => invariant under R^2 translation, SO(2) rotation, and time shift!)
    // Masses m1 = 1.5, m2 = 2.5, k = 3.0
    let m1 = 1.5f64;
    let m2 = 2.5f64;
    let k = 3.0f64;
    let mut r1 = [1.0f64, 0.2];
    let mut r2 = [-0.6f64, 0.8];
    let mut v1 = [0.4f64, 0.9];
    let mut v2 = [-0.1f64, -0.3];

    let total_p = |va: [f64; 2], vb: [f64; 2]| [m1 * va[0] + m2 * vb[0], m1 * va[1] + m2 * vb[1]];
    let total_l = |ra: [f64; 2], va: [f64; 2], rb: [f64; 2], vb: [f64; 2]| {
        m1 * (ra[0] * va[1] - ra[1] * va[0]) + m2 * (rb[0] * vb[1] - rb[1] * vb[0])
    };
    let total_e = |ra: [f64; 2], va: [f64; 2], rb: [f64; 2], vb: [f64; 2]| {
        let ke = 0.5 * m1 * (va[0] * va[0] + va[1] * va[1]) + 0.5 * m2 * (vb[0] * vb[0] + vb[1] * vb[1]);
        let dx = ra[0] - rb[0];
        let dy = ra[1] - rb[1];
        ke + 0.5 * k * (dx * dx + dy * dy)
    };
    let accel = |ra: [f64; 2], rb: [f64; 2]| {
        let fx = -k * (ra[0] - rb[0]);
        let fy = -k * (ra[1] - rb[1]);
        ([fx / m1, fy / m1], [-fx / m2, -fy / m2])
    };

    let p0 = total_p(v1, v2);
    let l0 = total_l(r1, v1, r2, v2);
    let e0 = total_e(r1, v1, r2, v2);
    let dt = 0.002f64;
    let steps = 10000usize;
    let mut max_p_err = 0.0f64;
    let mut max_l_err = 0.0f64;
    let mut max_e_err = 0.0f64;
    let (mut a1, mut a2) = accel(r1, r2);
    for _ in 0..steps {
        for c in 0..2 {
            v1[c] += 0.5 * dt * a1[c];
            v2[c] += 0.5 * dt * a2[c];
            r1[c] += dt * v1[c];
            r2[c] += dt * v2[c];
        }
        let (na1, na2) = accel(r1, r2);
        a1 = na1;
        a2 = na2;
        for c in 0..2 {
            v1[c] += 0.5 * dt * a1[c];
            v2[c] += 0.5 * dt * a2[c];
        }
        let p = total_p(v1, v2);
        let dp = ((p[0] - p0[0]).powi(2) + (p[1] - p0[1]).powi(2)).sqrt();
        let dl = (total_l(r1, v1, r2, v2) - l0).abs();
        let de = (total_e(r1, v1, r2, v2) - e0).abs();
        if dp > max_p_err { max_p_err = dp; }
        if dl > max_l_err { max_l_err = dl; }
        if de > max_e_err { max_e_err = de; }
    }
    println!(
        "[1] Exact Noether Conservation (10,000 Verlet steps, T=20): max|dP|={:.2e} (trans) | max|dL|={:.2e} (SO(2) rot) | max|dE|={:.2e} (time shift)",
        max_p_err, max_l_err, max_e_err
    );

    // 2. Broken Rotational Symmetry (anisotropic external potential V_ext = 0.5*(x^2 + 4*y^2)) preserves E but breaks L!
    let mut rx = 1.0f64;
    let mut ry = 0.5f64;
    let mut vx = 0.2f64;
    let mut vy = 0.8f64;
    let l_aniso0 = rx * vy - ry * vx;
    let e_aniso0 = 0.5 * (vx * vx + vy * vy) + 0.5 * (rx * rx + 4.0 * ry * ry);
    let mut max_l_aniso_drift = 0.0f64;
    let mut max_e_aniso_err = 0.0f64;
    for _ in 0..5000 {
        vx += 0.5 * dt * (-rx);
        vy += 0.5 * dt * (-4.0 * ry);
        rx += dt * vx;
        ry += dt * vy;
        vx += 0.5 * dt * (-rx);
        vy += 0.5 * dt * (-4.0 * ry);
        max_l_aniso_drift = max_l_aniso_drift.max((rx * vy - ry * vx - l_aniso0).abs());
        let e = 0.5 * (vx * vx + vy * vy) + 0.5 * (rx * rx + 4.0 * ry * ry);
        max_e_aniso_err = max_e_aniso_err.max((e - e_aniso0).abs());
    }
    println!(
        "[2] Anisotropic Oscillator (breaks SO(2), keeps time shift): max|dE|={:.2e} (conserved!) vs max|dL|={:.4} (BROKEN!)",
        max_e_aniso_err, max_l_aniso_drift
    );

    // 3. Honest Explicit Time-Dependence Wall (parametric pumping k(t) = 1 + 0.5*sin(2t)):
    // Breaks time-translation symmetry => mechanical energy E(t) is NOT conserved!
    let mut x = 1.0f64;
    let mut v = 0.0f64;
    let e_pump0 = 0.5 * v * v + 0.5 * 1.0 * x * x;
    let mut max_e_pump_drift = 0.0f64;
    for step in 0..5000 {
        let t = (step as f64) * dt;
        let kt = 1.0 + 0.5 * (2.0 * t).sin();
        v += 0.5 * dt * (-kt * x);
        x += dt * v;
        let kt2 = 1.0 + 0.5 * (2.0 * (t + dt)).sin();
        v += 0.5 * dt * (-kt2 * x);
        let et = 0.5 * v * v + 0.5 * kt2 * x * x;
        max_e_pump_drift = max_e_pump_drift.max((et - e_pump0).abs());
    }
    println!(
        "[3] Honest Parametric Time-Breaking Wall (k(t)=1+0.5 sin(2t)): max|dE|={:.4} ({:.1}x initial energy -> Noether energy conservation destroyed!)",
        max_e_pump_drift, max_e_pump_drift / e_pump0
    );
}
