// Pure-Rust exact numerical oracle for Wave-17 Batch 1 (Suite 182):
// Symplectic Stormer-Verlet Duffing Oscillator, Liouville Phase-Volume & Explicit Euler Blowup Wall
// Zero external crates; compiles with `rustc -O`.

fn duffing_h(q: f64, p: f64) -> f64 {
    0.5 * p * p + 0.5 * q * q + 0.25 * q * q * q * q
}

fn duffing_force(q: f64) -> f64 {
    -(q + q * q * q)
}

fn main() {
    // Nonlinear Duffing oscillator H(q,p) = p^2/2 + q^2/2 + q^4/4, initial state (q0=1.2, p0=0.0)
    // H0 = 0.5*1.44 + 0.25*2.0736 = 0.72 + 0.5184 = 1.2384 exact!
    let q0 = 1.2_f64;
    let p0 = 0.0_f64;
    let h0 = duffing_h(q0, p0);
    let dt = 0.05_f64;
    let steps = 20_000usize; // T = 1000.0!

    // 1. Symplectic Stormer-Verlet (kick-drift-kick): preserves symplectic 2-form dp ^ dq EXACTLY (det J == 1)!
    let (mut qv, mut pv) = (q0, p0);
    let mut max_verlet_dh = 0.0_f64;
    let mut max_liouville_err = 0.0_f64;
    for _ in 0..steps {
        // One-step Jacobian determinant check of kick-drift-kick:
        // Kick1: [[1, 0], [dt/2*f'(q), 1]] (det=1), Drift: [[1, dt], [0, 1]] (det=1), Kick2: det=1
        let fp1 = -(1.0 + 3.0 * qv * qv);
        let p_half = pv + 0.5 * dt * duffing_force(qv);
        let q_next = qv + dt * p_half;
        let fp2 = -(1.0 + 3.0 * q_next * q_next);
        let p_next = p_half + 0.5 * dt * duffing_force(q_next);
        // Exact 2x2 Jacobian of Verlet step:
        // dq'/dq = 1 + 0.5*dt^2*fp1, dq'/dp = dt
        // dp'/dq = 0.5*dt*fp1 + 0.5*dt*fp2*(1 + 0.5*dt^2*fp1), dp'/dp = 1 + 0.5*dt^2*fp2
        let j11 = 1.0 + 0.5 * dt * dt * fp1;
        let j12 = dt;
        let j21 = 0.5 * dt * fp1 + 0.5 * dt * fp2 * j11;
        let j22 = 1.0 + 0.5 * dt * dt * fp2;
        let det_j = j11 * j22 - j12 * j21;
        max_liouville_err = max_liouville_err.max((det_j - 1.0).abs());

        qv = q_next;
        pv = p_next;
        max_verlet_dh = max_verlet_dh.max((duffing_h(qv, pv) - h0).abs());
    }

    // 2. Honest Failure Wall: Explicit Euler (non-symplectic!)
    // One-step Jacobian is [[1, dt], [dt*f'(q), 1]] with det = 1 - dt^2*f'(q) = 1 + dt^2*(1 + 3*q^2) > 1 ALWAYS!
    // Phase space expands exponentially every step, blowing up energy catastrophically!
    let (mut qe, mut pe) = (q0, p0);
    let mut euler_steps_to_blowup = 0usize;
    let mut euler_h_100 = 0.0_f64;
    for s in 1..=2000 {
        let qn = qe + dt * pe;
        let pn = pe + dt * duffing_force(qe);
        qe = qn;
        pe = pn;
        let he = duffing_h(qe, pe);
        if s == 100 {
            euler_h_100 = he;
        }
        if he > 1e6 && euler_steps_to_blowup == 0 {
            euler_steps_to_blowup = s;
            break;
        }
    }
    let euler_det_step0 = 1.0 + dt * dt * (1.0 + 3.0 * q0 * q0); // 1 + 0.0025 * 5.32 = 1.0133 > 1!
    let euler_energy_ratio_100 = euler_h_100 / h0;

    assert!((h0 - 1.2384).abs() < 1e-14);
    assert!(max_liouville_err < 1e-14, "max_liouville_err={}", max_liouville_err);
    assert!(max_verlet_dh < 2e-3, "max_verlet_dh={}", max_verlet_dh);
    assert!(euler_det_step0 > 1.013);
    assert!(euler_energy_ratio_100 > 1.5, "euler_ratio={}", euler_energy_ratio_100);
    assert!(euler_steps_to_blowup > 0 && euler_steps_to_blowup < 600, "euler blowup={}", euler_steps_to_blowup);

    println!(
        "HAMILTON_JACOBI_SYMPLECTIC_ORACLE PASS | H0={:.6} max_liouville_err={:.3e} max_verlet_dh={:.6} | WALL_EULER_NONSYMPLECTIC det_step0={:.6} euler_ratio_100={:.4} blowup_step={}",
        h0, max_liouville_err, max_verlet_dh, euler_det_step0, euler_energy_ratio_100, euler_steps_to_blowup
    );
}
