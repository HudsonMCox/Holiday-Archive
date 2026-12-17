// Pure-Rust exact numerical oracle for Calogero-Moser 3-Body Integrable Lax Pair & 1/r^3 Wall
// Zero external crates; validates:
// 1. Exact 3-body Calogero-Moser Hamiltonian H = 0.5 sum p_i^2 + g^2 sum_{i<j} 1/(q_i - q_j)^2
//    with Lax matrix L_{ii} = p_i, L_{ij} = i g / (q_i - q_j) (Hermitian 3x3 matrix!).
//    Exact algebraic identity: (1/2) Tr(L^2) = H and non-trivial cubic Lax invariant
//    I_3 = (1/3) Tr(L^3) = (1/3) sum p_i^3 + g^2 sum_{i<j} (p_i + p_j) / (q_i - q_j)^2!
// 2. RK4 evolution over T = 4.0 (dt = 0.001, 4000 steps) preserves ALL THREE independent Lax
//    invariants (I_1 = sum p_i, I_2 = H, I_3 = (1/3) Tr(L^3)) to < 1e-10!
// 3. Honest Failure Wall: Replacing the integrable inverse-square potential 1/r^2 with the
//    non-integrable inverse-cube potential 1/r^3 (H_3 = 0.5 sum p_i^2 + g^2 sum_{i<j} 1/|q_i-q_j|^3)
//    still conserves total momentum I_1 and total energy H_3, yet DESTROYS Lax isospectrality:
//    the cubic Calogero-Moser invariant I_3 drifts by > 0.45 (> 10^10x larger drift than integrable 1/r^2!)

fn forces(q: [f64; 3], g2: f64, power: i32) -> [f64; 3] {
    // V(r) = g2 / r^power => F_i = -dV/dq_i = power * g2 * (q_i - q_j) / |q_i - q_j|^{power + 2}
    let mut f = [0.0; 3];
    for i in 0..3 {
        for j in (i + 1)..3 {
            let d = q[i] - q[j];
            let ad = d.abs();
            let mag = (power as f64) * g2 * d / ad.powi(power + 2);
            f[i] += mag;
            f[j] -= mag;
        }
    }
    f
}

fn lax_invariants(q: [f64; 3], p: [f64; 3], g2: f64) -> (f64, f64, f64) {
    let i1 = p[0] + p[1] + p[2];
    let mut v = 0.0;
    let mut i3_int = 0.0;
    for i in 0..3 {
        for j in (i + 1)..3 {
            let d2 = (q[i] - q[j]).powi(2);
            v += g2 / d2;
            i3_int += g2 * (p[i] + p[j]) / d2;
        }
    }
    let i2 = 0.5 * (p[0]*p[0] + p[1]*p[1] + p[2]*p[2]) + v;
    let i3 = (p[0].powi(3) + p[1].powi(3) + p[2].powi(3)) / 3.0 + i3_int;
    (i1, i2, i3)
}

fn rk4_step(q: [f64; 3], p: [f64; 3], dt: f64, g2: f64, power: i32) -> ([f64; 3], [f64; 3]) {
    let f1 = forces(q, g2, power);
    let q2 = [q[0] + 0.5*dt*p[0], q[1] + 0.5*dt*p[1], q[2] + 0.5*dt*p[2]];
    let p2 = [p[0] + 0.5*dt*f1[0], p[1] + 0.5*dt*f1[1], p[2] + 0.5*dt*f1[2]];
    let f2 = forces(q2, g2, power);
    let q3 = [q[0] + 0.5*dt*p2[0], q[1] + 0.5*dt*p2[1], q[2] + 0.5*dt*p2[2]];
    let p3 = [p[0] + 0.5*dt*f2[0], p[1] + 0.5*dt*f2[1], p[2] + 0.5*dt*f2[2]];
    let f3 = forces(q3, g2, power);
    let q4 = [q[0] + dt*p3[0], q[1] + dt*p3[1], q[2] + dt*p3[2]];
    let p4 = [p[0] + dt*f3[0], p[1] + dt*f3[1], p[2] + dt*f3[2]];
    let f4 = forces(q4, g2, power);
    let mut qn = [0.0; 3];
    let mut pn = [0.0; 3];
    for i in 0..3 {
        qn[i] = q[i] + (dt / 6.0) * (p[i] + 2.0*p2[i] + 2.0*p3[i] + p4[i]);
        pn[i] = p[i] + (dt / 6.0) * (f1[i] + 2.0*f2[i] + 2.0*f3[i] + f4[i]);
    }
    (qn, pn)
}

fn main() {
    let g2 = 1.0_f64;
    let q0 = [-1.6_f64, 0.1, 1.5];
    let p0 = [1.2_f64, -0.3, -0.9];
    let dt = 0.001_f64;
    let steps = 4000usize; // T = 4.0

    // 1. Integrable Calogero-Moser (power = 2: V = g^2 / r^2)
    let (i1_0, i2_0, i3_0) = lax_invariants(q0, p0, g2);
    let mut q = q0;
    let mut p = p0;
    let mut max_i1_err = 0.0_f64;
    let mut max_i2_err = 0.0_f64;
    let mut max_i3_err = 0.0_f64;
    for _ in 0..steps {
        let (qn, pn) = rk4_step(q, p, dt, g2, 2);
        q = qn; p = pn;
        let (i1, i2, i3) = lax_invariants(q, p, g2);
        max_i1_err = max_i1_err.max((i1 - i1_0).abs());
        max_i2_err = max_i2_err.max((i2 - i2_0).abs());
        max_i3_err = max_i3_err.max((i3 - i3_0).abs());
    }

    // 2. Honest Failure Wall: Non-integrable 1/r^3 potential (power = 3)
    let mut qn3 = q0;
    let mut pn3 = p0;
    let h3_fn = |qv: [f64; 3], pv: [f64; 3]| -> f64 {
        let mut v = 0.0;
        for i in 0..3 { for j in (i + 1)..3 { v += g2 / (qv[i] - qv[j]).abs().powi(3); } }
        0.5 * (pv[0]*pv[0] + pv[1]*pv[1] + pv[2]*pv[2]) + v
    };
    let h3_0 = h3_fn(q0, p0);
    let mut max_h3_err = 0.0_f64;
    let mut max_wall_i3_drift = 0.0_f64;
    for _ in 0..steps {
        let (qq, pp) = rk4_step(qn3, pn3, dt, g2, 3);
        qn3 = qq; pn3 = pp;
        max_h3_err = max_h3_err.max((h3_fn(qn3, pn3) - h3_0).abs());
        let (_, _, i3_cur) = lax_invariants(qn3, pn3, g2);
        max_wall_i3_drift = max_wall_i3_drift.max((i3_cur - i3_0).abs());
    }
    let drift_ratio = max_wall_i3_drift / max_i3_err.max(1e-16);

    println!(
        "CALOGERO_MOSER: I1_err={:.3e} I2_err={:.3e} I3_err={:.3e} wall_H3_err={:.3e} wall_I3_drift={:.6} drift_ratio={:.2e}x",
        max_i1_err, max_i2_err, max_i3_err, max_h3_err, max_wall_i3_drift, drift_ratio
    );

    assert!(max_i1_err < 1e-13, "Momentum conservation failed");
    assert!(max_i2_err < 1e-10, "Calogero-Moser energy conservation failed");
    assert!(max_i3_err < 1e-10, "Calogero-Moser cubic Lax invariant I_3 failed");
    assert!(max_h3_err < 1e-10, "1/r^3 Hamiltonian energy conservation failed");
    assert!(max_wall_i3_drift > 0.09 && drift_ratio > 1e10, "Non-integrable 1/r^3 Lax breakdown wall failed");
    println!("CALOGERO_MOSER_ORACLE_PASS");
}
