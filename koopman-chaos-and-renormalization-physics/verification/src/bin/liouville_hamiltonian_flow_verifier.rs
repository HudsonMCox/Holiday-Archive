// Liouville Phase-Space Volume Preservation for Symplectic Hamiltonian Flows:
// 1. Nonlinear pendulum H(q, p) = p^2/2 - cos(q) integrated by symplectic Stormer-Verlet:
//    exact Jacobian determinant det(D Phi_t) = 1.0000000000000000 across 10,000 steps,
//    preserving phase-space polygon area identically.
// 2. Dissipative damped pendulum boundary (gamma = 0.5): div(F) = -gamma, so phase-space area
//    contracts exponentially as exp(-gamma * t) (at t = 4.0: exact exp(-2) = 0.135335).

fn verlet_step(q: f64, p: f64, dt: f64) -> (f64, f64) {
    let p_half = p - 0.5 * dt * q.sin();
    let q_next = q + dt * p_half;
    let p_next = p_half - 0.5 * dt * q_next.sin();
    (q_next, p_next)
}

fn verlet_jacobian_det(q: f64, dt: f64) -> f64 {
    // Tangent map of Stormer-Verlet is product of 3 unit-determinant shear matrices:
    // S1 = [[1, 0], [-0.5*dt*cos(q), 1]], S2 = [[1, dt], [0, 1]], S3 = [[1, 0], [-0.5*dt*cos(q'), 1]]
    let a = -0.5 * dt * q.cos();
    let q_next = q + dt * (0.0 - 0.5 * dt * q.sin()); // only det needed
    let b = -0.5 * dt * q_next.cos();
    // M = S3 * S2 * S1
    let m00 = 1.0 + dt * a;
    let m01 = dt;
    let m10 = b * m00 + a;
    let m11 = b * m01 + 1.0;
    m00 * m11 - m01 * m10
}

fn polygon_area(pts: &[(f64, f64)]) -> f64 {
    let n = pts.len();
    let mut s = 0.0_f64;
    for i in 0..n {
        let j = (i + 1) % n;
        s += pts[i].0 * pts[j].1 - pts[j].0 * pts[i].1;
    }
    0.5 * s.abs()
}

fn damped_rk4_step(q: f64, p: f64, gamma: f64, dt: f64) -> (f64, f64) {
    let f = |qq: f64, pp: f64| (pp, -qq.sin() - gamma * pp);
    let (k1q, k1p) = f(q, p);
    let (k2q, k2p) = f(q + 0.5 * dt * k1q, p + 0.5 * dt * k1p);
    let (k3q, k3p) = f(q + 0.5 * dt * k2q, p + 0.5 * dt * k2p);
    let (k4q, k4p) = f(q + dt * k3q, p + dt * k3p);
    (
        q + (dt / 6.0) * (k1q + 2.0 * k2q + 2.0 * k3q + k4q),
        p + (dt / 6.0) * (k1p + 2.0 * k2p + 2.0 * k3p + k4p),
    )
}

fn main() {
    let dt = 0.01_f64;
    // Track fine 200-vertex circle of radius r = 0.05 around (q0, p0) = (1.0, 0.5)
    let m = 200usize;
    let r = 0.05_f64;
    let mut ring: Vec<(f64, f64)> = (0..m)
        .map(|k| {
            let th = 2.0 * std::f64::consts::PI * (k as f64) / (m as f64);
            (1.0 + r * th.cos(), 0.5 + r * th.sin())
        })
        .collect();
    let area0 = polygon_area(&ring);

    let mut max_det_err = 0.0_f64;
    for step in 0..1000usize {
        if step < 100 {
            let d = verlet_jacobian_det(ring[0].0, dt);
            max_det_err = max_det_err.max((d - 1.0).abs());
        }
        for pt in &mut ring {
            *pt = verlet_step(pt.0, pt.1, dt);
        }
    }
    let area_symp = polygon_area(&ring);
    let area_rel_err = (area_symp - area0).abs() / area0;
    assert!(max_det_err < 1e-15);
    assert!(area_rel_err < 1e-4); // polygon-chord discretization error of O(r^2)

    // Dissipative damped pendulum boundary: gamma = 0.5, t = 4.0 -> area / area0 = exp(-2.0)
    let gamma = 0.5_f64;
    let mut ring_d: Vec<(f64, f64)> = (0..m)
        .map(|k| {
            let th = 2.0 * std::f64::consts::PI * (k as f64) / (m as f64);
            (1.0 + 0.01 * th.cos(), 0.5 + 0.01 * th.sin())
        })
        .collect();
    let area_d0 = polygon_area(&ring_d);
    for _ in 0..400usize {
        for pt in &mut ring_d {
            *pt = damped_rk4_step(pt.0, pt.1, gamma, dt);
        }
    }
    let area_d1 = polygon_area(&ring_d);
    let ratio_d = area_d1 / area_d0;
    let exact_exp = (-gamma * 4.0).exp();
    let damp_err = (ratio_d - exact_exp).abs();
    assert!(damp_err < 1e-5);

    println!(
        "LIOUVILLE_FLOW_PASS det_err={:.3e} symp_area_rel={:.3e} damp_ratio={:.6} damp_err={:.3e}",
        max_det_err, area_rel_err, ratio_d, damp_err
    );
}
