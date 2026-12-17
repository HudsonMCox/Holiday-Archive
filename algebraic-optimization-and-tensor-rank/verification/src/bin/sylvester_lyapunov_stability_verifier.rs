// Pure-Rust exact numerical oracle for Wave-15 Batch 1 (Suite 166):
// Continuous-Time Lyapunov Equation A^T P + P A = -Q, Hurwitz Stability & Unstable RHP Pole Wall
// Zero external crates; compiles with `rustc -O`.

fn solve_2x2_lyapunov(a: [[f64; 2]; 2], q: [[f64; 2]; 2]) -> [[f64; 2]; 2] {
    // Symmetric P = [[p11, p12], [p12, p22]] solves linear 3x3 system:
    // 2 a11 p11 + 2 a21 p12 = -q11
    // a12 p11 + (a11 + a22) p12 + a21 p22 = -q12
    // 2 a12 p12 + 2 a22 p22 = -q22
    let mut m = [
        [2.0 * a[0][0], 2.0 * a[1][0], 0.0, -q[0][0]],
        [a[0][1], a[0][0] + a[1][1], a[1][0], -q[0][1]],
        [0.0, 2.0 * a[0][1], 2.0 * a[1][1], -q[1][1]],
    ];
    for i in 0..3 {
        let mut piv = i;
        for r in (i + 1)..3 {
            if m[r][i].abs() > m[piv][i].abs() {
                piv = r;
            }
        }
        m.swap(i, piv);
        let d = m[i][i];
        for c in i..4 {
            m[i][c] /= d;
        }
        for r in 0..3 {
            if r != i {
                let f = m[r][i];
                for c in i..4 {
                    m[r][c] -= f * m[i][c];
                }
            }
        }
    }
    [[m[0][3], m[1][3]], [m[1][3], m[2][3]]]
}

fn lyap_res(a: [[f64; 2]; 2], p: [[f64; 2]; 2], q: [[f64; 2]; 2]) -> f64 {
    let mut err = 0.0_f64;
    for i in 0..2 {
        for j in 0..2 {
            let mut s = q[i][j];
            for k in 0..2 {
                s += a[k][i] * p[k][j] + p[i][k] * a[k][j];
            }
            err = err.max(s.abs());
        }
    }
    err
}

fn main() {
    // 1. Hurwitz-stable damped oscillator A = [[0, 1], [-2, -3]] (eigenvalues -1, -2 < 0), Q = I_2
    // Exact rational solution:
    // 2*0*p11 + 2*(-2)*p12 = -1 => p12 = 1/4 = 0.25
    // 2*1*p12 + 2*(-3)*p22 = -1 => 0.5 - 6*p22 = -1 => p22 = 1/4 = 0.25
    // 1*p11 + (-3)*p12 + (-2)*p22 = 0 => p11 = 3/4 + 2/4 = 5/4 = 1.25!
    // P = [[5/4, 1/4], [1/4, 1/4]], det(P) = 5/16 - 1/16 = 4/16 = 1/4 > 0 => STRICTLY SPD!
    let a = [[0.0, 1.0], [-2.0, -3.0]];
    let q = [[1.0, 0.0], [0.0, 1.0]];
    let p = solve_2x2_lyapunov(a, q);
    let res = lyap_res(a, p, q);
    let exact_err = (p[0][0] - 1.25).abs().max((p[0][1] - 0.25).abs()).max((p[1][1] - 0.25).abs());
    let det_p = p[0][0] * p[1][1] - p[0][1] * p[1][0];

    // 2. Verify exact Lyapunov dissipation along RK4 trajectory: d/dt (x^T P x) = -||x||_2^2 < 0!
    let mut x = [1.5_f64, -0.7];
    let dt = 0.01;
    let mut v_prev = x[0] * x[0] * p[0][0] + 2.0 * x[0] * x[1] * p[0][1] + x[1] * x[1] * p[1][1];
    let v0 = v_prev;
    let mut mono_viol = 0usize;
    let mut max_deriv_err = 0.0_f64;
    for _ in 0..500 {
        let f = |s: [f64; 2]| [a[0][0] * s[0] + a[0][1] * s[1], a[1][0] * s[0] + a[1][1] * s[1]];
        let dx = f(x);
        // Exact analytical dV/dt = 2 x^T P (A x) vs -||x||^2
        let dv_exact = 2.0 * (x[0] * (p[0][0] * dx[0] + p[0][1] * dx[1]) + x[1] * (p[1][0] * dx[0] + p[1][1] * dx[1]));
        let neg_norm2 = -(x[0] * x[0] + x[1] * x[1]);
        max_deriv_err = max_deriv_err.max((dv_exact - neg_norm2).abs());

        let k1 = f(x);
        let k2 = f([x[0] + 0.5 * dt * k1[0], x[1] + 0.5 * dt * k1[1]]);
        let k3 = f([x[0] + 0.5 * dt * k2[0], x[1] + 0.5 * dt * k2[1]]);
        let k4 = f([x[0] + dt * k3[0], x[1] + dt * k3[1]]);
        x[0] += dt * (k1[0] + 2.0 * k2[0] + 2.0 * k3[0] + k4[0]) / 6.0;
        x[1] += dt * (k1[1] + 2.0 * k2[1] + 2.0 * k3[1] + k4[1]) / 6.0;
        let v_cur = x[0] * x[0] * p[0][0] + 2.0 * x[0] * x[1] * p[0][1] + x[1] * x[1] * p[1][1];
        if v_cur > v_prev + 1e-15 {
            mono_viol += 1;
        }
        v_prev = v_cur;
    }

    // 3. Honest Failure Wall: Unstable Right-Half-Plane Pole A_u = [[0, 1], [2, 1]] (eigenvalues +2, -1)
    // Unique Lyapunov solution P_u has det(P_u) < 0 (INDEFINITE!) and trajectory blows up exponentially!
    let a_u = [[0.0, 1.0], [2.0, 1.0]];
    let p_u = solve_2x2_lyapunov(a_u, q);
    let res_u = lyap_res(a_u, p_u, q);
    let det_pu = p_u[0][0] * p_u[1][1] - p_u[0][1] * p_u[1][0]; // strictly negative!
    let mut xu = [1.0_f64, 0.0];
    for _ in 0..300 {
        let f = |s: [f64; 2]| [a_u[0][0] * s[0] + a_u[0][1] * s[1], a_u[1][0] * s[0] + a_u[1][1] * s[1]];
        let k1 = f(xu);
        let k2 = f([xu[0] + 0.5 * dt * k1[0], xu[1] + 0.5 * dt * k1[1]]);
        let k3 = f([xu[0] + 0.5 * dt * k2[0], xu[1] + 0.5 * dt * k2[1]]);
        let k4 = f([xu[0] + dt * k3[0], xu[1] + dt * k3[1]]);
        xu[0] += dt * (k1[0] + 2.0 * k2[0] + 2.0 * k3[0] + k4[0]) / 6.0;
        xu[1] += dt * (k1[1] + 2.0 * k2[1] + 2.0 * k3[1] + k4[1]) / 6.0;
    }
    let unstable_norm_t3 = xu[0].hypot(xu[1]);

    assert!(res < 1e-15 && exact_err < 1e-15);
    assert!((det_p - 0.25).abs() < 1e-15);
    assert_eq!(mono_viol, 0);
    assert!(max_deriv_err < 1e-14);
    assert!(v_prev < 1e-4 * v0);
    assert!(res_u < 1e-15);
    assert!(det_pu < -0.1, "unstable P_u should be indefinite: det={}", det_pu);
    assert!(unstable_norm_t3 > 200.0, "unstable trajectory did not blow up: {}", unstable_norm_t3);

    println!(
        "SYLVESTER_LYAPUNOV_STABILITY_ORACLE PASS | res={:.3e} exact_err={:.3e} det_p={:.6} mono_viol={}/500 max_deriv_err={:.3e} v_final={:.3e} | WALL_UNSTABLE_RHP res_u={:.3e} pu11={:.6} det_pu={:.6} norm_t3={:.4}",
        res, exact_err, det_p, mono_viol, max_deriv_err, v_prev, res_u, p_u[0][0], det_pu, unstable_norm_t3
    );
}
