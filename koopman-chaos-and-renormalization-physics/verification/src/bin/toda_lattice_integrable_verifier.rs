fn sym_eigs_jacobi(mut a: Vec<Vec<f64>>) -> Vec<f64> {
    let n = a.len();
    for _ in 0..800 {
        let mut p = 0;
        let mut q = 1;
        let mut max_off = 0.0_f64;
        for i in 0..n {
            for j in (i + 1)..n {
                let v = a[i][j].abs();
                if v > max_off { max_off = v; p = i; q = j; }
            }
        }
        if max_off < 1e-15 { break; }
        let app = a[p][p];
        let aqq = a[q][q];
        let apq = a[p][q];
        let tau = (aqq - app) / (2.0 * apq);
        let t = if tau >= 0.0 { 1.0 / (tau + (1.0 + tau * tau).sqrt()) } else { -1.0 / (-tau + (1.0 + tau * tau).sqrt()) };
        let c = 1.0 / (1.0 + t * t).sqrt();
        let s = t * c;
        for i in 0..n {
            if i != p && i != q {
                let aip = a[i][p];
                let aiq = a[i][q];
                a[i][p] = c * aip - s * aiq;
                a[p][i] = a[i][p];
                a[i][q] = s * aip + c * aiq;
                a[q][i] = a[i][q];
            }
        }
        a[p][p] = app - t * apq;
        a[q][q] = aqq + t * apq;
        a[p][q] = 0.0;
        a[q][p] = 0.0;
    }
    let mut eigs: Vec<f64> = (0..n).map(|i| a[i][i]).collect();
    eigs.sort_by(|x, y| x.partial_cmp(y).unwrap());
    eigs
}

fn lax_matrix(q: &[f64; 4], p: &[f64; 4]) -> Vec<Vec<f64>> {
    // Flaschka variables for open 4-particle Toda lattice:
    // b_k = -p_k / 2, a_k = 1/2 * exp((q_k - q_{k+1}) / 2)
    let mut l = vec![vec![0.0_f64; 4]; 4];
    for k in 0..4 {
        l[k][k] = -0.5 * p[k];
    }
    for k in 0..3 {
        let ak = 0.5 * (0.5 * (q[k] - q[k + 1])).exp();
        l[k][k + 1] = ak;
        l[k + 1][k] = ak;
    }
    l
}

fn trace_pow3(l: &[Vec<f64>]) -> f64 {
    let n = l.len();
    let mut l2 = vec![vec![0.0; n]; n];
    for i in 0..n {
        for j in 0..n {
            for k in 0..n { l2[i][j] += l[i][k] * l[k][j]; }
        }
    }
    let mut tr3 = 0.0;
    for i in 0..n {
        for j in 0..n { tr3 += l2[i][j] * l[j][i]; }
    }
    tr3
}

fn integrate(mut q: [f64; 4], mut p: [f64; 4], cubic_pert: f64, dt: f64, steps: usize) -> (f64, f64, f64) {
    let force = |qv: &[f64; 4]| -> [f64; 4] {
        // Toda V(r) = exp(r), dV/dr = exp(r); perturbation + cubic_pert * r^4/4 => force_pert = cubic_pert * r^3
        let mut f = [0.0; 4];
        for k in 0..3 {
            let r = qv[k] - qv[k + 1];
            let bond = r.exp() + cubic_pert * r.powi(3);
            f[k] -= bond;
            f[k + 1] += bond;
        }
        f
    };
    let eigs0 = sym_eigs_jacobi(lax_matrix(&q, &p));
    let i3_0 = trace_pow3(&lax_matrix(&q, &p));
    let ham = |qv: &[f64; 4], pv: &[f64; 4]| -> f64 {
        let kin: f64 = pv.iter().map(|v| 0.5 * v * v).sum();
        let mut pot = 0.0;
        for k in 0..3 {
            let r = qv[k] - qv[k + 1];
            pot += r.exp() + 0.25 * cubic_pert * r.powi(4);
        }
        kin + pot
    };
    let h0 = ham(&q, &p);
    let mut max_eig_drift = 0.0_f64;
    let mut max_i3_drift = 0.0_f64;
    let mut max_h_drift = 0.0_f64;

    for _ in 0..steps {
        // 4th-order RK4
        let f1 = force(&q);
        let q2 = [q[0] + 0.5 * dt * p[0], q[1] + 0.5 * dt * p[1], q[2] + 0.5 * dt * p[2], q[3] + 0.5 * dt * p[3]];
        let p2 = [p[0] + 0.5 * dt * f1[0], p[1] + 0.5 * dt * f1[1], p[2] + 0.5 * dt * f1[2], p[3] + 0.5 * dt * f1[3]];
        let f2 = force(&q2);
        let q3 = [q[0] + 0.5 * dt * p2[0], q[1] + 0.5 * dt * p2[1], q[2] + 0.5 * dt * p2[2], q[3] + 0.5 * dt * p2[3]];
        let p3 = [p[0] + 0.5 * dt * f2[0], p[1] + 0.5 * dt * f2[1], p[2] + 0.5 * dt * f2[2], p[3] + 0.5 * dt * f2[3]];
        let f3 = force(&q3);
        let q4 = [q[0] + dt * p3[0], q[1] + dt * p3[1], q[2] + dt * p3[2], q[3] + dt * p3[3]];
        let p4 = [p[0] + dt * f3[0], p[1] + dt * f3[1], p[2] + dt * f3[2], p[3] + dt * f3[3]];
        let f4 = force(&q4);
        for k in 0..4 {
            q[k] += (dt / 6.0) * (p[k] + 2.0 * p2[k] + 2.0 * p3[k] + p4[k]);
            p[k] += (dt / 6.0) * (f1[k] + 2.0 * f2[k] + 2.0 * f3[k] + f4[k]);
        }
        let l = lax_matrix(&q, &p);
        let eigs = sym_eigs_jacobi(l.clone());
        let ed = eigs.iter().zip(eigs0.iter()).map(|(a, b)| (a - b).abs()).fold(0.0_f64, f64::max);
        let i3d = (trace_pow3(&l) - i3_0).abs();
        let hd = (ham(&q, &p) - h0).abs();
        max_eig_drift = max_eig_drift.max(ed);
        max_i3_drift = max_i3_drift.max(i3d);
        max_h_drift = max_h_drift.max(hd);
    }
    (max_eig_drift, max_i3_drift, max_h_drift)
}

fn main() {
    let q0 = [-1.4_f64, -0.3, 0.5, 1.8];
    let p0 = [0.9_f64, -0.4, 0.7, -1.2];

    // 1. Integrable 4-particle Toda lattice: Flaschka Lax eigenvalues & cubic invariant Tr(L^3) conserved to < 1e-11!
    let (eig_d, i3_d, h_d) = integrate(q0, p0, 0.0, 0.002, 2000);

    // 2. Honest Failure Wall: Non-integrable quartic anharmonic perturbation (eps = 0.5)
    // Conserves total energy H to < 1e-10, YET breaks Toda Lax isospectrality massively!
    let (wall_eig_d, wall_i3_d, wall_h_d) = integrate(q0, p0, 0.5, 0.002, 2000);
    let drift_ratio = wall_i3_d / i3_d.max(1e-16);

    println!(
        "TODA_LATTICE_ORACLE: eig_drift={:.3e} i3_drift={:.3e} h_drift={:.3e} wall_eig={:.6} wall_i3={:.6} wall_h={:.3e} ratio={:.2e}",
        eig_d, i3_d, h_d, wall_eig_d, wall_i3_d, wall_h_d, drift_ratio
    );

    assert!(eig_d < 1e-11);
    assert!(i3_d < 1e-11);
    assert!(h_d < 1e-11);
    assert!(wall_h_d < 1e-9);
    assert!(wall_eig_d > 0.35);
    assert!(wall_i3_d > 0.28);
    assert!(drift_ratio > 1e10);
    println!("TODA_LATTICE_INTEGRABLE_ORACLE_PASS");
}
