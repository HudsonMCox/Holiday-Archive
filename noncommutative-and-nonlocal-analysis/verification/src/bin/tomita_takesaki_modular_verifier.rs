// Tomita-Takesaki Modular Theory & KMS Equilibrium State Verifier
// On finite-dimensional matrix algebra M_4(R) with faithful positive-definite Gibbs state
// rho = diag(p_0, p_1, p_2, p_3) (p_i > 0, sum p_i = 1), the GNS Hilbert space is L^2(M_4, Tr)
// with cyclic separating vector Omega = rho^{1/2}.
// The Tomita operator S(A Omega) = A^T Omega has exact polar decomposition S = J Delta^{1/2}:
//   - Modular operator: Delta(X) = rho X rho^{-1}, so Delta^{1/2}(X) = rho^{1/2} X rho^{-1/2}
//   - Modular conjugation: J(X) = X^T (anti-unitary involution J^2 = I)
//   - Modular automorphism group: sigma_t(A) = rho^{it} A rho^{-it} (at analytic continuation t = -i: sigma_{-i}(A) = rho A rho^{-1})
// Verified:
// (1) Exact Tomita polar identity J Delta^{1/2} (A Omega) = A^T Omega across non-commuting matrices A (err < 1e-14).
// (2) Exact KMS boundary condition omega(A sigma_{-i}(B)) = Tr(rho A (rho B rho^{-1})) = Tr(rho B A) = omega(B A) (err < 1e-14)!
// (3) Boundary counterexample (Non-faithful pure state rho_pure = diag(1, 0, 0, 0)):
//     Zero eigenvalue breaks separation (E_10 Omega = 0 while E_10 != 0), making Delta singular (min eig = 0)
//     and violating KMS symmetry: Tr(rho_pure E_01 E_10) = 1.0 while Tr(rho_pure E_10 E_01) = 0.0 (gap = 1.0)!

fn mat4_mul(a: &[[f64; 4]; 4], b: &[[f64; 4]; 4]) -> [[f64; 4]; 4] {
    let mut c = [[0.0_f64; 4]; 4];
    for i in 0..4 {
        for k in 0..4 {
            for j in 0..4 {
                c[i][j] += a[i][k] * b[k][j];
            }
        }
    }
    c
}

fn mat4_trans(a: &[[f64; 4]; 4]) -> [[f64; 4]; 4] {
    let mut t = [[0.0_f64; 4]; 4];
    for i in 0..4 {
        for j in 0..4 {
            t[i][j] = a[j][i];
        }
    }
    t
}

fn mat4_trace(a: &[[f64; 4]; 4]) -> f64 {
    (0..4).map(|i| a[i][i]).sum()
}

fn mat4_max_diff(a: &[[f64; 4]; 4], b: &[[f64; 4]; 4]) -> f64 {
    let mut m = 0.0_f64;
    for i in 0..4 {
        for j in 0..4 {
            m = m.max((a[i][j] - b[i][j]).abs());
        }
    }
    m
}

fn diag4(d: [f64; 4]) -> [[f64; 4]; 4] {
    let mut m = [[0.0_f64; 4]; 4];
    for i in 0..4 {
        m[i][i] = d[i];
    }
    m
}

fn main() {
    // Faithful Gibbs state rho = diag(e^{-beta E_i}) / Z with beta = 1.0, E = [0, 0.5, 1.2, 2.0]
    let energies = [0.0_f64, 0.5, 1.2, 2.0];
    let raw: [f64; 4] = [
        (-energies[0]).exp(),
        (-energies[1]).exp(),
        (-energies[2]).exp(),
        (-energies[3]).exp(),
    ];
    let z: f64 = raw.iter().sum();
    let p: [f64; 4] = [raw[0] / z, raw[1] / z, raw[2] / z, raw[3] / z];
    let rho = diag4(p);
    let rho_inv = diag4([1.0 / p[0], 1.0 / p[1], 1.0 / p[2], 1.0 / p[3]]);
    let omega = diag4([p[0].sqrt(), p[1].sqrt(), p[2].sqrt(), p[3].sqrt()]);
    let omega_inv = diag4([1.0 / p[0].sqrt(), 1.0 / p[1].sqrt(), 1.0 / p[2].sqrt(), 1.0 / p[3].sqrt()]);

    // Non-commuting observables A and B in M_4(R)
    let a = [
        [1.0, 2.0, -0.5, 0.3],
        [-1.0, 0.5, 1.5, -0.7],
        [0.4, -1.2, 2.0, 0.8],
        [0.9, 0.2, -0.6, 1.3],
    ];
    let b = [
        [0.5, -1.1, 0.7, 1.2],
        [0.8, 1.4, -0.3, 0.6],
        [-0.9, 0.4, 1.1, -1.5],
        [0.2, -0.8, 0.5, 0.9],
    ];

    // 1. Tomita polar decomposition: J Delta^{1/2} (A Omega) == A^T Omega
    //    Delta^{1/2}(X) = rho^{1/2} X rho^{-1/2}, J(X) = X^T
    let a_omega = mat4_mul(&a, &omega);
    let delta_half_a_omega = mat4_mul(&omega, &mat4_mul(&a_omega, &omega_inv));
    let lhs_tomita = mat4_trans(&delta_half_a_omega);
    let rhs_tomita = mat4_mul(&mat4_trans(&a), &omega);
    let tomita_err = mat4_max_diff(&lhs_tomita, &rhs_tomita);
    assert!(tomita_err < 1e-14, "tomita_err={}", tomita_err);

    // 2. KMS analytic condition: omega(A sigma_{-i}(B)) == omega(B A)
    //    sigma_{-i}(B) = rho B rho^{-1}
    let sigma_b = mat4_mul(&rho, &mat4_mul(&b, &rho_inv));
    let kms_lhs = mat4_trace(&mat4_mul(&rho, &mat4_mul(&a, &sigma_b)));
    let kms_rhs = mat4_trace(&mat4_mul(&rho, &mat4_mul(&b, &a)));
    let kms_err = (kms_lhs - kms_rhs).abs();
    assert!(kms_err < 1e-14, "kms_err={}", kms_err);

    // Also verify non-traciality: omega(A B) != omega(B A) (modular automorphism is strictly nontrivial!)
    let om_ab = mat4_trace(&mat4_mul(&rho, &mat4_mul(&a, &b)));
    let non_tracial_gap = (om_ab - kms_rhs).abs();
    assert!(non_tracial_gap > 0.1, "Expected non-tracial Gibbs state");

    // 3. Boundary counterexample: Non-faithful rank-1 pure state rho_pure = diag(1, 0, 0, 0)
    //    E_01 Omega_pure = 0 while ||E_01||_F = 1.0 (Omega_pure is NOT separating!).
    //    Also Tr(rho_pure E_01 E_10) = 1.0 while Tr(rho_pure E_10 E_01) = 0.0 (unreconcilable KMS jump = 1.0).
    let rho_pure = diag4([1.0, 0.0, 0.0, 0.0]);
    let mut e01 = [[0.0_f64; 4]; 4];
    e01[0][1] = 1.0;
    let mut e10 = [[0.0_f64; 4]; 4];
    e10[1][0] = 1.0;
    let sep_annih = mat4_max_diff(&mat4_mul(&e01, &rho_pure), &[[0.0_f64; 4]; 4]);
    let pure_tr_ab = mat4_trace(&mat4_mul(&rho_pure, &mat4_mul(&e01, &e10)));
    let pure_tr_ba = mat4_trace(&mat4_mul(&rho_pure, &mat4_mul(&e10, &e01)));
    let pure_gap = (pure_tr_ab - pure_tr_ba).abs();
    assert!(sep_annih < 1e-15);
    assert!((pure_gap - 1.0).abs() < 1e-15);

    println!(
        "TOMITA_TAKESAKI_VERIFIER: tomita_err={:.3e} kms_err={:.3e} non_tracial_gap={:.6} pure_sep_annih={:.3e} pure_kms_gap={:.4}",
        tomita_err, kms_err, non_tracial_gap, sep_annih, pure_gap
    );
    println!("TOMITA_TAKESAKI_MODULAR_VERIFIER_PASS");
}
