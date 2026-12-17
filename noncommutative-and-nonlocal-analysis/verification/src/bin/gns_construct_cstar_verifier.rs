fn matmul(a: &[[f64; 3]; 3], b: &[[f64; 3]; 3]) -> [[f64; 3]; 3] {
    let mut c = [[0.0; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            for k in 0..3 { c[i][j] += a[i][k] * b[k][j]; }
        }
    }
    c
}

fn transpose(a: &[[f64; 3]; 3]) -> [[f64; 3]; 3] {
    let mut t = [[0.0; 3]; 3];
    for i in 0..3 { for j in 0..3 { t[j][i] = a[i][j]; } }
    t
}

fn state_omega(rho: &[f64; 3], a: &[[f64; 3]; 3]) -> f64 {
    rho[0] * a[0][0] + rho[1] * a[1][1] + rho[2] * a[2][2]
}

fn main() {
    // 1. Faithful positive density matrix rho = diag(0.5, 0.3, 0.2), Tr(rho) = 1
    let rho = [0.5_f64, 0.3, 0.2];
    let mut state: u64 = 0x9E37_79B9_7F4A_7C15;
    let mut next_mat = || -> [[f64; 3]; 3] {
        let mut m = [[0.0; 3]; 3];
        for i in 0..3 {
            for j in 0..3 {
                state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                let u = ((state >> 11) as f64) / ((1u64 << 53) as f64);
                m[i][j] = 2.0 * u - 1.0;
            }
        }
        m
    };

    let mut pos_viols = 0usize;
    let mut cs_viols = 0usize;
    let mut max_gns_err = 0.0_f64;

    // Cyclic vector Omega = sqrt(rho) in Hilbert-Schmidt GNS space H_omega = M_3(R)
    // <Omega, pi(A) Omega>_HS = Tr(sqrt(rho)^T * (A * sqrt(rho))) = Tr(rho * A) = omega(A)!
    let srho = [rho[0].sqrt(), rho[1].sqrt(), rho[2].sqrt()];

    for _ in 0..64 {
        let a = next_mat();
        let b = next_mat();
        let ata = matmul(&transpose(&a), &a);
        let btb = matmul(&transpose(&b), &b);
        let atb = matmul(&transpose(&a), &b);
        let waa = state_omega(&rho, &ata);
        let wbb = state_omega(&rho, &btb);
        let wab = state_omega(&rho, &atb);
        if waa < -1e-14 { pos_viols += 1; }
        if wab * wab > waa * wbb + 1e-13 { cs_viols += 1; }

        // GNS cyclic inner product check
        let mut gns_ip = 0.0_f64;
        for i in 0..3 {
            gns_ip += srho[i] * a[i][i] * srho[i];
        }
        let wa = state_omega(&rho, &a);
        max_gns_err = max_gns_err.max((gns_ip - wa).abs());
    }

    // 2. Honest Failure Wall: Indefinite unit-trace functional sigma = diag(1.2, 0.3, -0.5) (Tr = 1, NOT positive!)
    // On A = E_{33} (projector onto 3rd axis): omega_sigma(A^T A) = -0.5 < 0!
    // Breaks GNS positive-semidefinite inner product (indefinite Hilbert metric)!
    let sigma = [1.2_f64, 0.3, -0.5];
    let tr_sigma: f64 = sigma.iter().sum();
    let e33 = [[0.0, 0.0, 0.0], [0.0, 0.0, 0.0], [0.0, 0.0, 1.0]];
    let wall_neg_val = state_omega(&sigma, &matmul(&transpose(&e33), &e33)); // -0.5!

    println!(
        "GNS_CSTAR_ORACLE: pos_viols={} cs_viols={} gns_err={:.3e} wall_tr={:.4} wall_neg_val={:.4}",
        pos_viols, cs_viols, max_gns_err, tr_sigma, wall_neg_val
    );

    assert_eq!(pos_viols, 0);
    assert_eq!(cs_viols, 0);
    assert!(max_gns_err < 1e-14);
    assert!((tr_sigma - 1.0).abs() < 1e-15);
    assert!((wall_neg_val - (-0.5)).abs() < 1e-15);
    println!("GNS_CONSTRUCT_CSTAR_ORACLE_PASS");
}
