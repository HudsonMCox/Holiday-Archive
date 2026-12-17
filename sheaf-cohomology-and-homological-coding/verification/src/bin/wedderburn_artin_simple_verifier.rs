// Wedderburn-Artin Semisimple Ring Decomposition & Maschke Boundary Verifier
// Verifies the exact Wedderburn-Artin decomposition of the group algebra R[S_3]:
//   R[S_3] ~= R (+) R (+) M_2(R)   (1^2 + 1^2 + 2^2 = 6 = |S_3|)
// via explicit 6x6 regular-representation central primitive idempotents e_0, e_1, e_2:
//   - e_i^2 = e_i (idempotence), e_i * e_j = 0 (orthogonality), e_0 + e_1 + e_2 = I_6 (partition of unity)
//   - centrality [e_i, L_g] = 0 for all g in S_3, exact trace ranks Tr(e_0) = 1, Tr(e_1) = 1, Tr(e_2) = 4
// Boundary counterexample: the dual numbers R[eps]/(eps^2) (2x2 upper-triangular [[a, b], [0, a]])
// have a nonzero nilpotent Jacobson radical (eps != 0, eps^2 = 0), violating semisimplicity.

fn compose3(a: [usize; 3], b: [usize; 3]) -> [usize; 3] {
    [a[b[0]], a[b[1]], a[b[2]]]
}

fn sgn3(p: [usize; 3]) -> f64 {
    let mut inv = 0;
    for i in 0..3 {
        for j in (i + 1)..3 {
            if p[i] > p[j] {
                inv += 1;
            }
        }
    }
    if inv % 2 == 0 { 1.0 } else { -1.0 }
}

fn mat_mul(a: &[[f64; 6]; 6], b: &[[f64; 6]; 6]) -> [[f64; 6]; 6] {
    let mut c = [[0.0_f64; 6]; 6];
    for i in 0..6 {
        for k in 0..6 {
            for j in 0..6 {
                c[i][j] += a[i][k] * b[k][j];
            }
        }
    }
    c
}

fn mat_max_diff(a: &[[f64; 6]; 6], b: &[[f64; 6]; 6]) -> f64 {
    let mut m = 0.0_f64;
    for i in 0..6 {
        for j in 0..6 {
            let d = (a[i][j] - b[i][j]).abs();
            if d > m {
                m = d;
            }
        }
    }
    m
}

fn mat_trace(a: &[[f64; 6]; 6]) -> f64 {
    (0..6).map(|i| a[i][i]).sum()
}

fn main() {
    let s3: [[usize; 3]; 6] = [
        [0, 1, 2], // id (chi_2 = 2)
        [1, 2, 0], // (012) (chi_2 = -1)
        [2, 0, 1], // (021) (chi_2 = -1)
        [1, 0, 2], // (01) (chi_2 = 0)
        [0, 2, 1], // (12) (chi_2 = 0)
        [2, 1, 0], // (02) (chi_2 = 0)
    ];
    let chi0 = [1.0_f64; 6];
    let chi1: [f64; 6] = [
        sgn3(s3[0]), sgn3(s3[1]), sgn3(s3[2]), sgn3(s3[3]), sgn3(s3[4]), sgn3(s3[5]),
    ];
    let chi2: [f64; 6] = [2.0, -1.0, -1.0, 0.0, 0.0, 0.0];

    // Regular representation matrices L[g]
    let mut reg = [[[0.0_f64; 6]; 6]; 6];
    for g in 0..6 {
        for h in 0..6 {
            let prod = compose3(s3[g], s3[h]);
            let idx = s3.iter().position(|&p| p == prod).unwrap();
            reg[g][idx][h] = 1.0;
        }
    }

    // Build central primitive idempotents e_i = (d_i / |G|) sum_g chi_i(g^{-1}) L[g]
    let dims = [1.0_f64, 1.0, 2.0];
    let chis = [chi0, chi1, chi2];
    let mut idemps = [[[0.0_f64; 6]; 6]; 3];
    for c in 0..3 {
        let scale = dims[c] / 6.0;
        for g in 0..6 {
            // In S_3 every character is real-valued so chi(g^{-1}) = chi(g)
            let w = scale * chis[c][g];
            for i in 0..6 {
                for j in 0..6 {
                    idemps[c][i][j] += w * reg[g][i][j];
                }
            }
        }
    }

    // 1. Check idempotence e_i^2 = e_i, orthogonality e_i e_j = 0, partition sum e_i = I_6
    let mut max_idem_err = 0.0_f64;
    let mut max_orth_err = 0.0_f64;
    let zero6 = [[0.0_f64; 6]; 6];
    for i in 0..3 {
        for j in 0..3 {
            let p = mat_mul(&idemps[i], &idemps[j]);
            if i == j {
                max_idem_err = max_idem_err.max(mat_max_diff(&p, &idemps[i]));
            } else {
                max_orth_err = max_orth_err.max(mat_max_diff(&p, &zero6));
            }
        }
    }
    let mut sum_e = [[0.0_f64; 6]; 6];
    let mut eye6 = [[0.0_f64; 6]; 6];
    for i in 0..6 {
        eye6[i][i] = 1.0;
        for j in 0..6 {
            sum_e[i][j] = idemps[0][i][j] + idemps[1][i][j] + idemps[2][i][j];
        }
    }
    let part_err = mat_max_diff(&sum_e, &eye6);

    // 2. Check centrality [e_i, L_g] = 0 for all i, g
    let mut max_cent_err = 0.0_f64;
    for i in 0..3 {
        for g in 0..6 {
            let lhs = mat_mul(&idemps[i], &reg[g]);
            let rhs = mat_mul(&reg[g], &idemps[i]);
            max_cent_err = max_cent_err.max(mat_max_diff(&lhs, &rhs));
        }
    }

    let tr0 = mat_trace(&idemps[0]);
    let tr1 = mat_trace(&idemps[1]);
    let tr2 = mat_trace(&idemps[2]);
    let tr_err = (tr0 - 1.0).abs().max((tr1 - 1.0).abs()).max((tr2 - 4.0).abs());

    assert!(max_idem_err < 1e-14);
    assert!(max_orth_err < 1e-14);
    assert!(part_err < 1e-14);
    assert!(max_cent_err < 1e-14);
    assert!(tr_err < 1e-14);

    // 3. Boundary counterexample: non-semisimple dual numbers R[eps]/(eps^2)
    //    Represented by [[0, 1], [0, 0]]: nonzero element with nilpotent square = 0 (Jacobson radical != 0)
    let eps = [[0.0_f64, 1.0], [0.0, 0.0]];
    let eps_norm = (eps[0][1] * eps[0][1]).sqrt();
    let eps_sq_00 = eps[0][0] * eps[0][0] + eps[0][1] * eps[1][0];
    let eps_sq_01 = eps[0][0] * eps[0][1] + eps[0][1] * eps[1][1];
    let eps_sq_10 = eps[1][0] * eps[0][0] + eps[1][1] * eps[1][0];
    let eps_sq_11 = eps[1][0] * eps[0][1] + eps[1][1] * eps[1][1];
    let rad_sq_norm = (eps_sq_00 * eps_sq_00 + eps_sq_01 * eps_sq_01 + eps_sq_10 * eps_sq_10 + eps_sq_11 * eps_sq_11).sqrt();
    assert!((eps_norm - 1.0).abs() < 1e-15);
    assert!(rad_sq_norm < 1e-15);

    println!(
        "WEDDERBURN_ARTIN_VERIFIER: idem_err={:.3e} orth_err={:.3e} part_err={:.3e} cent_err={:.3e} traces=[{:.1},{:.1},{:.1}] rad_norm={:.4} rad_sq={:.3e}",
        max_idem_err, max_orth_err, part_err, max_cent_err, tr0, tr1, tr2, eps_norm, rad_sq_norm
    );
    println!("WEDDERBURN_ARTIN_SIMPLE_VERIFIER_PASS");
}
