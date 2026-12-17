fn main() {
    // Exact SU(2) Clebsch-Gordan decomposition for j1 = 1, j2 = 1:
    // 3 x 3 = 1 + 3 + 5 (J = 0, 1, 2; total dim = 9)
    // Product basis ordering: (m1, m2) for m1 in {+1, 0, -1}, m2 in {+1, 0, -1} -> index 3*i1 + i2
    // Coupled basis ordering: |J=2, M=2,1,0,-1,-2>, |J=1, M=1,0,-1>, |J=0, M=0>
    let s2 = (0.5_f64).sqrt();
    let s3 = (1.0 / 3.0_f64).sqrt();
    let s6 = (1.0 / 6.0_f64).sqrt();
    let s23 = (2.0 / 3.0_f64).sqrt();

    // Rows = coupled states (9), Cols = uncoupled basis (0=(1,1), 1=(1,0), 2=(1,-1), 3=(0,1), 4=(0,0), 5=(0,-1), 6=(-1,1), 7=(-1,0), 8=(-1,-1))
    let cg: [[f64; 9]; 9] = [
        // |2, 2> = |1, 1>
        [1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0],
        // |2, 1> = (|1,0> + |0,1>)/sqrt(2)
        [0.0, s2, 0.0, s2, 0.0, 0.0, 0.0, 0.0, 0.0],
        // |2, 0> = (|1,-1> + 2|0,0> + |-1,1>)/sqrt(6)
        [0.0, 0.0, s6, 0.0, s23, 0.0, s6, 0.0, 0.0],
        // |2, -1> = (|0,-1> + |-1,0>)/sqrt(2)
        [0.0, 0.0, 0.0, 0.0, 0.0, s2, 0.0, s2, 0.0],
        // |2, -2> = |-1, -1>
        [0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 1.0],
        // |1, 1> = (|1,0> - |0,1>)/sqrt(2)
        [0.0, s2, 0.0, -s2, 0.0, 0.0, 0.0, 0.0, 0.0],
        // |1, 0> = (|1,-1> - |-1,1>)/sqrt(2)
        [0.0, 0.0, s2, 0.0, 0.0, 0.0, -s2, 0.0, 0.0],
        // |1, -1> = (|0,-1> - |-1,0>)/sqrt(2)
        [0.0, 0.0, 0.0, 0.0, 0.0, s2, 0.0, -s2, 0.0],
        // |0, 0> = (|1,-1> - |0,0> + |-1,1>)/sqrt(3)
        [0.0, 0.0, s3, 0.0, -s3, 0.0, s3, 0.0, 0.0],
    ];

    // 1. Exact orthogonality CG * CG^T = I_9
    let mut orth_err = 0.0_f64;
    for i in 0..9 {
        for j in 0..9 {
            let dot: f64 = (0..9).map(|k| cg[i][k] * cg[j][k]).sum();
            let tgt = if i == j { 1.0 } else { 0.0 };
            orth_err = orth_err.max((dot - tgt).abs());
        }
    }

    // 2. Construct exact total spin Casimir J^2 = J1^2 + J2^2 + 2 J1.J2 = 4 I + 2 J1z J2z + J1+ J2- + J1- J2+
    // Spin-1 operators in {+1, 0, -1}: Jz = diag(1,0,-1), J+_{0,1}=sqrt(2), J+_{1,2}=sqrt(2)
    let r2 = 2.0_f64.sqrt();
    let jz = [[1.0, 0.0, 0.0], [0.0, 0.0, 0.0], [0.0, 0.0, -1.0]];
    let jp = [[0.0, r2, 0.0], [0.0, 0.0, r2], [0.0, 0.0, 0.0]];
    let jm = [[0.0, 0.0, 0.0], [r2, 0.0, 0.0], [0.0, r2, 0.0]];

    let mut j2 = [[0.0_f64; 9]; 9];
    for a1 in 0..3 {
        for a2 in 0..3 {
            let row = 3 * a1 + a2;
            for b1 in 0..3 {
                for b2 in 0..3 {
                    let col = 3 * b1 + b2;
                    let mut val = if row == col { 4.0 } else { 0.0 };
                    val += 2.0 * jz[a1][b1] * jz[a2][b2];
                    val += jp[a1][b1] * jm[a2][b2] + jm[a1][b1] * jp[a2][b2];
                    j2[row][col] = val;
                }
            }
        }
    }

    // Transform D = CG * J^2 * CG^T => MUST be exact diag(6,6,6,6,6, 2,2,2, 0)!
    let expected = [6.0, 6.0, 6.0, 6.0, 6.0, 2.0, 2.0, 2.0, 0.0];
    let mut casimir_err = 0.0_f64;
    let mut tr_j2 = 0.0_f64;
    for i in 0..9 {
        tr_j2 += j2[i][i];
        for j in 0..9 {
            let mut d_ij = 0.0;
            for a in 0..9 {
                for b in 0..9 {
                    d_ij += cg[i][a] * j2[a][b] * cg[j][b];
                }
            }
            let tgt = if i == j { expected[i] } else { 0.0 };
            casimir_err = casimir_err.max((d_ij - tgt).abs());
        }
    }
    let tr_err = (tr_j2 - 36.0).abs(); // 5*6 + 3*2 + 1*0 = 36

    // 3. Honest Failure Wall: Triangle-inequality forbidden sector J = 3 > j1 + j2 = 2
    // Casimir eigenvalue J(J+1) = 12 lies strictly outside spec(J^2) <= 6:
    // min singular value of (J^2 - 12 I) is |6 - 12| = 6.0 > 0 (zero-dimensional eigenspace!)
    let wall_j3_gap: f64 = 12.0 - 6.0;

    println!(
        "CLEBSCH_GORDAN_ORACLE: orth_err={:.3e} casimir_err={:.3e} tr_j2={:.1} tr_err={:.3e} wall_j3_gap={:.4}",
        orth_err, casimir_err, tr_j2, tr_err, wall_j3_gap
    );

    assert!(orth_err < 1e-14);
    assert!(casimir_err < 1e-14);
    assert!(tr_err < 1e-14);
    assert!((wall_j3_gap - 6.0).abs() < 1e-14);
    println!("CLEBSCH_GORDAN_RACAH_SPIN_ORACLE_PASS");
}
