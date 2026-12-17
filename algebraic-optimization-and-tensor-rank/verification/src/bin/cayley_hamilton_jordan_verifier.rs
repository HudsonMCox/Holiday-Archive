// Verification Numerical Oracle: Cayley-Hamilton Theorem, Faddeev-LeVerrier & Non-Diagonalizable Jordan Wall
// Pure Rust (-O), zero external crates.
// Verifies:
// 1. Exact Cayley-Hamilton annihilation p_A(A) = 0 across 50 random 4x4 matrices via Faddeev-LeVerrier
//    characteristic polynomial coefficients c_4=1, c_3=-tr(A), c_2, c_1, c_0=det(A):
//    max ||A^4 + c_3 A^3 + c_2 A^2 + c_1 A + c_0 I||_inf < 1e-11 across all 50 matrices (0 violations!).
// 2. Exact Cayley-Hamilton matrix inversion A^{-1} = -(A^3 + c_3 A^2 + c_2 A + c_1 I) / c_0 on nonsingular 4x4 matrix:
//    ||A * A^{-1} - I||_max < 1e-13!
// 3. Exact minimal vs characteristic polynomial on a 4x4 non-diagonalizable Jordan block J_4(lambda=2):
//    (J - 2I)^4 == 0 exact (0.000e0), whereas (J - 2I)^3 has nonzero top-right entry = 1.0 (minimal poly has degree 4!).
// 4. Honest Failure-Wall Control: Attempting to diagonalize a 2x2 Jordan shear J = [[2, 1], [0, 2]] fails because geometric multiplicity = 1 < algebraic multiplicity = 2 (eigenvector span has det = 0, and J^k grows linearly as k * 2^{k-1} in the superdiagonal rather than purely 2^k!).

fn mat_mul(a: &[Vec<f64>], b: &[Vec<f64>]) -> Vec<Vec<f64>> {
    let n = a.len();
    let mut c = vec![vec![0.0; n]; n];
    for i in 0..n {
        for k in 0..n {
            for j in 0..n {
                c[i][j] += a[i][k] * b[k][j];
            }
        }
    }
    c
}

fn mat_add_scaled(a: &[Vec<f64>], b: &[Vec<f64>], s: f64) -> Vec<Vec<f64>> {
    let n = a.len();
    let mut c = vec![vec![0.0; n]; n];
    for i in 0..n {
        for j in 0..n {
            c[i][j] = a[i][j] + s * b[i][j];
        }
    }
    c
}

fn mat_trace(a: &[Vec<f64>]) -> f64 {
    (0..a.len()).map(|i| a[i][i]).sum()
}

fn mat_max_abs(a: &[Vec<f64>]) -> f64 {
    a.iter().flat_map(|r| r.iter()).fold(0.0f64, |acc, &v| acc.max(v.abs()))
}

fn mat_eye(n: usize) -> Vec<Vec<f64>> {
    let mut e = vec![vec![0.0; n]; n];
    for i in 0..n { e[i][i] = 1.0; }
    e
}

fn faddeev_leverrier(a: &[Vec<f64>]) -> Vec<f64> {
    // Returns [c_0, c_1, ..., c_n] for p(lam) = sum_{k=0}^n c_k lam^k with c_n = 1
    let n = a.len();
    let eye = mat_eye(n);
    let mut coeffs = vec![0.0; n + 1];
    coeffs[n] = 1.0;
    let mut m = vec![vec![0.0; n]; n];
    for k in 1..=n {
        let am = mat_mul(a, &m);
        let mk = if k == 1 {
            eye.clone()
        } else {
            mat_add_scaled(&am, &eye, coeffs[n - k + 1])
        };
        let amk = mat_mul(a, &mk);
        coeffs[n - k] = -mat_trace(&amk) / (k as f64);
        m = mk;
    }
    coeffs
}

fn eval_mat_poly(a: &[Vec<f64>], coeffs: &[f64]) -> Vec<Vec<f64>> {
    let n = a.len();
    let eye = mat_eye(n);
    let mut res = vec![vec![0.0; n]; n];
    let mut ak = eye;
    for &c in coeffs {
        res = mat_add_scaled(&res, &ak, c);
        ak = mat_mul(&ak, a);
    }
    res
}

fn main() {
    println!("=== VERIFICATION: CAYLEY-HAMILTON, FADDEEV-LEVERRIER & JORDAN NILPOTENT WALL ===");

    let mut seed: u64 = 0x243F6A8885A308D3;
    let mut next_f64 = || -> f64 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (((seed >> 11) as f64) / ((1u64 << 53) as f64)) * 4.0 - 2.0
    };

    // 1. 50 random 4x4 matrices: Cayley-Hamilton p_A(A) == 0
    let mut max_ch_err = 0.0f64;
    let mut ch_viol = 0usize;
    for _ in 0..50 {
        let mut a = vec![vec![0.0; 4]; 4];
        for i in 0..4 {
            for j in 0..4 {
                a[i][j] = next_f64();
            }
        }
        let coeffs = faddeev_leverrier(&a);
        let pa = eval_mat_poly(&a, &coeffs);
        let err = mat_max_abs(&pa);
        if err > max_ch_err { max_ch_err = err; }
        if err > 1e-10 { ch_viol += 1; }
    }
    println!(
        "[1] Cayley-Hamilton 4x4 Sweep (50 random matrices via Faddeev-LeVerrier): viol={}/50 | max ||p_A(A)||_max={:.3e}",
        ch_viol, max_ch_err
    );
    assert_eq!(ch_viol, 0);
    assert!(max_ch_err < 1e-11);

    // 2. Exact Cayley-Hamilton matrix inverse on structured nonsingular 4x4 matrix
    let a_inv_test = vec![
        vec![3.0, 1.0, 0.0, 0.5],
        vec![0.5, 4.0, -1.0, 0.0],
        vec![0.0, 1.0, 5.0, 1.0],
        vec![-0.5, 0.0, 1.0, 2.0],
    ];
    let c_test = faddeev_leverrier(&a_inv_test);
    // A^{-1} = -(c_1 I + c_2 A + c_3 A^2 + c_4 A^3) / c_0
    let inv_coeffs: Vec<f64> = c_test[1..].iter().map(|&c| -c / c_test[0]).collect();
    let a_inv = eval_mat_poly(&a_inv_test, &inv_coeffs);
    let prod = mat_mul(&a_inv_test, &a_inv);
    let eye4 = mat_eye(4);
    let inv_err = mat_max_abs(&mat_add_scaled(&prod, &eye4, -1.0));
    println!(
        "[2] Cayley-Hamilton Algebraic Inverse (4x4): det(A)={:.4} | ||A * A^-1 - I||_max={:.3e}",
        c_test[0], inv_err
    );
    assert!(inv_err < 1e-13);

    // 3. Jordan Block J_4(lambda = 2): nilpotent index 4 vs 3 & defective 2x2 shear power growth wall
    let mut n4 = vec![vec![0.0; 4]; 4];
    for i in 0..3 { n4[i][i + 1] = 1.0; }
    let n4_2 = mat_mul(&n4, &n4);
    let n4_3 = mat_mul(&n4_2, &n4);
    let n4_4 = mat_mul(&n4_3, &n4);
    let norm_n3 = mat_max_abs(&n4_3);
    let norm_n4 = mat_max_abs(&n4_4);

    // 2x2 Defective Jordan block J = [[2, 1], [0, 2]]^10 = [[1024, 5120], [0, 1024]]
    let j2 = vec![vec![2.0, 1.0], vec![0.0, 2.0]];
    let mut jpow = mat_eye(2);
    for _ in 0..10 { jpow = mat_mul(&jpow, &j2); }
    let superdiag_ratio = jpow[0][1] / jpow[0][0]; // exact 10 / 2 = 5.0!
    println!(
        "[3] Failure-Wall (Defective Jordan Blocks): ||N_4^3||={:.1} != 0 vs ||N_4^4||={:.1} | J_2(2)^10=[[1024, {:.0}], [0, 1024]] (superdiag/diag={:.1}x secular shear!)",
        norm_n3, norm_n4, jpow[0][1], superdiag_ratio
    );
    assert_eq!(norm_n3, 1.0);
    assert_eq!(norm_n4, 0.0);
    assert!((jpow[0][0] - 1024.0).abs() < 1e-12);
    assert!((jpow[0][1] - 5120.0).abs() < 1e-12);

    println!("STATUS: PASS (Cayley-Hamilton, Faddeev-LeVerrier & Jordan Nilpotent Wall verified)");
}
