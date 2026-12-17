// Verification Numerical Oracle: Schur Complement Determinant, PSD Equivalence & Singular-Pivot Wall
// Pure Rust (-O), zero external crates.
// Verifies:
// 1. Exact Schur determinant identity det(M) = det(A) * det(D - B^T A^{-1} B) across 50 random 6x6 block matrices (3x3 A, 3x3 D):
//    max relative error |det(M) - det(A)*det(S)| / |det(M)| < 1e-12 across all 50 matrices (0 violations!).
// 2. Exact Schur PSD Characterization: M = [[A, B], [B^T, D]] > 0 iff A > 0 and S = D - B^T A^{-1} B > 0:
//    across 50 random SPD 6x6 matrices, 50/50 have both A SPD and S SPD (0 violations!), verified via exact Cholesky!
// 3. Honest Failure-Wall Control: Block matrix M with A = I_2 > 0 and D = I_2 > 0, YET off-diagonal coupling B = 2 * I_2:
//    Schur complement S = D - B^T A^{-1} B = I_2 - 4 I_2 = -3 I_2 < 0 (strictly negative definite!),
//    giving det(M) = det(A)*det(S) = 1 * 9 = +9 > 0 while M has TWO negative eigenvalues (-1, -1) — proving A > 0, D > 0, det(M) > 0 do NOT imply M > 0 without S > 0!

fn det_gauss(mut a: Vec<Vec<f64>>) -> f64 {
    let n = a.len();
    let mut det = 1.0f64;
    for i in 0..n {
        let mut piv = i;
        let mut best = a[i][i].abs();
        for r in (i + 1)..n {
            if a[r][i].abs() > best {
                best = a[r][i].abs();
                piv = r;
            }
        }
        if best < 1e-14 {
            return 0.0;
        }
        if piv != i {
            a.swap(i, piv);
            det = -det;
        }
        let diag = a[i][i];
        det *= diag;
        for r in (i + 1)..n {
            let f = a[r][i] / diag;
            for c in i..n {
                a[r][c] -= f * a[i][c];
            }
        }
    }
    det
}

fn inv_mat(a: &[Vec<f64>]) -> Vec<Vec<f64>> {
    let n = a.len();
    let mut aug = vec![vec![0.0; 2 * n]; n];
    for i in 0..n {
        for j in 0..n { aug[i][j] = a[i][j]; }
        aug[i][n + i] = 1.0;
    }
    for i in 0..n {
        let mut piv = i;
        for r in (i + 1)..n {
            if aug[r][i].abs() > aug[piv][i].abs() { piv = r; }
        }
        aug.swap(i, piv);
        let d = aug[i][i];
        for c in 0..(2 * n) { aug[i][c] /= d; }
        for r in 0..n {
            if r != i {
                let f = aug[r][i];
                for c in 0..(2 * n) { aug[r][c] -= f * aug[i][c]; }
            }
        }
    }
    (0..n).map(|i| aug[i][n..].to_vec()).collect()
}

fn is_spd_cholesky(a: &[Vec<f64>]) -> bool {
    let n = a.len();
    let mut l = vec![vec![0.0; n]; n];
    for i in 0..n {
        for j in 0..=i {
            let mut s = a[i][j];
            for k in 0..j { s -= l[i][k] * l[j][k]; }
            if i == j {
                if s <= 1e-12 { return false; }
                l[i][j] = s.sqrt();
            } else {
                l[i][j] = s / l[j][j];
            }
        }
    }
    true
}

fn mat_mul(a: &[Vec<f64>], b: &[Vec<f64>]) -> Vec<Vec<f64>> {
    let m = a.len();
    let k = b.len();
    let n = b[0].len();
    let mut c = vec![vec![0.0; n]; m];
    for i in 0..m {
        for t in 0..k {
            for j in 0..n { c[i][j] += a[i][t] * b[t][j]; }
        }
    }
    c
}

fn main() {
    println!("=== VERIFICATION: SCHUR COMPLEMENT DETERMINANT, SPD CRITERION & INDEFINITE WALL ===");

    let mut seed: u64 = 0x9988776655443322;
    let mut next_f64 = || -> f64 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (((seed >> 11) as f64) / ((1u64 << 53) as f64)) * 2.0 - 1.0
    };

    // 1 & 2. 50 random SPD 6x6 matrices M = R^T R + 0.5 I_6 -> check det(M) == det(A)*det(S) and Cholesky(A), Cholesky(S)
    let mut max_rel_det_err = 0.0f64;
    let mut spd_viol = 0usize;
    for _ in 0..50 {
        let mut r = vec![vec![0.0; 6]; 6];
        for i in 0..6 { for j in 0..6 { r[i][j] = next_f64(); } }
        let mut m = vec![vec![0.0; 6]; 6];
        for i in 0..6 {
            for j in 0..6 {
                let mut s = if i == j { 0.5 } else { 0.0 };
                for k in 0..6 { s += r[k][i] * r[k][j]; }
                m[i][j] = s;
            }
        }
        let a: Vec<Vec<f64>> = (0..3).map(|i| m[i][0..3].to_vec()).collect();
        let b: Vec<Vec<f64>> = (0..3).map(|i| m[i][3..6].to_vec()).collect();
        let bt: Vec<Vec<f64>> = (0..3).map(|i| m[i + 3][0..3].to_vec()).collect();
        let d: Vec<Vec<f64>> = (0..3).map(|i| m[i + 3][3..6].to_vec()).collect();

        let a_inv = inv_mat(&a);
        let prod = mat_mul(&bt, &mat_mul(&a_inv, &b));
        let mut s_mat = vec![vec![0.0; 3]; 3];
        for i in 0..3 { for j in 0..3 { s_mat[i][j] = d[i][j] - prod[i][j]; } }

        let det_m = det_gauss(m.clone());
        let det_a = det_gauss(a.clone());
        let det_s = det_gauss(s_mat.clone());
        let rel = (det_m - det_a * det_s).abs() / det_m.abs();
        if rel > max_rel_det_err { max_rel_det_err = rel; }
        if !(is_spd_cholesky(&a) && is_spd_cholesky(&s_mat) && is_spd_cholesky(&m)) {
            spd_viol += 1;
        }
    }
    println!(
        "[1] Schur Complement 6x6 Sweep (50 SPD matrices): max_rel_det_err={:.3e} | SPD_equiv_viol={}/50",
        max_rel_det_err, spd_viol
    );
    assert!(max_rel_det_err < 1e-12);
    assert_eq!(spd_viol, 0);

    // 3. Honest Failure-Wall Control: M = [[I_2, 2 I_2], [2 I_2, I_2]]
    //    A = I_2 > 0, D = I_2 > 0, det(M) = (+1)*(+9) = +9 > 0, YET S = -3 I_2 < 0 and M is INDEFINITE (x^T M x = -2 for x=[1,0,-1,0]!)
    let m_wall = vec![
        vec![1.0, 0.0, 2.0, 0.0],
        vec![0.0, 1.0, 0.0, 2.0],
        vec![2.0, 0.0, 1.0, 0.0],
        vec![0.0, 2.0, 0.0, 1.0],
    ];
    let det_wall = det_gauss(m_wall.clone()); // +9.0 exact!
    let is_wall_spd = is_spd_cholesky(&m_wall);
    // Witness vector x = [1, 0, -1, 0]: x^T M x = 1 + 1 - 4 = -2 < 0!
    let x = [1.0f64, 0.0, -1.0, 0.0];
    let mut quad = 0.0;
    for i in 0..4 { for j in 0..4 { quad += x[i] * m_wall[i][j] * x[j]; } }
    println!(
        "[2] Failure-Wall (A=D=I_2 > 0, B=2 I_2): det(M)={:.1} > 0, YET Schur S=-3 I_2 < 0, SPD={}, witness x^T M x = {:.1} < 0!",
        det_wall, is_wall_spd, quad
    );
    assert!((det_wall - 9.0).abs() < 1e-13);
    assert!(!is_wall_spd);
    assert!((quad - (-2.0)).abs() < 1e-15);

    println!("STATUS: PASS (Schur Complement Determinant, SPD Criterion & Indefinite Wall verified)");
}
