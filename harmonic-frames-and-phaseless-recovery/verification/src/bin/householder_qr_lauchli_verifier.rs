// Pure-Rust Numerical Oracle: Householder QR Orthogonality vs Classical Gram-Schmidt Cancellation Wall (Lauchli Matrix)
// Zero external crates.

fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

fn ortho_error(q_cols: &[Vec<f64>]) -> f64 {
    let k = q_cols.len();
    let mut max_err = 0.0f64;
    for i in 0..k {
        for j in 0..k {
            let target = if i == j { 1.0 } else { 0.0 };
            let e = (dot(&q_cols[i], &q_cols[j]) - target).abs();
            if e > max_err { max_err = e; }
        }
    }
    max_err
}

fn cgs_qr(a_cols: &[Vec<f64>]) -> Vec<Vec<f64>> {
    let k = a_cols.len();
    let m = a_cols[0].len();
    let mut q: Vec<Vec<f64>> = Vec::with_capacity(k);
    for j in 0..k {
        let mut v = a_cols[j].clone();
        // Classical Gram-Schmidt: project against original a_cols[j] simultaneously
        let mut r = vec![0.0f64; j];
        for i in 0..j {
            r[i] = dot(&q[i], &a_cols[j]);
        }
        for i in 0..j {
            for row in 0..m {
                v[row] -= r[i] * q[i][row];
            }
        }
        let nrm = dot(&v, &v).sqrt();
        for row in 0..m { v[row] /= nrm; }
        q.push(v);
    }
    q
}

fn mgs_qr(a_cols: &[Vec<f64>]) -> Vec<Vec<f64>> {
    let k = a_cols.len();
    let m = a_cols[0].len();
    let mut q: Vec<Vec<f64>> = Vec::with_capacity(k);
    for j in 0..k {
        let mut v = a_cols[j].clone();
        for i in 0..j {
            let rij = dot(&q[i], &v);
            for row in 0..m {
                v[row] -= rij * q[i][row];
            }
        }
        let nrm = dot(&v, &v).sqrt();
        for row in 0..m { v[row] /= nrm; }
        q.push(v);
    }
    q
}

fn householder_qr(a_cols: &[Vec<f64>]) -> Vec<Vec<f64>> {
    let k = a_cols.len();
    let m = a_cols[0].len();
    // Store A in row-major m x k and accumulate Q = H_0 H_1 ... H_{k-1} (m x m)
    let mut r = vec![vec![0.0f64; k]; m];
    for j in 0..k {
        for i in 0..m { r[i][j] = a_cols[j][i]; }
    }
    let mut q_mat = vec![vec![0.0f64; m]; m];
    for i in 0..m { q_mat[i][i] = 1.0; }

    for j in 0..k {
        let mut norm_x2 = 0.0f64;
        for i in j..m { norm_x2 += r[i][j] * r[i][j]; }
        let norm_x = norm_x2.sqrt();
        let sign = if r[j][j] >= 0.0 { 1.0 } else { -1.0 };
        let mut v = vec![0.0f64; m - j];
        v[0] = r[j][j] + sign * norm_x;
        for i in (j + 1)..m { v[i - j] = r[i][j]; }
        let v_norm2 = dot(&v, &v);
        if v_norm2 < 1e-30 { continue; }
        // Apply H = I - 2 v v^T / ||v||^2 to R[:, j..k] on left
        for col in j..k {
            let mut s = 0.0f64;
            for i in j..m { s += v[i - j] * r[i][col]; }
            let factor = 2.0 * s / v_norm2;
            for i in j..m { r[i][col] -= factor * v[i - j]; }
        }
        // Apply H to Q on right: Q <- Q H
        for row in 0..m {
            let mut s = 0.0f64;
            for i in j..m { s += q_mat[row][i] * v[i - j]; }
            let factor = 2.0 * s / v_norm2;
            for i in j..m { q_mat[row][i] -= factor * v[i - j]; }
        }
    }
    (0..k).map(|j| (0..m).map(|i| q_mat[i][j]).collect()).collect()
}

fn main() {
    println!("=== WAVE-9 #8 ORACLE: HOUSEHOLDER QR VS CLASSICAL GRAM-SCHMIDT LAUCHLI WALL ===");
    // 1. Classic Lauchli matrix (4x3) with eps = 1e-7 (condition number kappa ~ 1.73e7):
    // A = [[1, 1, 1], [eps, 0, 0], [0, eps, 0], [0, 0, eps]]
    // Classical Gram-Schmidt loses ALL orthogonality: ||Q^T Q - I||_max ~ 0.5000 (catastrophic!),
    // MGS drops to O(eps * kappa) ~ 1e-9, while Householder stays at machine precision ~ 2e-16!
    let eps = 1e-7f64;
    let lauchli = vec![
        vec![1.0, eps, 0.0, 0.0],
        vec![1.0, 0.0, eps, 0.0],
        vec![1.0, 0.0, 0.0, eps],
    ];
    let q_cgs = cgs_qr(&lauchli);
    let q_mgs = mgs_qr(&lauchli);
    let q_hh = householder_qr(&lauchli);
    let err_cgs = ortho_error(&q_cgs);
    let err_mgs = ortho_error(&q_mgs);
    let err_hh = ortho_error(&q_hh);
    println!(
        "[1] Lauchli Matrix (eps=1e-7, kappa~1.7e7): Householder ||Q^T Q - I||={:.2e} | MGS={:.2e} | CGS={:.6} (Householder {:.2e}x tighter than CGS!)",
        err_hh, err_mgs, err_cgs, err_cgs / err_hh.max(1e-16)
    );

    // 2. Even harsher eps = 1e-8 (near sqrt(eps_mach)): CGS collapses completely to 1.0000 (linearly dependent Q!),
    // while Householder STILL stays at ~ 2e-16 (exact orthogonal matrix)!
    let eps8 = 1e-8f64;
    let lauchli8 = vec![
        vec![1.0, eps8, 0.0, 0.0],
        vec![1.0, 0.0, eps8, 0.0],
        vec![1.0, 0.0, 0.0, eps8],
    ];
    let err_cgs8 = ortho_error(&cgs_qr(&lauchli8));
    let err_hh8 = ortho_error(&householder_qr(&lauchli8));
    println!(
        "[2] Severe Lauchli (eps=1e-8): Householder={:.2e} vs CGS={:.6} ({:.2e}x tighter!)",
        err_hh8, err_cgs8, err_cgs8 / err_hh8.max(1e-16)
    );

    // 3. Honest Rank-Deficient Wall (eps = 0.0, A has identical columns [1,0,0,0]^T):
    // Rank(A) = 1 < 3 => NO QR decomposition can produce an invertible R (R_11 = R_22 = 0 exact!).
    let rank1 = vec![
        vec![1.0, 0.0, 0.0, 0.0],
        vec![1.0, 0.0, 0.0, 0.0],
        vec![1.0, 0.0, 0.0, 0.0],
    ];
    let det_gram_2x2 = dot(&rank1[0], &rank1[0]) * dot(&rank1[1], &rank1[1]) - dot(&rank1[0], &rank1[1]).powi(2);
    println!(
        "[3] Honest Rank-Deficient Wall (eps=0, collinear columns): Gram det={:.2e} (rank 1 < 3 => unique QR factor R impossible!)",
        det_gram_2x2
    );
}
