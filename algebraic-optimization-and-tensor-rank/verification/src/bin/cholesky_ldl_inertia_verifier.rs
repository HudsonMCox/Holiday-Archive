// Pure-Rust exact numerical oracle for Wave-16 Batch 1 (Suite 174):
// Cholesky Factorization A = L L^T, Triangular O(n^2) Solve & Indefinite Negative-Pivot LDL^T Wall
// Zero external crates; compiles with `rustc -O`.

fn cholesky(a: &[Vec<f64>]) -> Result<Vec<Vec<f64>>, (usize, f64)> {
    let n = a.len();
    let mut l = vec![vec![0.0; n]; n];
    for i in 0..n {
        for j in 0..=i {
            let mut sum = a[i][j];
            for k in 0..j {
                sum -= l[i][k] * l[j][k];
            }
            if i == j {
                if sum <= 0.0 {
                    return Err((i, sum));
                }
                l[i][j] = sum.sqrt();
            } else {
                l[i][j] = sum / l[j][j];
            }
        }
    }
    Ok(l)
}

fn ldlt(a: &[Vec<f64>]) -> (Vec<Vec<f64>>, Vec<f64>) {
    let n = a.len();
    let mut l = vec![vec![0.0; n]; n];
    let mut d = vec![0.0; n];
    for i in 0..n {
        l[i][i] = 1.0;
        for j in 0..i {
            let mut sum = a[i][j];
            for k in 0..j {
                sum -= l[i][k] * l[j][k] * d[k];
            }
            l[i][j] = sum / d[j];
        }
        let mut diag = a[i][i];
        for k in 0..i {
            diag -= l[i][k] * l[i][k] * d[k];
        }
        d[i] = diag;
    }
    (l, d)
}

fn main() {
    // 1. 5x5 SPD matrix (exact integer entries): A_ij = min(i,j)+1 + 2*delta_ij
    // Wait: let's build an exact SPD matrix with known simple solution x = [1, -2, 3, -1, 2]
    let n = 5usize;
    let a = vec![
        vec![6.0, 2.0, 1.0, 0.5, 0.25],
        vec![2.0, 5.0, 1.5, 0.5, 0.25],
        vec![1.0, 1.5, 7.0, 2.0, 0.5],
        vec![0.5, 0.5, 2.0, 6.0, 1.5],
        vec![0.25, 0.25, 0.5, 1.5, 5.0],
    ];
    let l = cholesky(&a).expect("SPD matrix must succeed Cholesky");

    // Verify ||A - L L^T||_F < 1e-14
    let mut recon_sq = 0.0;
    for i in 0..n {
        for j in 0..n {
            let mut s = 0.0;
            for k in 0..=i.min(j) {
                s += l[i][k] * l[j][k];
            }
            let diff = a[i][j] - s;
            recon_sq += diff * diff;
        }
    }
    let recon_err = recon_sq.sqrt();

    // Forward & back solve L L^T x = b with b = A * x_true
    let x_true = [1.0, -2.0, 3.0, -1.0, 2.0];
    let mut b = [0.0; 5];
    for i in 0..n {
        for j in 0..n {
            b[i] += a[i][j] * x_true[j];
        }
    }
    let mut y = [0.0; 5];
    for i in 0..n {
        let mut s = b[i];
        for k in 0..i {
            s -= l[i][k] * y[k];
        }
        y[i] = s / l[i][i];
    }
    let mut x = [0.0; 5];
    for i in (0..n).rev() {
        let mut s = y[i];
        for k in (i + 1)..n {
            s -= l[k][i] * x[k];
        }
        x[i] = s / l[i][i];
    }
    let solve_err: f64 = x.iter().zip(x_true.iter()).map(|(u, v)| (u - v).abs()).fold(0.0, f64::max);

    // Determinant identity det(A) = (prod L_ii)^2 vs LDL^T prod D_i
    let det_chol: f64 = (0..n).map(|i| l[i][i]).product::<f64>().powi(2);
    let (_, d_spd) = ldlt(&a);
    let det_ldlt: f64 = d_spd.iter().product();
    let det_rel_err = (det_chol - det_ldlt).abs() / det_chol;

    // 2. Honest Failure Wall: Indefinite Symmetric Matrix A_indef = [[1, 2, 0], [2, 1, 0], [0, 0, 4]]
    // Eigenvalues are {4, 3, -1} (Sylvester inertia: n_+=2, n_-=1, n_0=0).
    // Cholesky hits negative pivot sum = 1 - 4 = -3.0 at i=1 and ABORTS!
    // LDL^T succeeds with exact D = [1.0, -3.0, 4.0], certifying inertia (2, 1, 0) and det = -12.0!
    let a_indef = vec![
        vec![1.0, 2.0, 0.0],
        vec![2.0, 1.0, 0.0],
        vec![0.0, 0.0, 4.0],
    ];
    let (fail_idx, fail_pivot) = cholesky(&a_indef).expect_err("Indefinite matrix must fail Cholesky");
    let (li, di) = ldlt(&a_indef);
    let mut indef_recon_err = 0.0_f64;
    for i in 0..3 {
        for j in 0..3 {
            let mut s = 0.0;
            for k in 0..3 {
                s += li[i][k] * di[k] * li[j][k];
            }
            indef_recon_err = indef_recon_err.max((a_indef[i][j] - s).abs());
        }
    }
    let n_pos = di.iter().filter(|&&v| v > 0.0).count();
    let n_neg = di.iter().filter(|&&v| v < 0.0).count();
    let det_indef: f64 = di.iter().product();

    assert!(recon_err < 1e-14, "recon_err={}", recon_err);
    assert!(solve_err < 1e-14, "solve_err={}", solve_err);
    assert!(det_rel_err < 1e-14, "det_rel_err={}", det_rel_err);
    assert_eq!(fail_idx, 1);
    assert!((fail_pivot + 3.0).abs() < 1e-15);
    assert!(indef_recon_err < 1e-15);
    assert_eq!((n_pos, n_neg), (2, 1));
    assert!((det_indef + 12.0).abs() < 1e-15);

    println!(
        "CHOLESKY_LDL_INERTIA_ORACLE PASS | recon_err={:.3e} solve_err={:.3e} det_chol={:.6} det_rel_err={:.3e} | WALL_INDEFINITE_PIVOT fail_idx={} fail_pivot={:.4} ldlt_err={:.3e} inertia=({},{},0) det_indef={:.4}",
        recon_err, solve_err, det_chol, det_rel_err, fail_idx, fail_pivot, indef_recon_err, n_pos, n_neg, det_indef
    );
}
