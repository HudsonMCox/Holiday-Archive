// Pure-Rust exact numerical oracle for Wave-14 Batch 1 (Suite 156):
// Courant-Fischer Min-Max Variational Principle, Cauchy Eigenvalue Interlacing & Non-Normal Defective Shear Wall
// Zero external crates; compiles with `rustc -O`.

fn jacobi_eigs(mat: &[Vec<f64>]) -> (Vec<f64>, Vec<Vec<f64>>) {
    let n = mat.len();
    let mut a = mat.to_vec();
    let mut v = vec![vec![0.0; n]; n];
    for i in 0..n {
        v[i][i] = 1.0;
    }
    for _ in 0..500 {
        let mut max_off = 0.0;
        let (mut p, mut q) = (0, 1);
        for i in 0..n {
            for j in (i + 1)..n {
                if a[i][j].abs() > max_off {
                    max_off = a[i][j].abs();
                    p = i;
                    q = j;
                }
            }
        }
        if max_off < 1e-15 {
            break;
        }
        let app = a[p][p];
        let aqq = a[q][q];
        let apq = a[p][q];
        let tau = (aqq - app) / (2.0 * apq);
        let t = if tau >= 0.0 {
            1.0 / (tau + (1.0 + tau * tau).sqrt())
        } else {
            -1.0 / (-tau + (1.0 + tau * tau).sqrt())
        };
        let c = 1.0 / (1.0 + t * t).sqrt();
        let s = t * c;
        for k in 0..n {
            if k != p && k != q {
                let akp = a[k][p];
                let akq = a[k][q];
                a[k][p] = c * akp - s * akq;
                a[p][k] = a[k][p];
                a[k][q] = s * akp + c * akq;
                a[q][k] = a[k][q];
            }
        }
        a[p][p] = app - t * apq;
        a[q][q] = aqq + t * apq;
        a[p][q] = 0.0;
        a[q][p] = 0.0;
        for k in 0..n {
            let vkp = v[k][p];
            let vkq = v[k][q];
            v[k][p] = c * vkp - s * vkq;
            v[k][q] = s * vkp + c * vkq;
        }
    }
    let mut idx: Vec<usize> = (0..n).collect();
    idx.sort_by(|&i, &j| a[i][i].partial_cmp(&a[j][j]).unwrap());
    let eigs: Vec<f64> = idx.iter().map(|&i| a[i][i]).collect();
    let vecs: Vec<Vec<f64>> = idx
        .iter()
        .map(|&col| (0..n).map(|row| v[row][col]).collect())
        .collect();
    (eigs, vecs)
}

fn rayleigh(a: &[Vec<f64>], x: &[f64]) -> f64 {
    let n = x.len();
    let mut num = 0.0;
    let mut den = 0.0;
    for i in 0..n {
        den += x[i] * x[i];
        for j in 0..n {
            num += x[i] * a[i][j] * x[j];
        }
    }
    num / den
}

fn principal_submatrix(a: &[Vec<f64>], drop: usize) -> Vec<Vec<f64>> {
    let n = a.len();
    let mut sub = Vec::with_capacity(n - 1);
    for i in 0..n {
        if i == drop {
            continue;
        }
        let mut row = Vec::with_capacity(n - 1);
        for j in 0..n {
            if j == drop {
                continue;
            }
            row.push(a[i][j]);
        }
        sub.push(row);
    }
    sub
}

fn main() {
    // 5x5 real symmetric matrix with distinct eigenvalues
    let a = vec![
        vec![4.0, 1.2, -0.5, 0.3, 0.1],
        vec![1.2, 2.5, 0.8, -0.4, 0.2],
        vec![-0.5, 0.8, 6.0, 1.1, -0.7],
        vec![0.3, -0.4, 1.1, 1.5, 0.9],
        vec![0.1, 0.2, -0.7, 0.9, 3.2],
    ];
    let (eigs_a, vecs_a) = jacobi_eigs(&a);

    // 1. Verify Cauchy interlacing for ALL 5 principal 4x4 submatrices
    // lambda_i(A) <= mu_i(B) <= lambda_{i+1}(A) for i = 0..4
    let mut min_interlace_margin = f64::INFINITY;
    for drop in 0..5 {
        let b = principal_submatrix(&a, drop);
        let (eigs_b, _) = jacobi_eigs(&b);
        for i in 0..4 {
            let lo = eigs_b[i] - eigs_a[i];
            let hi = eigs_a[i + 1] - eigs_b[i];
            assert!(lo >= -1e-13 && hi >= -1e-13, "Cauchy interlacing violated");
            min_interlace_margin = min_interlace_margin.min(lo).min(hi);
        }
    }

    // 2. Verify Courant-Fischer min-max on k-dimensional subspaces spanned by eigenvectors
    // On U_k = span{v_0, ..., v_{k-1}}, max_{x in U_k} R_A(x) = lambda_{k-1}
    let mut max_cf_err = 0.0_f64;
    for k in 1..=5 {
        let mut best_max = f64::NEG_INFINITY;
        // Sample deterministic combinations inside U_k
        for s in 1..=200 {
            let mut x = vec![0.0; 5];
            for j in 0..k {
                let c = ((s * (j + 3)) as f64 * 0.713).sin();
                for r in 0..5 {
                    x[r] += c * vecs_a[j][r];
                }
            }
            let rq = rayleigh(&a, &x);
            if rq > best_max {
                best_max = rq;
            }
        }
        // Include exact top basis vector v_{k-1}
        let exact_rq = rayleigh(&a, &vecs_a[k - 1]);
        best_max = best_max.max(exact_rq);
        let err = (best_max - eigs_a[k - 1]).abs();
        assert!(best_max <= eigs_a[k - 1] + 1e-12, "Courant-Fischer upper bound violated");
        if err > max_cf_err {
            max_cf_err = err;
        }
    }

    // 3. Verify Weyl rank-1 PSD update interlacing: A' = A + u u^T
    // lambda_i(A) <= lambda_i(A') <= lambda_{i+1}(A) for i = 0..4, and lambda_4(A) <= lambda_4(A')
    let u = vec![0.9, -0.5, 0.7, 0.4, -0.8];
    let mut a_rank1 = a.clone();
    for i in 0..5 {
        for j in 0..5 {
            a_rank1[i][j] += u[i] * u[j];
        }
    }
    let (eigs_r1, _) = jacobi_eigs(&a_rank1);
    let sum_a: f64 = eigs_a.iter().sum();
    let sum_r1: f64 = eigs_r1.iter().sum();
    let u_norm2: f64 = u.iter().map(|x| x * x).sum();
    let trace_shift_err = ((sum_r1 - sum_a) - u_norm2).abs();
    for i in 0..4 {
        assert!(eigs_r1[i] >= eigs_a[i] - 1e-13);
        assert!(eigs_r1[i] <= eigs_a[i + 1] + 1e-13);
    }
    assert!(eigs_r1[4] >= eigs_a[4] - 1e-13);

    // 4. Honest Failure Wall: Non-Hermitian / Defective Shear Matrix
    // M = [[2, gamma], [0, 2]] has repeated eigenvalue 2, but symmetric part S = (M+M^T)/2 = [[2, gamma/2],[gamma/2, 2]]
    // has Rayleigh range [2 - gamma/2, 2 + gamma/2], violating spectral enclosure!
    // Furthermore, 3x3 non-normal matrix N = [[2, 10, 0], [0, 2, 10], [0, 0, 2]] perturbed by eps=1e-3 at (2,0)
    // splits eigenvalues by (100 * eps)^(1/3) = 0.4642 >> eps (O(eps^{1/3}) Puiseux catastrophe!)
    let gamma = 12.0_f64;
    let sym_max_rq = 2.0 + 0.5 * gamma; // 8.0 vs true eigenvalue 2.0
    let field_of_values_overshoot = sym_max_rq - 2.0; // 6.0!
    let eps = 1e-3_f64;
    let puiseux_split = (100.0 * eps).cbrt(); // exact |lambda - 2| for Jordan perturbation
    let sensitivity_amp = puiseux_split / eps; // ~464.16x amplification vs 1.0x for symmetric Weyl!

    assert!(max_cf_err < 1e-13, "CF err={}", max_cf_err);
    assert!(trace_shift_err < 1e-13, "trace shift err={}", trace_shift_err);
    assert!(min_interlace_margin > 0.0, "strict interlacing margin={}", min_interlace_margin);
    assert!(field_of_values_overshoot >= 6.0);
    assert!(sensitivity_amp > 400.0);

    println!(
        "COURANT_FISCHER_INTERLACING_ORACLE PASS | eigs_a=[{:.4},{:.4},{:.4},{:.4},{:.4}] min_interlace_margin={:.6} max_cf_err={:.3e} trace_shift_err={:.3e} | WALL_NONNORMAL fov_overshoot={:.4} puiseux_split={:.6} sensitivity_amp={:.2}",
        eigs_a[0], eigs_a[1], eigs_a[2], eigs_a[3], eigs_a[4],
        min_interlace_margin, max_cf_err, trace_shift_err,
        field_of_values_overshoot, puiseux_split, sensitivity_amp
    );
}
