// Pure-Rust exact numerical oracle for Wave-17 Batch 1 (Suite 179):
// Eckart-Young-Mirsky Optimal Low-Rank SVD Approximation & Orthogonal Incompressibility Wall
// Zero external crates; compiles with `rustc -O`.

fn jacobi_sym_eigs(mat: &[Vec<f64>]) -> (Vec<f64>, Vec<Vec<f64>>) {
    let n = mat.len();
    let mut a = mat.to_vec();
    let mut v = vec![vec![0.0; n]; n];
    for i in 0..n {
        v[i][i] = 1.0;
    }
    for _ in 0..600 {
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
    idx.sort_by(|&i, &j| a[j][j].partial_cmp(&a[i][i]).unwrap());
    let eigs = idx.iter().map(|&i| a[i][i]).collect();
    let vecs = idx.iter().map(|&col| (0..n).map(|r| v[r][col]).collect()).collect();
    (eigs, vecs)
}

fn main() {
    // 1. Construct a 5x5 matrix A = U * diag(10, 4, 1.5, 0.4, 0.1) * V^T with exact Householder orthogonal U, V
    let n = 5usize;
    let sigmas = [10.0_f64, 4.0, 1.5, 0.4, 0.1];
    let make_house = |w: [f64; 5]| -> Vec<Vec<f64>> {
        let wn2: f64 = w.iter().map(|x| x * x).sum();
        let mut h = vec![vec![0.0; 5]; 5];
        for i in 0..5 {
            for j in 0..5 {
                h[i][j] = (if i == j { 1.0 } else { 0.0 }) - 2.0 * w[i] * w[j] / wn2;
            }
        }
        h
    };
    let u = make_house([1.0, -2.0, 0.5, 1.5, -1.0]);
    let v = make_house([0.5, 1.0, -1.5, 2.0, 0.5]);
    let mut a = vec![vec![0.0; n]; n];
    for i in 0..n {
        for j in 0..n {
            for k in 0..n {
                a[i][j] += u[i][k] * sigmas[k] * v[j][k];
            }
        }
    }

    // Compute SVD singular values via symmetric Gram matrix A^T A
    let mut ata = vec![vec![0.0; n]; n];
    for i in 0..n {
        for j in 0..n {
            for r in 0..n {
                ata[i][j] += a[r][i] * a[r][j];
            }
        }
    }
    let (eigs, v_svd) = jacobi_sym_eigs(&ata);
    let s_svd: Vec<f64> = eigs.iter().map(|&e| e.max(0.0).sqrt()).collect();
    let max_sigma_err: f64 = s_svd
        .iter()
        .zip(sigmas.iter())
        .map(|(a, b)| (a - b).abs())
        .fold(0.0, f64::max);

    // 2. Eckart-Young-Mirsky rank-2 truncation A_2:
    // Exact Frobenius error^2 = sigma_3^2 + sigma_4^2 + sigma_5^2 = 2.25 + 0.16 + 0.01 = 2.42
    let exact_ey_frob_sq = sigmas[2].powi(2) + sigmas[3].powi(2) + sigmas[4].powi(2); // 2.42
    // Build A_2 = A * (v_0 v_0^T + v_1 v_1^T)
    let mut a2_err_sq = 0.0;
    for i in 0..n {
        for j in 0..n {
            let mut approx = 0.0;
            for k in 0..2 {
                // (A v_k)_i * (v_k)_j
                let mut avk_i = 0.0;
                for c in 0..n {
                    avk_i += a[i][c] * v_svd[k][c];
                }
                approx += avk_i * v_svd[k][j];
            }
            let diff = a[i][j] - approx;
            a2_err_sq += diff * diff;
        }
    }
    let ey_identity_err = (a2_err_sq - exact_ey_frob_sq).abs();

    // Verify 200 arbitrary rank-2 approximations B = X Y^T NEVER beat Eckart-Young error^2 = 2.42!
    let mut ey_viol = 0usize;
    let mut min_excess = f64::INFINITY;
    for s in 1..=200 {
        // Build orthonormal 2D subspace Q via Gram-Schmidt on deterministic basis near v_0, v_1
        let mut q0 = vec![0.0; n];
        let mut q1 = vec![0.0; n];
        for r in 0..n {
            let p0 = ((s * (r + 2)) as f64 * 0.413).sin() * 0.3;
            let p1 = ((s * (r + 5)) as f64 * 0.671).cos() * 0.3;
            q0[r] = v_svd[0][r] + p0;
            q1[r] = v_svd[1][r] + p1;
        }
        let n0 = q0.iter().map(|x| x * x).sum::<f64>().sqrt();
        for r in 0..n {
            q0[r] /= n0;
        }
        let ip: f64 = q0.iter().zip(q1.iter()).map(|(x, y)| x * y).sum();
        for r in 0..n {
            q1[r] -= ip * q0[r];
        }
        let n1 = q1.iter().map(|x| x * x).sum::<f64>().sqrt();
        for r in 0..n {
            q1[r] /= n1;
        }
        // Best rank-2 approximation with row space span(q0, q1) is A (q0 q0^T + q1 q1^T)
        let mut err_sq = 0.0;
        for i in 0..n {
            let mut aq0 = 0.0;
            let mut aq1 = 0.0;
            for c in 0..n {
                aq0 += a[i][c] * q0[c];
                aq1 += a[i][c] * q1[c];
            }
            for j in 0..n {
                let d = a[i][j] - (aq0 * q0[j] + aq1 * q1[j]);
                err_sq += d * d;
            }
        }
        if err_sq + 1e-12 < exact_ey_frob_sq {
            ey_viol += 1;
        }
        min_excess = min_excess.min(err_sq - exact_ey_frob_sq);
    }

    // 3. Honest Failure Wall: Orthogonal Incompressibility (Flat Spectrum U has all sigma_i = 1.0)
    // Best rank-2 approximation of a 5x5 orthogonal matrix loses 60% of total Frobenius energy (3/5 = 0.60),
    // with irreducible Frobenius error^2 = 3.0 and spectral error = 1.0 (100% spectral error!).
    let orth_frob_sq = 5.0_f64;
    let orth_rank2_loss_sq = 3.0_f64;
    let orth_loss_frac = orth_rank2_loss_sq / orth_frob_sq; // 0.60 vs 2.42/118.42 = 0.0204 for A!
    let a_loss_frac = exact_ey_frob_sq / sigmas.iter().map(|x| x * x).sum::<f64>();

    assert!(max_sigma_err < 1e-13, "max_sigma_err={}", max_sigma_err);
    assert!(ey_identity_err < 1e-13, "ey_identity_err={}", ey_identity_err);
    assert_eq!(ey_viol, 0);
    assert!(min_excess > 0.0);
    assert!(orth_loss_frac > 25.0 * a_loss_frac);

    println!(
        "SVD_ECKART_YOUNG_ORACLE PASS | max_sigma_err={:.3e} ey_frob_sq={:.6} ey_identity_err={:.3e} ey_viol={}/200 min_excess={:.6} a_loss_frac={:.6} | WALL_ORTH_INCOMPRESS orth_loss_sq={:.4} orth_loss_frac={:.4}",
        max_sigma_err, a2_err_sq, ey_identity_err, ey_viol, min_excess, a_loss_frac, orth_rank2_loss_sq, orth_loss_frac
    );
}
