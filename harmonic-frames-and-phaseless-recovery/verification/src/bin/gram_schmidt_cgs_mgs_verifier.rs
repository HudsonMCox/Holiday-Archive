// Pure-Rust exact numerical oracle for Wave-14 Batch 2 (Suite 160):
// Classical vs Modified vs Reorthogonalized Gram-Schmidt (CGS2 "Twice is Enough") & Orthogonality Collapse Wall
// Zero external crates; compiles with `rustc -O`.

fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b.iter()).map(|(x, y)| x * y).sum()
}

fn norm(a: &[f64]) -> f64 {
    dot(a, a).sqrt()
}

fn orth_err_frob(q: &[Vec<f64>]) -> f64 {
    let k = q.len();
    let mut sum = 0.0;
    for i in 0..k {
        for j in 0..k {
            let g = dot(&q[i], &q[j]) - if i == j { 1.0 } else { 0.0 };
            sum += g * g;
        }
    }
    sum.sqrt()
}

fn recon_err_frob(a: &[Vec<f64>], q: &[Vec<f64>], r: &[Vec<f64>]) -> f64 {
    let k = a.len();
    let m = a[0].len();
    let mut sum = 0.0;
    for j in 0..k {
        for row in 0..m {
            let mut qr = 0.0;
            for i in 0..=j {
                qr += q[i][row] * r[i][j];
            }
            let diff = a[j][row] - qr;
            sum += diff * diff;
        }
    }
    sum.sqrt()
}

fn cgs(a: &[Vec<f64>]) -> (Vec<Vec<f64>>, Vec<Vec<f64>>) {
    let k = a.len();
    let m = a[0].len();
    let mut q = vec![vec![0.0; m]; k];
    let mut r = vec![vec![0.0; k]; k];
    for j in 0..k {
        let mut v = a[j].clone();
        for i in 0..j {
            r[i][j] = dot(&q[i], &a[j]);
        }
        for i in 0..j {
            for row in 0..m {
                v[row] -= r[i][j] * q[i][row];
            }
        }
        let nrm = norm(&v);
        r[j][j] = nrm;
        for row in 0..m {
            q[j][row] = v[row] / nrm;
        }
    }
    (q, r)
}

fn mgs(a: &[Vec<f64>]) -> (Vec<Vec<f64>>, Vec<Vec<f64>>) {
    let k = a.len();
    let m = a[0].len();
    let mut q = vec![vec![0.0; m]; k];
    let mut r = vec![vec![0.0; k]; k];
    for j in 0..k {
        let mut v = a[j].clone();
        for i in 0..j {
            let rij = dot(&q[i], &v);
            r[i][j] = rij;
            for row in 0..m {
                v[row] -= rij * q[i][row];
            }
        }
        let nrm = norm(&v);
        r[j][j] = nrm;
        for row in 0..m {
            q[j][row] = v[row] / nrm;
        }
    }
    (q, r)
}

fn cgs2(a: &[Vec<f64>]) -> (Vec<Vec<f64>>, Vec<Vec<f64>>) {
    let k = a.len();
    let m = a[0].len();
    let mut q = vec![vec![0.0; m]; k];
    let mut r = vec![vec![0.0; k]; k];
    for j in 0..k {
        let mut v = a[j].clone();
        // Pass 1
        let mut s1 = vec![0.0; j];
        for i in 0..j {
            s1[i] = dot(&q[i], &v);
        }
        for i in 0..j {
            for row in 0..m {
                v[row] -= s1[i] * q[i][row];
            }
        }
        // Pass 2 ("Twice is enough", Kahan-Parlett)
        let mut s2 = vec![0.0; j];
        for i in 0..j {
            s2[i] = dot(&q[i], &v);
        }
        for i in 0..j {
            r[i][j] = s1[i] + s2[i];
            for row in 0..m {
                v[row] -= s2[i] * q[i][row];
            }
        }
        let nrm = norm(&v);
        r[j][j] = nrm;
        for row in 0..m {
            q[j][row] = v[row] / nrm;
        }
    }
    (q, r)
}

fn build_hilbert_cols(n: usize) -> Vec<Vec<f64>> {
    let mut cols = vec![vec![0.0; n]; n];
    for j in 0..n {
        for i in 0..n {
            cols[j][i] = 1.0 / ((i + j + 1) as f64);
        }
    }
    cols
}

fn main() {
    // 1. 6x6 Hilbert matrix (kappa_2 ~ 1.50e7):
    // CGS loses ~14 digits (kappa^2 * u), MGS loses ~7 digits (kappa * u), CGS2 stays at machine epsilon (~1e-16)!
    let h6 = build_hilbert_cols(6);
    let (q_cgs, r_cgs) = cgs(&h6);
    let (q_mgs, r_mgs) = mgs(&h6);
    let (q_cgs2, r_cgs2) = cgs2(&h6);

    let err_cgs = orth_err_frob(&q_cgs);
    let err_mgs = orth_err_frob(&q_mgs);
    let err_cgs2 = orth_err_frob(&q_cgs2);
    let rec_cgs2 = recon_err_frob(&h6, &q_cgs2, &r_cgs2);
    let rec_cgs = recon_err_frob(&h6, &q_cgs, &r_cgs);
    let rec_mgs = recon_err_frob(&h6, &q_mgs, &r_mgs);
    let gain_cgs2_over_cgs = err_cgs / err_cgs2;
    let gain_cgs2_over_mgs = err_mgs / err_cgs2;

    // 2. Honest Failure Wall: 8x8 Hilbert matrix (kappa_2 ~ 1.53e10)
    // CGS suffers TOTAL orthogonality collapse (||Q^T Q - I||_F > 1.0, duplicate vectors!),
    // while CGS2 still achieves machine-precision orthogonality < 1e-15!
    let h8 = build_hilbert_cols(8);
    let (q8_cgs, _) = cgs(&h8);
    let (q8_mgs, _) = mgs(&h8);
    let (q8_cgs2, _) = cgs2(&h8);
    let err8_cgs = orth_err_frob(&q8_cgs);
    let err8_mgs = orth_err_frob(&q8_mgs);
    let err8_cgs2 = orth_err_frob(&q8_cgs2);

    assert!(err_cgs2 < 1e-15, "CGS2 H6 orth err={}", err_cgs2);
    assert!(rec_cgs2 < 1e-15 && rec_cgs < 1e-15 && rec_mgs < 1e-15);
    assert!(err_mgs > 1e-10, "MGS H6 orth err={}", err_mgs);
    assert!(err_cgs > 1e-5, "CGS H6 orth err={}", err_cgs);
    assert!(err8_cgs > 1.0, "CGS H8 total collapse wall failed: {}", err8_cgs);
    assert!(err8_cgs2 < 1e-15, "CGS2 H8 orth err={}", err8_cgs2);

    println!(
        "GRAM_SCHMIDT_CGS_MGS_ORACLE PASS | H6 err_cgs={:.3e} err_mgs={:.3e} err_cgs2={:.3e} rec_cgs2={:.3e} gain_vs_cgs={:.3e} gain_vs_mgs={:.3e} | WALL_H8_COLLAPSE err8_cgs={:.6} err8_mgs={:.3e} err8_cgs2={:.3e}",
        err_cgs, err_mgs, err_cgs2, rec_cgs2, gain_cgs2_over_cgs, gain_cgs2_over_mgs,
        err8_cgs, err8_mgs, err8_cgs2
    );
}
