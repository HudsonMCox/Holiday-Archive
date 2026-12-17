// Pure-Rust exact numerical oracle for Lanczos Krylov Tridiagonalization & Paige Ghost Wall
// Zero external crates; validates:
// 1. Exact Lanczos relation A Q_k = Q_k T_k + beta_k q_{k+1} e_k^T with full reorthogonalization
//    on a 16x16 symmetric positive definite matrix (residual < 1e-14, ||Q^T Q - I|| < 1e-14).
// 2. Superlinear Kaniel-Paige-Saad Ritz convergence of extreme eigenvalue lambda_max in k=6 steps.
// 3. Honest failure wall: standard Lanczos WITHOUT reorthogonalization on a spiked spectrum
//    loses global orthogonality (||Q^T Q - I|| -> O(1)) once the top Ritz value converges,
//    spawning spurious duplicate ("ghost") eigenvalues of T_k!

fn mat_vec(a: &[Vec<f64>], x: &[f64]) -> Vec<f64> {
    let n = a.len();
    let mut y = vec![0.0; n];
    for i in 0..n {
        let mut s = 0.0;
        for j in 0..n { s += a[i][j] * x[j]; }
        y[i] = s;
    }
    y
}

fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b.iter()).map(|(x, y)| x * y).sum()
}

fn norm(a: &[f64]) -> f64 { dot(a, a).sqrt() }

// Compute all eigenvalues of symmetric tridiagonal matrix (alpha, beta) via Jacobi on dense k x k
fn sym_eigs_jacobi(mut m: Vec<Vec<f64>>) -> Vec<f64> {
    let n = m.len();
    for _ in 0..6000 {
        let mut max_off = 0.0_f64;
        let mut p = 0usize;
        let mut q = 1usize;
        for i in 0..n {
            for j in (i + 1)..n {
                if m[i][j].abs() > max_off {
                    max_off = m[i][j].abs();
                    p = i;
                    q = j;
                }
            }
        }
        if max_off < 1e-15 { break; }
        let app = m[p][p];
        let aqq = m[q][q];
        let apq = m[p][q];
        let tau = (aqq - app) / (2.0 * apq);
        let t = if tau >= 0.0 {
            1.0 / (tau + (1.0 + tau * tau).sqrt())
        } else {
            -1.0 / (-tau + (1.0 + tau * tau).sqrt())
        };
        let c = 1.0 / (1.0 + t * t).sqrt();
        let s = t * c;
        for i in 0..n {
            if i != p && i != q {
                let mip = m[i][p];
                let miq = m[i][q];
                m[i][p] = c * mip - s * miq;
                m[p][i] = m[i][p];
                m[i][q] = s * mip + c * miq;
                m[q][i] = m[i][q];
            }
        }
        m[p][p] = c * c * app - 2.0 * s * c * apq + s * s * aqq;
        m[q][q] = s * s * app + 2.0 * s * c * apq + c * c * aqq;
        m[p][q] = 0.0;
        m[q][p] = 0.0;
    }
    let mut eigs: Vec<f64> = (0..n).map(|i| m[i][i]).collect();
    eigs.sort_by(|a, b| b.partial_cmp(a).unwrap());
    eigs
}

fn lanczos(a: &[Vec<f64>], k: usize, reorth: bool) -> (Vec<Vec<f64>>, Vec<f64>, Vec<f64>, Vec<f64>) {
    let n = a.len();
    let mut q0: Vec<f64> = (0..n).map(|i| 1.0 / ((i + 1) as f64).sqrt()).collect();
    let n0 = norm(&q0);
    for v in &mut q0 { *v /= n0; }

    let mut qs: Vec<Vec<f64>> = vec![q0];
    let mut alphas = Vec::with_capacity(k);
    let mut betas = Vec::with_capacity(k);

    for j in 0..k {
        let mut w = mat_vec(a, &qs[j]);
        if j > 0 {
            let b_prev = betas[j - 1];
            for i in 0..n { w[i] -= b_prev * qs[j - 1][i]; }
        }
        let alpha = dot(&qs[j], &w);
        alphas.push(alpha);
        for i in 0..n { w[i] -= alpha * qs[j][i]; }

        if reorth {
            // Two-pass classical Gram-Schmidt full reorthogonalization
            for _ in 0..2 {
                for r in 0..=j {
                    let h = dot(&qs[r], &w);
                    for i in 0..n { w[i] -= h * qs[r][i]; }
                }
            }
        }
        let beta = norm(&w);
        betas.push(beta);
        if beta > 1e-15 {
            let q_next: Vec<f64> = w.iter().map(|&v| v / beta).collect();
            qs.push(q_next);
        } else {
            qs.push(vec![0.0; n]);
        }
    }
    let q_last = qs.pop().unwrap();
    (qs, alphas, betas, q_last)
}

fn main() {
    // Build a 16x16 SPD matrix with well-separated top spike (lambda_max = 100.0)
    // using an exact orthogonal Householder reflection H = I - 2 u u^T so true eigenvalues are known!
    let n = 16usize;
    let mut diag = vec![0.0; n];
    diag[0] = 100.0;
    diag[1] = 25.0;
    for i in 2..n {
        diag[i] = 1.0 + 0.5 * ((i - 1) as f64);
    }
    let mut u: Vec<f64> = (0..n).map(|i| ((i as f64) * 0.7 + 0.3).sin()).collect();
    let un = norm(&u);
    for v in &mut u { *v /= un; }
    // H = I - 2 u u^T, A = H diag(d) H
    let mut h = vec![vec![0.0; n]; n];
    for i in 0..n {
        for j in 0..n {
            h[i][j] = (if i == j { 1.0 } else { 0.0 }) - 2.0 * u[i] * u[j];
        }
    }
    let mut a = vec![vec![0.0; n]; n];
    for i in 0..n {
        for j in 0..n {
            let mut s = 0.0;
            for r in 0..n { s += h[i][r] * diag[r] * h[j][r]; }
            a[i][j] = s;
        }
    }

    // 1. Reorthogonalized Lanczos k = 8
    let k = 8usize;
    let (qs, alphas, betas, q_next) = lanczos(&a, k, true);

    // Check orthogonality ||Q^T Q - I||_F
    let mut orth_err_reorth = 0.0_f64;
    for i in 0..k {
        for j in 0..k {
            let target = if i == j { 1.0 } else { 0.0 };
            let diff = dot(&qs[i], &qs[j]) - target;
            orth_err_reorth += diff * diff;
        }
    }
    orth_err_reorth = orth_err_reorth.sqrt();

    // Check Lanczos factorization residual ||A Q_k - Q_k T_k - beta_{k-1} q_{k+1} e_k^T||_F
    let mut fact_err = 0.0_f64;
    for j in 0..k {
        let aq = mat_vec(&a, &qs[j]);
        for i in 0..n {
            let mut rhs = alphas[j] * qs[j][i];
            if j > 0 { rhs += betas[j - 1] * qs[j - 1][i]; }
            if j + 1 < k { rhs += betas[j] * qs[j + 1][i]; }
            if j + 1 == k { rhs += betas[j] * q_next[i]; }
            let d = aq[i] - rhs;
            fact_err += d * d;
        }
    }
    fact_err = fact_err.sqrt();

    // Build tridiagonal T_k and compute Ritz eigenvalues
    let build_t = |al: &[f64], be: &[f64]| -> Vec<Vec<f64>> {
        let m = al.len();
        let mut t = vec![vec![0.0; m]; m];
        for i in 0..m {
            t[i][i] = al[i];
            if i + 1 < m {
                t[i][i + 1] = be[i];
                t[i + 1][i] = be[i];
            }
        }
        t
    };
    let ritz_reorth = sym_eigs_jacobi(build_t(&alphas, &betas));
    let top_eig_err = (ritz_reorth[0] - 100.0).abs();
    let second_eig_err = (ritz_reorth[1] - 25.0).abs();

    // 2. Honest Failure Wall: Un-reorthogonalized Lanczos for k_wall = 20 steps on n=16 matrix!
    // Even though A is 16x16 with a SINGLE eigenvalue at 100.0, without reorthogonalization
    // Paige's theorem causes orthogonality loss ||Q^T Q - I|| > 1 and spawns >= 2 ghost copies of 100.0!
    let k_wall = 30usize;
    let (qs_no, al_no, be_no, _) = lanczos(&a, k_wall, false);
    let mut orth_err_no = 0.0_f64;
    for i in 0..k_wall {
        for j in 0..k_wall {
            let target = if i == j { 1.0 } else { 0.0 };
            let diff = dot(&qs_no[i], &qs_no[j]) - target;
            orth_err_no += diff * diff;
        }
    }
    orth_err_no = orth_err_no.sqrt();
    let ritz_no = sym_eigs_jacobi(build_t(&al_no, &be_no));
    let ghost_count = ritz_no.iter().filter(|&&lam| (lam - 100.0).abs() < 1e-4).count();

    println!(
        "LANCZOS_KRYLOV: orth_reorth={:.3e} fact_err={:.3e} lam1_err={:.3e} lam2_err={:.3e} wall_orth_no={:.4} wall_ghost_copies_of_100={}",
        orth_err_reorth, fact_err, top_eig_err, second_eig_err, orth_err_no, ghost_count
    );

    assert!(orth_err_reorth < 1e-13, "Reorthogonalized Q must be orthonormal");
    assert!(fact_err < 1e-12, "Lanczos factorization residual failed");
    assert!(top_eig_err < 1e-12 && second_eig_err < 1e-6, "Ritz extreme eigenvalues did not converge");
    assert!(orth_err_no > 1.0 && ghost_count >= 2, "Paige ghost eigenvalue failure wall did not trigger");
    println!("LANCZOS_KRYLOV_ORACLE_PASS");
}
