// Pure-Rust exact numerical oracle for Wave-14 Batch 1 (Suite 155):
// Metropolis-Hastings Detailed Balance, Spectral Gap Mixing & Metastable Barrier / Broken-Cycle Wall
// Zero external crates; compiles with `rustc -O`.

fn power_stationary(p: &[Vec<f64>], steps: usize) -> Vec<f64> {
    let n = p.len();
    let mut v = vec![1.0 / (n as f64); n];
    for _ in 0..steps {
        let mut nxt = vec![0.0; n];
        for i in 0..n {
            for j in 0..n {
                nxt[j] += v[i] * p[i][j];
            }
        }
        v = nxt;
    }
    v
}

fn mat_vec_t(p: &[Vec<f64>], v: &[f64]) -> Vec<f64> {
    let n = p.len();
    let mut nxt = vec![0.0; n];
    for i in 0..n {
        for j in 0..n {
            nxt[j] += v[i] * p[i][j];
        }
    }
    nxt
}

fn tv_dist(a: &[f64], b: &[f64]) -> f64 {
    0.5 * a.iter().zip(b.iter()).map(|(x, y)| (x - y).abs()).sum::<f64>()
}

fn chi2_dist(mu: &[f64], pi: &[f64]) -> f64 {
    mu.iter().zip(pi.iter()).map(|(m, p)| (m - p) * (m - p) / p).sum::<f64>()
}

fn build_mh_chain(energies: &[f64], beta: f64) -> (Vec<f64>, Vec<Vec<f64>>) {
    let n = energies.len();
    let mut w: Vec<f64> = energies.iter().map(|&e| (-beta * e).exp()).collect();
    let z: f64 = w.iter().sum();
    for x in &mut w {
        *x /= z;
    }
    // Symmetric nearest-neighbor random walk proposal on path graph {0, ..., n-1}
    let mut p = vec![vec![0.0; n]; n];
    for i in 0..n {
        let mut row_sum = 0.0;
        if i > 0 {
            let acc = (w[i - 1] / w[i]).min(1.0);
            p[i][i - 1] = 0.5 * acc;
            row_sum += p[i][i - 1];
        }
        if i + 1 < n {
            let acc = (w[i + 1] / w[i]).min(1.0);
            p[i][i + 1] = 0.5 * acc;
            row_sum += p[i][i + 1];
        }
        p[i][i] = 1.0 - row_sum;
    }
    (w, p)
}

// Compute second largest eigenvalue magnitude of reversible chain via similarity transform
// S_{ij} = sqrt(pi_i) P_{ij} / sqrt(pi_j), which is real symmetric!
fn second_eigenvalue_symmetric_jacobi(pi: &[f64], p: &[Vec<f64>]) -> f64 {
    let n = pi.len();
    let mut a = vec![vec![0.0; n]; n];
    for i in 0..n {
        for j in 0..n {
            a[i][j] = pi[i].sqrt() * p[i][j] / pi[j].sqrt();
        }
    }
    // Jacobi eigenvalue algorithm
    for _ in 0..400 {
        let mut max_off = 0.0;
        let (mut p_idx, mut q_idx) = (0, 1);
        for i in 0..n {
            for j in (i + 1)..n {
                if a[i][j].abs() > max_off {
                    max_off = a[i][j].abs();
                    p_idx = i;
                    q_idx = j;
                }
            }
        }
        if max_off < 1e-15 {
            break;
        }
        let app = a[p_idx][p_idx];
        let aqq = a[q_idx][q_idx];
        let apq = a[p_idx][q_idx];
        let tau = (aqq - app) / (2.0 * apq);
        let t = if tau >= 0.0 {
            1.0 / (tau + (1.0 + tau * tau).sqrt())
        } else {
            -1.0 / (-tau + (1.0 + tau * tau).sqrt())
        };
        let c = 1.0 / (1.0 + t * t).sqrt();
        let s = t * c;
        for k in 0..n {
            if k != p_idx && k != q_idx {
                let akp = a[k][p_idx];
                let akq = a[k][q_idx];
                a[k][p_idx] = c * akp - s * akq;
                a[p_idx][k] = a[k][p_idx];
                a[k][q_idx] = s * akp + c * akq;
                a[q_idx][k] = a[k][q_idx];
            }
        }
        a[p_idx][p_idx] = app - t * apq;
        a[q_idx][q_idx] = aqq + t * apq;
        a[p_idx][q_idx] = 0.0;
        a[q_idx][p_idx] = 0.0;
    }
    let mut eigs: Vec<f64> = (0..n).map(|i| a[i][i]).collect();
    eigs.sort_by(|x, y| y.partial_cmp(x).unwrap());
    // eigs[0] == 1.0; return max(|eigs[1]|, |eigs[n-1]|)
    eigs[1].abs().max(eigs[n - 1].abs())
}

fn main() {
    // 1. Reversible Metropolis-Hastings chain on a gentle 7-state harmonic well
    let well_e = vec![2.25, 1.0, 0.25, 0.0, 0.25, 1.0, 2.25];
    let (pi, p) = build_mh_chain(&well_e, 1.0);
    let mut max_db_err = 0.0_f64;
    for i in 0..pi.len() {
        for j in 0..pi.len() {
            let err = (pi[i] * p[i][j] - pi[j] * p[j][i]).abs();
            if err > max_db_err {
                max_db_err = err;
            }
        }
    }
    let pi_power = power_stationary(&p, 500);
    let stat_err = tv_dist(&pi_power, &pi);

    // 2. Exact spectral gap and geometric chi^2 contraction bound:
    // chi^2(mu_t, pi) <= lambda_*^(2t) * chi^2(mu_0, pi)
    let lam_star = second_eigenvalue_symmetric_jacobi(&pi, &p);
    let gap = 1.0 - lam_star;
    let mut mu = vec![0.0; pi.len()];
    mu[0] = 1.0;
    let chi2_0 = chi2_dist(&mu, &pi);
    let mut max_chi2_ratio = 0.0_f64;
    for t in 1..=30 {
        mu = mat_vec_t(&p, &mu);
        let c_t = chi2_dist(&mu, &pi);
        let bound = lam_star.powi((2 * t) as i32) * chi2_0;
        let ratio = c_t / (bound + 1e-30);
        if ratio > max_chi2_ratio {
            max_chi2_ratio = ratio;
        }
        assert!(c_t <= bound + 1e-13, "chi2 contraction failed at t={}", t);
    }
    let tv_30 = tv_dist(&mu, &pi);

    // 3. Honest Failure Wall A: Metastable double-well barrier collapses spectral gap exponentially
    let barrier_e = vec![0.0, 2.0, 5.0, 8.0, 5.0, 2.0, 0.0];
    let (pi_dw, p_dw) = build_mh_chain(&barrier_e, 1.5);
    let lam_dw = second_eigenvalue_symmetric_jacobi(&pi_dw, &p_dw);
    let gap_dw = 1.0 - lam_dw;
    let mut mu_dw = vec![0.0; 7];
    mu_dw[0] = 1.0;
    for _ in 0..200 {
        mu_dw = mat_vec_t(&p_dw, &mu_dw);
    }
    let tv_dw_200 = tv_dist(&mu_dw, &pi_dw);
    let left_mass_200: f64 = mu_dw[0..3].iter().sum();

    // 4. Honest Failure Wall B: Broken detailed balance (Kolmogorov cycle violation)
    // 3-state asymmetric cycle with uniform target pi = (1/3,1/3,1/3) but biased transition
    let p_broken = vec![
        vec![0.10, 0.70, 0.20],
        vec![0.15, 0.15, 0.70],
        vec![0.60, 0.25, 0.15],
    ];
    let fwd_cycle: f64 = p_broken[0][1] * p_broken[1][2] * p_broken[2][0];
    let rev_cycle: f64 = p_broken[0][2] * p_broken[2][1] * p_broken[1][0];
    let kolmogorov_gap = (fwd_cycle - rev_cycle).abs();
    let pi_broken = power_stationary(&p_broken, 400);
    let unif = vec![1.0 / 3.0; 3];
    let broken_bias_tv = tv_dist(&pi_broken, &unif);

    assert!(max_db_err < 1e-15, "detailed balance err={}", max_db_err);
    assert!(stat_err < 1e-14, "stationary err={}", stat_err);
    assert!(gap > 0.05, "harmonic well gap too small: {}", gap);
    assert!(tv_30 < 0.05, "harmonic well failed to mix: {}", tv_30);
    assert!(gap_dw < 1e-4, "double well barrier did not collapse gap: {}", gap_dw);
    assert!(tv_dw_200 > 0.45, "double well did not trap mass: {}", tv_dw_200);
    assert!(kolmogorov_gap > 0.25, "kolmogorov cycle violation too small");
    assert!(broken_bias_tv > 0.03, "broken DB stationary bias too small");

    println!(
        "MCMC_DETAILED_BALANCE_ORACLE PASS | max_db_err={:.3e} stat_err={:.3e} well_gap={:.6} max_chi2_ratio={:.6} tv_30={:.6} | WALL_DOUBLE_WELL gap_dw={:.3e} tv_dw_200={:.6} left_mass_200={:.6} | WALL_BROKEN_CYCLE kolmogorov_gap={:.6} broken_bias_tv={:.6}",
        max_db_err, stat_err, gap, max_chi2_ratio, tv_30, gap_dw, tv_dw_200, left_mass_200, kolmogorov_gap, broken_bias_tv
    );
}
