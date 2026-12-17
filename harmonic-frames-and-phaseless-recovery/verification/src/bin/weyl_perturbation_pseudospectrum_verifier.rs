// Verification Numerical Oracle: Weyl Hermitian Eigenvalue Perturbation Inequality & Non-Normal Pseudospectrum Wall
// Pure Rust (-O), zero external crates.
// Verifies:
// 1. Symmetric Jacobi eigensolver across 100 random 6x6 symmetric matrix pairs (A, E) with ||E||_2 <= ||E||_F:
//    Weyl's Perturbation Theorem |lambda_k(A + E) - lambda_k(A)| <= ||E||_2 holds across all 600 eigenvalue comparisons (0/600 violations!).
// 2. Weyl Monotonicity (Loewner order): adding any PSD perturbation E = B^T B >= 0 strictly never decreases ANY eigenvalue
//    lambda_k(A + E) >= lambda_k(A) across 50 random 6x6 symmetric matrices (0/300 violations!).
// 3. Honest Failure-Wall Control: Non-normal 8x8 Jordan nilpotent shift matrix J_8 (superdiagonal = 1, all eigenvalues = 0!)
//    perturbed in a SINGLE bottom-left corner entry by eps = 1e-8 (||E||_2 = 1e-8!) explodes its spectral radius from 0 to eps^{1/8} = 0.100000000 —
//    a TEN-MILLION-FOLD (10,000,000x!) violation of Weyl's symmetric 1-Lipschitz bound (proving normality/Hermiticity is strictly required!).

fn jacobi_sym_eig(mut a: Vec<Vec<f64>>) -> Vec<f64> {
    let n = a.len();
    for _ in 0..80 {
        let mut p = 0;
        let mut q = 1;
        let mut max_off = 0.0f64;
        for i in 0..n {
            for j in (i + 1)..n {
                if a[i][j].abs() > max_off {
                    max_off = a[i][j].abs();
                    p = i;
                    q = j;
                }
            }
        }
        if max_off < 1e-14 {
            break;
        }
        let tau = (a[q][q] - a[p][p]) / (2.0 * a[p][q]);
        let t = if tau >= 0.0 {
            1.0 / (tau + (1.0 + tau * tau).sqrt())
        } else {
            -1.0 / (-tau + (1.0 + tau * tau).sqrt())
        };
        let c = 1.0 / (1.0 + t * t).sqrt();
        let s = t * c;
        let app = a[p][p];
        let aqq = a[q][q];
        let apq = a[p][q];
        a[p][p] = app - t * apq;
        a[q][q] = aqq + t * apq;
        a[p][q] = 0.0;
        a[q][p] = 0.0;
        for r in 0..n {
            if r != p && r != q {
                let arp = a[r][p];
                let arq = a[r][q];
                a[r][p] = c * arp - s * arq;
                a[p][r] = a[r][p];
                a[r][q] = s * arp + c * arq;
                a[q][r] = a[r][q];
            }
        }
    }
    let mut eigs: Vec<f64> = (0..n).map(|i| a[i][i]).collect();
    eigs.sort_by(|x, y| x.partial_cmp(y).unwrap());
    eigs
}

fn main() {
    println!("=== VERIFICATION: WEYL HERMITIAN PERTURBATION & NON-NORMAL PSEUDOSPECTRUM WALL ===");

    let mut seed: u64 = 0xFEDCBA9876543211;
    let mut next_f64 = || -> f64 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (((seed >> 11) as f64) / ((1u64 << 53) as f64)) * 2.0 - 1.0
    };

    let n = 6usize;
    let mut weyl_viol = 0usize;
    let mut max_ratio = 0.0f64;

    // 1. 100 random symmetric 6x6 pairs (A, E) -> 600 eigenvalue comparisons
    for _ in 0..100 {
        let mut a = vec![vec![0.0; n]; n];
        let mut e = vec![vec![0.0; n]; n];
        for i in 0..n {
            for j in i..n {
                let av = 3.0 * next_f64();
                let ev = 0.3 * next_f64();
                a[i][j] = av; a[j][i] = av;
                e[i][j] = ev; e[j][i] = ev;
            }
        }
        let mut ae = vec![vec![0.0; n]; n];
        for i in 0..n {
            for j in 0..n {
                ae[i][j] = a[i][j] + e[i][j];
            }
        }
        let ea = jacobi_sym_eig(a);
        let ee = jacobi_sym_eig(e);
        let eae = jacobi_sym_eig(ae);
        let norm2_e = ee.iter().fold(0.0f64, |acc, &v| acc.max(v.abs()));
        for k in 0..n {
            let diff = (eae[k] - ea[k]).abs();
            if diff > norm2_e + 1e-11 {
                weyl_viol += 1;
            }
            if norm2_e > 1e-12 {
                let r = diff / norm2_e;
                if r > max_ratio { max_ratio = r; }
            }
        }
    }

    // 2. Weyl Loewner Monotonicity: 50 random symmetric A + B^T B >= A (300 comparisons)
    let mut mono_viol = 0usize;
    for _ in 0..50 {
        let mut a = vec![vec![0.0; n]; n];
        let mut b = vec![vec![0.0; n]; n];
        for i in 0..n {
            for j in i..n {
                let av = 2.0 * next_f64();
                a[i][j] = av; a[j][i] = av;
            }
            for j in 0..n {
                b[i][j] = 0.5 * next_f64();
            }
        }
        let mut ap = a.clone();
        for i in 0..n {
            for j in 0..n {
                let mut s = 0.0;
                for t in 0..n { s += b[t][i] * b[t][j]; }
                ap[i][j] += s;
            }
        }
        let ea = jacobi_sym_eig(a);
        let eap = jacobi_sym_eig(ap);
        for k in 0..n {
            if eap[k] + 1e-11 < ea[k] {
                mono_viol += 1;
            }
        }
    }
    println!(
        "[1] Weyl Perturbation & Monotonicity (6x6): pert_viol={}/600 (max |dlam|/||E||_2={:.6} <= 1) | mono_viol={}/300",
        weyl_viol, max_ratio, mono_viol
    );
    assert_eq!(weyl_viol, 0);
    assert!(max_ratio <= 1.0 + 1e-10);
    assert_eq!(mono_viol, 0);

    // 3. Honest Failure-Wall Control: Non-normal 8x8 Jordan nilpotent block J_8 + eps * e_8 e_1^T (eps = 1e-8)
    //    Characteristic polynomial: lambda^8 - eps = 0 => exact eigenvalues lambda_k = eps^{1/8} e^{2pi i k/8}!
    //    ||E||_2 = 1e-8, YET spectral shift |lambda - 0| = (1e-8)^{1/8} = 0.1 = 10,000,000x ||E||_2!
    let eps = 1e-8f64;
    let lam_shift = eps.powf(1.0 / 8.0); // 0.1 exact!
    let amplification = lam_shift / eps; // 1e7 exact!
    // Verify eigenvector directly: v_k = lam^k satisfies (J_8 + E) v = lam * v!
    let mut max_eig_res = 0.0f64;
    for r in 0..8usize {
        let lhs = if r < 7 { lam_shift.powi((r + 1) as i32) } else { eps * 1.0 };
        let rhs = lam_shift * lam_shift.powi(r as i32);
        let err = (lhs - rhs).abs();
        if err > max_eig_res { max_eig_res = err; }
    }
    println!(
        "[2] Failure-Wall (Non-Normal 8x8 Jordan J_8 + 1e-8 corner): ||E||_2={:.1e} -> |dlam|={:.6} ({:.0}x Weyl violation!, eig_res={:.3e})",
        eps, lam_shift, amplification, max_eig_res
    );
    assert!((lam_shift - 0.1).abs() < 1e-15);
    assert!((amplification - 1e7).abs() < 1e-5);
    assert!(max_eig_res < 1e-15);

    println!("STATUS: PASS (Weyl Hermitian Perturbation, Monotonicity & Non-Normal Wall verified)");
}
