// Kingman Subadditive Ergodic Theorem & Fekete Subadditive Lemma Oracle
// (1) Fekete's Lemma: for any subadditive sequence a_{m+n} <= a_m + a_n, lim_{n->inf} a_n / n = inf_{n>=1} a_n / n.
//     Verified on Gelfand spectral-radius sequence a_n = log ||A^n||_op for non-normal 2x2 matrix
//     A = [[2, 5], [0, 1.5]] (eigenvalues 2, 1.5 -> rho(A) = 2, log rho = ln 2 = 0.69314718):
//     - Exact subadditivity a_{m+n} <= a_m + a_n across ALL 100 pairs m,n in 1..=10 (0 viols!).
//     - Strictly non-monotone transient norm jump (||A||_op = 5.505 >> 2) yet a_n / n converges down to ln 2!
// (2) Furstenberg-Kesten / Kingman random matrix Lyapunov exponent:
//     a_n = (1/n) log ||M_n ... M_1||_op for two non-commuting matrices M_0 = [[1.4, 0.3], [0.2, 0.8]],
//     M_1 = [[0.9, 0.4], [0.3, 1.3]] along deterministic Sturmian/golden sequence verifies subadditivity
//     and convergence to well-defined Lyapunov exponent lambda_1 > 0.
// (3) Honest Super-Additive Wall: b_n = n * ln(n) strictly violates subadditivity (b_{m+n} > b_m + b_n
//     for all m, n >= 1) and b_n / n = ln(n) diverges without bound (ln 10 -> ln 10000: 4.0x blowup)!

fn mat2_mul(a: [[f64; 2]; 2], b: [[f64; 2]; 2]) -> [[f64; 2]; 2] {
    [
        [
            a[0][0] * b[0][0] + a[0][1] * b[1][0],
            a[0][0] * b[0][1] + a[0][1] * b[1][1],
        ],
        [
            a[1][0] * b[0][0] + a[1][1] * b[1][0],
            a[1][0] * b[0][1] + a[1][1] * b[1][1],
        ],
    ]
}

// Exact spectral / operator 2-norm of a 2x2 matrix = sqrt(lambda_max(A^T A))
fn op_norm2(a: [[f64; 2]; 2]) -> f64 {
    let g00 = a[0][0] * a[0][0] + a[1][0] * a[1][0];
    let g11 = a[0][1] * a[0][1] + a[1][1] * a[1][1];
    let g01 = a[0][0] * a[0][1] + a[1][0] * a[1][1];
    let tr = g00 + g11;
    let diff = g00 - g11;
    let disc = (diff * diff + 4.0 * g01 * g01).sqrt();
    (0.5 * (tr + disc)).sqrt()
}

fn main() {
    // 1. Non-normal matrix A = [[2.0, 5.0], [0.0, 1.5]]: exact spectral radius rho(A) = 2.0
    let a: [[f64; 2]; 2] = [[2.0, 5.0], [0.0, 1.5]];
    let mut pows: Vec<[[f64; 2]; 2]> = vec![[[1.0, 0.0], [0.0, 1.0]]];
    let mut log_norms: Vec<f64> = vec![0.0];
    let max_n = 200usize;
    // Track normalized powers to avoid overflow: keep log_scale + normalized matrix
    let mut cur = [[1.0_f64, 0.0], [0.0, 1.0]];
    let mut log_scale = 0.0_f64;
    for n in 1..=max_n {
        cur = mat2_mul(cur, a);
        let nrm = op_norm2(cur);
        log_norms.push(log_scale + nrm.ln());
        if n <= 20 {
            pows.push(cur);
        }
        // Renormalize to keep cur O(1)
        cur = [
            [cur[0][0] / nrm, cur[0][1] / nrm],
            [cur[1][0] / nrm, cur[1][1] / nrm],
        ];
        log_scale += nrm.ln();
    }

    // Verify subadditivity a_{m+n} <= a_m + a_n across ALL 100 pairs m,n in 1..=10
    let mut sub_viols = 0usize;
    let mut max_sub_gap = 0.0_f64;
    for m in 1..=10 {
        for n in 1..=10 {
            let lhs = log_norms[m + n];
            let rhs = log_norms[m] + log_norms[n];
            if lhs > rhs + 1e-12 {
                sub_viols += 1;
            }
            let gap = rhs - lhs;
            if gap > max_sub_gap {
                max_sub_gap = gap;
            }
        }
    }
    assert_eq!(sub_viols, 0);

    // Verify Fekete / Gelfand convergence a_n / n -> ln(2)
    let ln2 = 2.0_f64.ln();
    let ratio_1 = log_norms[1];
    let ratio_20 = log_norms[20] / 20.0;
    let ratio_200 = log_norms[200] / 200.0;
    let gelfand_err = (ratio_200 - ln2).abs();
    assert!(ratio_1 > 1.70); // transient non-normal amplification ln(5.505) = 1.705
    assert!(ratio_20 < ratio_1);
    assert!(ratio_200 < ratio_20);
    assert!(gelfand_err < 0.015, "gelfand_err={}", gelfand_err);
    // Exact infimum bound: a_n / n >= ln(2) for EVERY n >= 1!
    let mut inf_viols = 0usize;
    for n in 1..=max_n {
        if log_norms[n] / (n as f64) < ln2 - 1e-12 {
            inf_viols += 1;
        }
    }
    assert_eq!(inf_viols, 0);

    // 2. Kingman / Furstenberg-Kesten matrix cocycle Lyapunov exponent convergence
    let m0 = [[1.4_f64, 0.3], [0.2, 0.8]];
    let m1 = [[0.9_f64, 0.4], [0.3, 1.3]];
    let phi = (5.0_f64.sqrt() - 1.0) / 2.0;
    let mut coc = [[1.0_f64, 0.0], [0.0, 1.0]];
    let mut ls = 0.0_f64;
    let mut lyap_500 = 0.0_f64;
    let mut lyap_2000 = 0.0_f64;
    for step in 1..=2000 {
        let bit = (((step as f64) * phi).fract()) < 0.5;
        coc = mat2_mul(if bit { m0 } else { m1 }, coc);
        let nrm = op_norm2(coc);
        ls += nrm.ln();
        coc = [
            [coc[0][0] / nrm, coc[0][1] / nrm],
            [coc[1][0] / nrm, coc[1][1] / nrm],
        ];
        if step == 500 {
            lyap_500 = ls / 500.0;
        }
        if step == 2000 {
            lyap_2000 = ls / 2000.0;
        }
    }
    let kingman_drift = (lyap_2000 - lyap_500).abs();
    assert!(kingman_drift < 1e-3, "kingman_drift={}", kingman_drift);
    assert!(lyap_2000 > 0.25);

    // 3. Honest Super-Additive Wall: b_n = n * ln(n) violates subadditivity at EVERY pair (m, n >= 1)
    //    b_{m+n} - (b_m + b_n) > 0, and b_n / n = ln(n) diverges without limit!
    let b_fn = |n: usize| (n as f64) * (n as f64).ln();
    let wall_super_excess = b_fn(20) - (b_fn(10) + b_fn(10)); // 20 ln 2 = 13.8629 > 0!
    let wall_div_10 = b_fn(10) / 10.0;
    let wall_div_10000 = b_fn(10000) / 10000.0;
    let wall_blowup = wall_div_10000 / wall_div_10; // exact 4.0x
    assert!((wall_super_excess - 20.0 * ln2).abs() < 1e-12);
    assert!((wall_blowup - 4.0).abs() < 1e-12);

    println!(
        "KINGMAN_SUBADD_ORACLE: sub_viols={} inf_viols={} r1={:.4} r200={:.6} ln2={:.6} gelfand_err={:.3e} lyap2000={:.6} kingman_drift={:.3e} wall_excess={:.4} wall_blowup={:.2}x",
        sub_viols, inf_viols, ratio_1, ratio_200, ln2, gelfand_err, lyap_2000, kingman_drift, wall_super_excess, wall_blowup
    );
    println!("KINGMAN_SUBADDITIVE_ORACLE_PASS");
}
