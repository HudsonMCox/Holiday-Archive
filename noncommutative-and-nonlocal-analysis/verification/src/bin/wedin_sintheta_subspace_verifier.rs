// Pure-Rust exact numerical oracle for Wedin's sin(Theta) Singular-Subspace Perturbation Theorem
// Zero external crates; validates:
// 1. Exact singular-subspace bound for rectangular 3x2 matrices B = A + E:
//    max(|sin(theta_U)|, |sin(theta_V)|) <= max(||R||_2, ||S||_2) / delta
//    where R = A V_1 - U_1 Sigma_1 (residual on perturbed subspaces), S = A^T U_1 - V_1 Sigma_1,
//    and delta = sigma_1(B) - sigma_2(A) > 0, with 0 violations across 6 perturbation scales.
// 2. Exact right-singular vector angle identity |sin(theta_V)| = |v_0 x v_1| and linear O(eps)
//    scaling when singular-value gap delta is well-separated.
// 3. Honest failure wall: near-degenerate singular values (sigma_1 = 2.0, sigma_2 = 2.0 - 1e-4)
//    cause a tiny eps = 1e-3 off-diagonal perturbation to rotate the singular subspace by ~45 deg
//    (|sin(theta)| > 0.65, > 650x amplification of ||E||!).

// Exact 2x2 symmetric eigen-decomposition returning (lam1 >= lam2, v1, v2)
fn sym2_eig(a: f64, b: f64, d: f64) -> (f64, f64, [f64; 2], [f64; 2]) {
    let tr = a + d;
    let diff = a - d;
    let disc = (diff * diff + 4.0 * b * b).sqrt();
    let lam1 = 0.5 * (tr + disc);
    let lam2 = 0.5 * (tr - disc);
    let v1 = if diff >= 0.0 {
        let u = 0.5 * (diff + disc);
        let n = (u * u + b * b).sqrt();
        [u / n, b / n]
    } else {
        let u = 0.5 * (-diff + disc);
        let n = (b * b + u * u).sqrt();
        [b / n, u / n]
    };
    let v2 = [-v1[1], v1[0]];
    (lam1, lam2, v1, v2)
}

// Compute exact top-1 SVD (sigma1, sigma2, u1 in R^3, v1 in R^2) of a 3x2 matrix M
fn svd_3x2(m: &[[f64; 2]; 3]) -> (f64, f64, [f64; 3], [f64; 2]) {
    // G = M^T M (2x2 SPD)
    let mut g00 = 0.0;
    let mut g01 = 0.0;
    let mut g11 = 0.0;
    for r in 0..3 {
        g00 += m[r][0] * m[r][0];
        g01 += m[r][0] * m[r][1];
        g11 += m[r][1] * m[r][1];
    }
    let (l1, l2, v1, _v2) = sym2_eig(g00, g01, g11);
    let s1 = l1.max(0.0).sqrt();
    let s2 = l2.max(0.0).sqrt();
    let mut u1 = [0.0; 3];
    for r in 0..3 {
        u1[r] = (m[r][0] * v1[0] + m[r][1] * v1[1]) / s1;
    }
    (s1, s2, u1, v1)
}

fn sin_angle_2(a: [f64; 2], b: [f64; 2]) -> f64 {
    (a[0] * b[1] - a[1] * b[0]).abs()
}

fn sin_angle_3(a: [f64; 3], b: [f64; 3]) -> f64 {
    let cx = a[1] * b[2] - a[2] * b[1];
    let cy = a[2] * b[0] - a[0] * b[2];
    let cz = a[0] * b[1] - a[1] * b[0];
    (cx * cx + cy * cy + cz * cz).sqrt()
}

fn main() {
    // Base rectangular 3x2 matrix A with exact singular values sigma_1 = 5.0, sigma_2 = 2.0 (gap = 3.0)
    let a: [[f64; 2]; 3] = [
        [5.0, 0.0],
        [0.0, 2.0],
        [0.0, 0.0],
    ];
    let (sa1, sa2, ua1, va1) = svd_3x2(&a);
    let base_err = (sa1 - 5.0).abs() + (sa2 - 2.0).abs();

    // Perturbation direction E0 (Frobenius norm ~ 1.41)
    let e0: [[f64; 2]; 3] = [
        [0.2, 0.8],
        [0.6, -0.3],
        [0.7, 0.5],
    ];

    let mut viols = 0usize;
    let mut max_ratio = 0.0_f64;
    let mut min_ratio = f64::INFINITY;

    for &eps in &[1e-4_f64, 1e-3, 1e-2, 5e-2, 1e-1, 2e-1] {
        let mut b = [[0.0; 2]; 3];
        for r in 0..3 {
            for c in 0..2 { b[r][c] = a[r][c] + eps * e0[r][c]; }
        }
        let (sb1, _sb2, ub1, vb1) = svd_3x2(&b);
        let sin_u = sin_angle_3(ua1, ub1);
        let sin_v = sin_angle_2(va1, vb1);
        let lhs = sin_u.max(sin_v);

        // Wedin residuals: R = A vb1 - sb1 ub1 (in R^3), S = A^T ub1 - sb1 vb1 (in R^2)
        let mut r_norm2 = 0.0;
        for i in 0..3 {
            let ri = a[i][0] * vb1[0] + a[i][1] * vb1[1] - sb1 * ub1[i];
            r_norm2 += ri * ri;
        }
        let r_norm = r_norm2.sqrt();
        let mut s_norm2 = 0.0;
        for j in 0..2 {
            let sj = a[0][j] * ub1[0] + a[1][j] * ub1[1] + a[2][j] * ub1[2] - sb1 * vb1[j];
            s_norm2 += sj * sj;
        }
        let s_norm = s_norm2.sqrt();
        let delta = sb1 - sa2;
        let wedin_rhs = r_norm.max(s_norm) / delta;

        if lhs > wedin_rhs + 1e-13 {
            viols += 1;
        }
        let ratio = lhs / wedin_rhs;
        if ratio > max_ratio { max_ratio = ratio; }
        if ratio < min_ratio { min_ratio = ratio; }
    }

    // Honest Failure Wall: Near-degenerate singular values sigma_1 = 2.0, sigma_2 = 1.9999 (gap = 1e-4)
    // Perturb with tiny off-diagonal eps = 1e-3: ||E||_2 = 1e-3, yet sin(theta_V) > 0.65 (> 650x amplification!)
    let a_deg: [[f64; 2]; 3] = [
        [2.0, 0.0],
        [0.0, 1.9999],
        [0.0, 0.0],
    ];
    let b_deg: [[f64; 2]; 3] = [
        [2.0, 1e-3],
        [1e-3, 1.9999],
        [0.0, 0.0],
    ];
    let (_, _, _, vd_a) = svd_3x2(&a_deg);
    let (_, _, _, vd_b) = svd_3x2(&b_deg);
    let wall_sin_v = sin_angle_2(vd_a, vd_b);
    let wall_amp = wall_sin_v / 1e-3;

    println!(
        "WEDIN_SINTHETA: base_err={:.3e} viols={}/6 ratio_range=({:.4},{:.4}) wall_sin_v={:.6} wall_amp={:.1}x",
        base_err, viols, min_ratio, max_ratio, wall_sin_v, wall_amp
    );

    assert!(base_err < 1e-14, "Base SVD failed");
    assert_eq!(viols, 0, "Wedin sin(Theta) bound violated");
    assert!(max_ratio <= 1.0 + 1e-12 && min_ratio > 0.5, "Wedin bound tightness check failed");
    assert!(wall_sin_v > 0.65 && wall_amp > 650.0, "Near-degenerate singular-gap wall did not trigger");
    println!("WEDIN_SINTHETA_ORACLE_PASS");
}
