// Pure-Rust exact numerical oracle for Wave-18 Batch 1 Suite 1:
// Oseledets Multiplicative Ergodic Theorem & Benettin QR Lyapunov Exponents
// Zero external crates; deterministic IEEE-754 f64 arithmetic.

fn qr2(a: [[f64; 2]; 2]) -> ([[f64; 2]; 2], [[f64; 2]; 2]) {
    let r00 = (a[0][0] * a[0][0] + a[1][0] * a[1][0]).sqrt();
    let q00 = a[0][0] / r00;
    let q10 = a[1][0] / r00;
    let r01 = q00 * a[0][1] + q10 * a[1][1];
    let v0 = a[0][1] - r01 * q00;
    let v1 = a[1][1] - r01 * q10;
    let r11 = (v0 * v0 + v1 * v1).sqrt();
    let q01 = v0 / r11;
    let q11 = v1 / r11;
    ([[q00, q01], [q10, q11]], [[r00, r01], [0.0, r11]])
}

fn matmul2(a: [[f64; 2]; 2], b: [[f64; 2]; 2]) -> [[f64; 2]; 2] {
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

fn main() {
    // 1. Arnold Cat Map: J = [[2, 1], [1, 1]], det(J) = 1
    // Exact Lyapunov exponents: lambda_1 = ln((3 + sqrt(5))/2) = 2 ln(phi), lambda_2 = -lambda_1
    let j_cat = [[2.0_f64, 1.0], [1.0, 1.0]];
    let exact_lam1 = ((3.0_f64 + 5.0_f64.sqrt()) / 2.0).ln();
    let exact_lam2 = -exact_lam1;
    let steps_cat = 2000_usize;
    let mut q = [[1.0_f64, 0.0], [0.0, 1.0]];
    let mut sum_l1 = 0.0_f64;
    let mut sum_l2 = 0.0_f64;
    for _ in 0..steps_cat {
        let jq = matmul2(j_cat, q);
        let (qn, r) = qr2(jq);
        sum_l1 += r[0][0].abs().ln();
        sum_l2 += r[1][1].abs().ln();
        q = qn;
    }
    let cat_lam1 = sum_l1 / (steps_cat as f64);
    let cat_lam2 = sum_l2 / (steps_cat as f64);
    let cat_sum_err = (cat_lam1 + cat_lam2).abs();
    let cat_l1_err = (cat_lam1 - exact_lam1).abs();
    let cat_l2_err = (cat_lam2 - exact_lam2).abs();

    // 2. Henon Map: x_{n+1} = 1 - a x_n^2 + y_n, y_{n+1} = b x_n (a = 1.4, b = 0.3)
    // Constant Jacobian determinant det(J) = -b = -0.3 => lambda_1 + lambda_2 = ln(0.3)
    let a_h = 1.4_f64;
    let b_h = 0.3_f64;
    let mut x = 0.1_f64;
    let mut y = 0.1_f64;
    // Burn-in onto strange attractor
    for _ in 0..2000 {
        let xn = 1.0 - a_h * x * x + y;
        let yn = b_h * x;
        x = xn;
        y = yn;
    }
    let steps_henon = 20000_usize;
    let mut qh = [[1.0_f64, 0.0], [0.0, 1.0]];
    let mut hl1 = 0.0_f64;
    let mut hl2 = 0.0_f64;
    for _ in 0..steps_henon {
        let jh = [[-2.0 * a_h * x, 1.0], [b_h, 0.0]];
        let (qn, r) = qr2(matmul2(jh, qh));
        hl1 += r[0][0].abs().ln();
        hl2 += r[1][1].abs().ln();
        qh = qn;
        let xn = 1.0 - a_h * x * x + y;
        let yn = b_h * x;
        x = xn;
        y = yn;
    }
    let henon_l1 = hl1 / (steps_henon as f64);
    let henon_l2 = hl2 / (steps_henon as f64);
    let exact_henon_sum = b_h.ln();
    let henon_sum_err = (henon_l1 + henon_l2 - exact_henon_sum).abs();
    let kaplan_yorke_dim = 1.0 + henon_l1 / henon_l2.abs();

    // 3. Honest Failure Wall: Naive un-reorthonormalized Jacobian product J^N on Arnold Cat Map
    // By N = 40, col0 and col1 align to within machine epsilon; det(J^40) loses all accuracy
    // and singular value sigma_2 collapses in f64 (cond ~ e^{80 * 0.9624} ~ 2.6e33 >> 1e16).
    let mut p = [[1.0_f64, 0.0], [0.0, 1.0]];
    for _ in 0..40 {
        p = matmul2(j_cat, p);
    }
    let col0_norm = (p[0][0] * p[0][0] + p[1][0] * p[1][0]).sqrt();
    let col1_norm = (p[0][1] * p[0][1] + p[1][1] * p[1][1]).sqrt();
    let cos_angle = (p[0][0] * p[0][1] + p[1][0] * p[1][1]) / (col0_norm * col1_norm);
    let alignment_gap = (1.0 - cos_angle.abs()).abs();
    let naive_det = p[0][0] * p[1][1] - p[0][1] * p[1][0];
    let naive_det_err = (naive_det - 1.0).abs();

    println!("exact_cat_lam1      = {:.12}", exact_lam1);
    println!("cat_lam1            = {:.12} (err = {:.3e})", cat_lam1, cat_l1_err);
    println!("cat_lam2            = {:.12} (err = {:.3e})", cat_lam2, cat_l2_err);
    println!("cat_sum_err         = {:.3e}", cat_sum_err);
    println!("henon_lam1          = {:.9}", henon_l1);
    println!("henon_lam2          = {:.9}", henon_l2);
    println!("exact_henon_sum     = {:.12}", exact_henon_sum);
    println!("henon_sum_err       = {:.3e}", henon_sum_err);
    println!("kaplan_yorke_dim    = {:.9}", kaplan_yorke_dim);
    println!("wall_col0_norm_n40  = {:.6e}", col0_norm);
    println!("wall_align_gap_n40  = {:.3e}", alignment_gap);
    println!("wall_naive_det_n40  = {:.6e} (err = {:.6e})", naive_det, naive_det_err);

    assert!(cat_sum_err < 1e-14, "Cat map area-preservation failed");
    assert!(cat_l1_err < 1e-3, "Cat map lambda_1 mismatch");
    assert!(cat_l2_err < 1e-3, "Cat map lambda_2 mismatch");
    assert!(henon_sum_err < 1e-14, "Henon Jacobian sum law failed");
    assert!(henon_l1 > 0.40 && henon_l1 < 0.44, "Henon chaos lambda_1 out of range");
    assert!(kaplan_yorke_dim > 1.24 && kaplan_yorke_dim < 1.28, "Kaplan-Yorke dim out of range");
    assert!(alignment_gap < 1e-15, "Wall: naive columns should collapse to collinearity");
    assert!(naive_det_err >= 0.99, "Wall: naive determinant should suffer catastrophic cancellation to 0");
    println!("PASS: lyapunov_oseledets_benettin_oracle");
}
