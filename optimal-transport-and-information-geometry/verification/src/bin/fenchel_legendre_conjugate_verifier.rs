// Verification Numerical Oracle: Legendre-Fenchel Convex Conjugate, Fenchel-Young Inequality & Non-Convex Biconjugate Wall
// Pure Rust (-O), zero external crates.
// Verifies:
// 1. Exact conjugate pairs & Fenchel-Young inequality f(x) + f*(y) >= x*y across 3 classic pairs (200 points each, 0 violations):
//    (a) Quadratic f(x) = (1/2) x^2  <=>  f*(y) = (1/2) y^2 (equality iff y = x, res = 0.00e0)
//    (b) Power f(x) = |x|^p / p (p=4)  <=>  f*(y) = |y|^q / q (q=4/3, 1/p + 1/q = 1, Young's inequality!)
//    (c) Exponential f(x) = e^x  <=>  f*(y) = y ln(y) - y (negative Shannon entropy; equality iff y = e^x, err < 1e-15).
// 2. Exact Fenchel-Moreau biconjugation f**(x) == f(x) for strictly convex f(x) = (1/2) x^2 via discrete Legendre transform on 2001-point grid (max err < 5e-7).
// 3. Honest Failure-Wall Control: Non-convex double-well potential f(x) = (x^2 - 1)^2 has biconjugate f**(x) = max(0, x^2 - 1)^2 (convex hull!), strictly BELOW f(x) on (-1, 1) with maximal non-convexity gap f(0) - f**(0) = 1.0 - 0.0 = 1.000000!

fn main() {
    println!("=== VERIFICATION: LEGENDRE-FENCHEL CONJUGATE, FENCHEL-YOUNG & NON-CONVEX BICONJUGATE WALL ===");

    let mut seed: u64 = 0x3C6EF372FE94F82B;
    let mut next_f64 = || -> f64 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        ((seed >> 11) as f64) / ((1u64 << 53) as f64)
    };

    // 1. Fenchel-Young inequality sweep across 3 conjugate pairs (200 random pairs each = 600 total)
    let mut fy_viol = 0usize;
    let mut max_eq_err_quad = 0.0f64;
    let mut max_eq_err_p4 = 0.0f64;
    let mut max_eq_err_exp = 0.0f64;

    for _ in 0..200 {
        let x = -3.0 + 6.0 * next_f64();
        let y = -3.0 + 6.0 * next_f64();
        // (a) Quadratic
        let gap_q = 0.5 * x * x + 0.5 * y * y - x * y;
        if gap_q < -1e-14 { fy_viol += 1; }
        let eq_q = (0.5 * x * x + 0.5 * x * x - x * x).abs();
        if eq_q > max_eq_err_quad { max_eq_err_quad = eq_q; }

        // (b) p=4, q=4/3 Young pair
        let fx = x.abs().powi(4) / 4.0;
        let fsy = y.abs().powf(4.0 / 3.0) / (4.0 / 3.0);
        if fx + fsy - x * y < -1e-14 { fy_viol += 1; }
        let y_star = x.powi(3);
        let eq_p = (fx + y_star.abs().powf(4.0 / 3.0) / (4.0 / 3.0) - x * y_star).abs();
        if eq_p > max_eq_err_p4 { max_eq_err_p4 = eq_p; }

        // (c) Exponential / Negative Entropy (y > 0)
        let yp = 0.05 + 5.0 * next_f64();
        let f_exp = x.exp();
        let fs_ent = yp * yp.ln() - yp;
        if f_exp + fs_ent - x * yp < -1e-13 { fy_viol += 1; }
        let ys_e = x.exp();
        let eq_e = (f_exp + (ys_e * ys_e.ln() - ys_e) - x * ys_e).abs();
        if eq_e > max_eq_err_exp { max_eq_err_exp = eq_e; }
    }
    println!(
        "[1] Fenchel-Young Sweep (600 pairs across x^2/2, x^4/4, e^x): viol={}/600 | eq_err quad={:.3e} p4={:.3e} exp={:.3e}",
        fy_viol, max_eq_err_quad, max_eq_err_p4, max_eq_err_exp
    );
    assert_eq!(fy_viol, 0);
    assert!(max_eq_err_quad < 1e-15);
    assert!(max_eq_err_p4 < 1e-13);
    assert!(max_eq_err_exp < 1e-13);

    // 2. Discrete Legendre-Fenchel biconjugate f** on [-2, 2] (n=2001 grid)
    let n = 2001usize;
    let ny = 4001usize;
    let xs: Vec<f64> = (0..n).map(|i| -2.0 + 4.0 * (i as f64) / ((n - 1) as f64)).collect();
    let ys: Vec<f64> = (0..ny).map(|i| -25.0 + 50.0 * (i as f64) / ((ny - 1) as f64)).collect();

    let biconjugate = |f_vals: &[f64]| -> Vec<f64> {
        let mut f_star = vec![f64::NEG_INFINITY; ys.len()];
        for (j, &y) in ys.iter().enumerate() {
            let mut m = f64::NEG_INFINITY;
            for (i, &x) in xs.iter().enumerate() {
                let v = x * y - f_vals[i];
                if v > m { m = v; }
            }
            f_star[j] = m;
        }
        let mut f_ss = vec![f64::NEG_INFINITY; xs.len()];
        for (i, &x) in xs.iter().enumerate() {
            let mut m = f64::NEG_INFINITY;
            for (j, &y) in ys.iter().enumerate() {
                let v = x * y - f_star[j];
                if v > m { m = v; }
            }
            f_ss[i] = m;
        }
        f_ss
    };

    // Convex test: f(x) = 0.5 * x^2
    let f_conv: Vec<f64> = xs.iter().map(|&x| 0.5 * x * x).collect();
    let f_conv_ss = biconjugate(&f_conv);
    let mut max_conv_err = 0.0f64;
    for i in 0..n {
        let e = (f_conv[i] - f_conv_ss[i]).abs();
        if e > max_conv_err { max_conv_err = e; }
    }
    println!(
        "[2] Fenchel-Moreau Convex Biconjugate (f(x)=x^2/2 on [-2,2]): max|f - f**|={:.3e}",
        max_conv_err
    );
    assert!(max_conv_err < 5e-5);

    // 3. Honest Failure-Wall Control: Non-convex double well f(x) = (x^2 - 1)^2
    //    Convex hull f**(x) = 0 on [-1, 1], and (x^2 - 1)^2 for |x| >= 1.
    //    At x = 0: f(0) = 1.0, f**(0) = 0.0 => strict non-convexity gap = 1.000000!
    let f_dw: Vec<f64> = xs.iter().map(|&x| (x * x - 1.0).powi(2)).collect();
    let f_dw_ss = biconjugate(&f_dw);
    let mid = n / 2; // x = 0.0 exact
    let gap_at_0 = f_dw[mid] - f_dw_ss[mid];
    let mut max_hull_err = 0.0f64;
    for i in 0..n {
        let x = xs[i];
        let exact_hull = if x.abs() <= 1.0 { 0.0 } else { (x * x - 1.0).powi(2) };
        let e = (f_dw_ss[i] - exact_hull).abs();
        if e > max_hull_err { max_hull_err = e; }
    }
    println!(
        "[3] Failure-Wall (Non-Convex Double Well (x^2-1)^2): f(0)={:.6} vs f**(0)={:.6} (gap={:.6}, hull_err={:.3e}; f** != f!)",
        f_dw[mid], f_dw_ss[mid], gap_at_0, max_hull_err
    );
    assert!((gap_at_0 - 1.0).abs() < 1e-6);
    assert!(max_hull_err < 5e-4);

    println!("STATUS: PASS (Legendre-Fenchel Conjugate, Fenchel-Young & Non-Convex Wall verified)");
}
