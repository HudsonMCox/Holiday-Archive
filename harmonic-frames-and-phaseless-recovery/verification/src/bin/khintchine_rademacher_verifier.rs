// Pure-Rust exact numerical oracle for Khintchine's Inequality on Rademacher Sums {-1, +1}^8,
// Exact Haagerup Constants A_1 = 1/sqrt(2), B_4 = 3^{1/4}, and L^inf Non-Equivalence Wall.
// Zero external crates, compiled with rustc -O.

fn eval_rademacher(a: &[f64; 8]) -> (f64, f64, f64, f64, f64) {
    let mut e1 = 0.0_f64;
    let mut e2 = 0.0_f64;
    let mut e4 = 0.0_f64;
    let mut linf = 0.0_f64;
    for mask in 0..256u32 {
        let mut s = 0.0_f64;
        for i in 0..8 {
            let eps = if ((mask >> i) & 1) == 0 { 1.0 } else { -1.0 };
            s += a[i] * eps;
        }
        let ab = s.abs();
        e1 += ab;
        e2 += s * s;
        e4 += s.powi(4);
        if ab > linf { linf = ab; }
    }
    let n = 256.0_f64;
    let l1 = e1 / n;
    let l2 = (e2 / n).sqrt();
    let l4 = (e4 / n).powf(0.25);
    let a2: f64 = a.iter().map(|&x| x * x).sum::<f64>().sqrt();
    let a4: f64 = a.iter().map(|&x| x.powi(4)).sum::<f64>();
    let exact_e4 = 3.0 * a2.powi(4) - 2.0 * a4;
    let e4_err = ((e4 / n) - exact_e4).abs();
    (l1 / l2, l4 / l2, linf / l2, (l2 - a2).abs(), e4_err)
}

fn main() {
    // 1. Exact Haagerup A_1 = 1/sqrt(2) Saturation on 2-term Equal Weights a = (1, 1, 0, ..., 0):
    let a_sat = [1.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0];
    let (r1_sat, r4_sat, _, l2_err_sat, e4_err_sat) = eval_rademacher(&a_sat);
    let a1_exact = (0.5_f64).sqrt(); // 1/sqrt(2) = 0.707106781
    let a1_sat_err = (r1_sat - a1_exact).abs();

    // 2. Diverse 8-coord Weight Vectors Checking A_1 <= ||S||_1/||a||_2 <= 1 <= ||S||_4/||a||_2 <= 3^{1/4}!
    let b4_exact = (3.0_f64).powf(0.25); // 1.316074013
    let vecs: [[f64; 8]; 4] = [
        [1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0],
        [3.0, 2.0, 1.0, 1.0, 0.5, 0.5, 0.25, 0.25],
        [1.0, 2.0, 3.0, 4.0, 1.0, 2.0, 3.0, 4.0],
        [5.0, 1.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0],
    ];
    let mut viols = 0usize;
    let mut max_e4_err = e4_err_sat;
    let mut max_l2_err = l2_err_sat;
    let mut max_r4 = r4_sat;
    let mut wall_linf_ratio = 0.0_f64;
    for (idx, v) in vecs.iter().enumerate() {
        let (r1, r4, rinf, l2e, e4e) = eval_rademacher(v);
        max_l2_err = max_l2_err.max(l2e);
        max_e4_err = max_e4_err.max(e4e);
        if r4 > max_r4 { max_r4 = r4; }
        if r1 < a1_exact - 1e-14 || r1 > 1.0 + 1e-14 || r4 < 1.0 - 1e-14 || r4 > b4_exact + 1e-14 {
            viols += 1;
        }
        if idx == 0 { wall_linf_ratio = rinf; } // uniform ones => ||S||_inf / ||a||_2 = 8 / sqrt(8) = sqrt(8) = 2.8284!
    }

    // 3. HONEST FAILURE WALL: L^inf Breaks Universal Khintchine Equivalence!
    //    For a = (1, ..., 1) in R^8, ||S||_inf / ||a||_2 = sqrt(8) = 2.828427 (> 2.14x larger than B_4,
    //    and diverges as sqrt(n) -> +inf with dimension n!)
    let wall_err = (wall_linf_ratio - (8.0_f64).sqrt()).abs();

    println!("=== KHINTCHINE RADEMACHER MOMENT EQUIVALENCE & L-INF WALL ORACLE ===");
    println!("Haagerup A_1 saturation(1,1,0..): ||S||_1/||a||_2={:.12} vs 1/sqrt(2) (err={:.3e})", r1_sat, a1_sat_err);
    println!("4 weight vectors: viols={}/4, max_r4={:.9} <= 3^(1/4)={:.9}, L2_err={:.3e}, E4_err={:.3e}",
             viols, max_r4, b4_exact, max_l2_err, max_e4_err);
    println!("wall_linf_non_equiv(n=8 ones): ||S||_inf/||a||_2={:.9} (exact sqrt(8), err={:.3e}, diverges O(sqrt n)!)",
             wall_linf_ratio, wall_err);

    assert!(a1_sat_err < 1.0e-15);
    assert_eq!(viols, 0);
    assert!(max_l2_err < 1.0e-14 && max_e4_err < 1.0e-11);
    assert!(wall_err < 1.0e-14 && wall_linf_ratio > 2.82);
    println!("ALL KHINTCHINE RADEMACHER & L-INF WALL CHECKS PASSED");
}
