// Pure-Rust exact numerical oracle for Wave-15 Batch 2 (Suite 167):
// Holder & Minkowski L^p Inequalities, Saturation Duality & Quasi-Norm L^{1/2} Triangle-Violation Wall
// Zero external crates; compiles with `rustc -O`.

fn lp_norm(v: &[f64], p: f64) -> f64 {
    v.iter().map(|&x| x.abs().powf(p)).sum::<f64>().powf(1.0 / p)
}

fn main() {
    let x = [1.2_f64, -2.5, 0.7, 3.1, -1.8, 0.4];
    let y = [-0.9_f64, 1.4, 2.2, -0.6, 2.7, -1.5];

    // 1. Verify Holder's inequality |<x, y>| <= ||x||_p * ||y||_q across conjugate exponents (p, q)
    let pairs = [(1.5_f64, 3.0_f64), (2.0, 2.0), (3.0, 1.5), (4.0, 4.0 / 3.0), (5.0, 1.25)];
    let ip: f64 = x.iter().zip(y.iter()).map(|(a, b)| a * b).sum::<f64>().abs();
    let mut holder_viol = 0usize;
    let mut max_holder_ratio = 0.0_f64;
    for &(p, q) in &pairs {
        let bound = lp_norm(&x, p) * lp_norm(&y, q);
        if ip > bound + 1e-14 {
            holder_viol += 1;
        }
        max_holder_ratio = max_holder_ratio.max(ip / bound);
    }

    // 2. Exact Holder saturation for p = 3, q = 3/2: y_sat_i = sign(x_i) * |x_i|^{p-1} = sign(x_i) * |x_i|^2
    let y_sat: Vec<f64> = x.iter().map(|&xi| xi.signum() * xi.abs().powi(2)).collect();
    let sat_ip: f64 = x.iter().zip(y_sat.iter()).map(|(a, b)| a * b).sum::<f64>().abs();
    let sat_bound = lp_norm(&x, 3.0) * lp_norm(&y_sat, 1.5);
    let sat_err = (sat_ip - sat_bound).abs();

    // 3. Verify Minkowski triangle inequality ||x + y||_p <= ||x||_p + ||y||_p for all p >= 1
    let sum_xy: Vec<f64> = x.iter().zip(y.iter()).map(|(a, b)| a + b).collect();
    let mut mink_viol = 0usize;
    let mut min_mink_margin = f64::INFINITY;
    for &p in &[1.0_f64, 1.5, 2.0, 3.0, 4.0, 8.0] {
        let lhs = lp_norm(&sum_xy, p);
        let rhs = lp_norm(&x, p) + lp_norm(&y, p);
        if lhs > rhs + 1e-14 {
            mink_viol += 1;
        }
        min_mink_margin = min_mink_margin.min(rhs - lhs);
    }

    // 4. Honest Failure Wall: Quasi-norm L^{1/2} (p = 0.5 < 1) VIOLATES Minkowski triangle inequality by 2.0x!
    // e1 = (1, 0), e2 = (0, 1): ||e1||_{1/2} = 1, ||e2||_{1/2} = 1, yet ||e1 + e2||_{1/2} = (1 + 1)^2 = 4 > 2!
    let e1 = [1.0_f64, 0.0];
    let e2 = [0.0_f64, 1.0];
    let e12 = [1.0_f64, 1.0];
    let n_e1 = lp_norm(&e1, 0.5);
    let n_e2 = lp_norm(&e2, 0.5);
    let n_e12 = lp_norm(&e12, 0.5);
    let quasi_ratio = n_e12 / (n_e1 + n_e2); // exact 2.0!
    // And in 4D: ||e1+e2+e3+e4||_{1/2} = 16 vs sum = 4 (4.0x violation!)
    let ones4 = [1.0_f64; 4];
    let n_ones4 = lp_norm(&ones4, 0.5); // 16.0

    assert_eq!(holder_viol, 0);
    assert!(sat_err < 1e-13, "sat_err={}", sat_err);
    assert_eq!(mink_viol, 0);
    assert!(min_mink_margin > 1.0);
    assert!((n_e12 - 4.0).abs() < 1e-15);
    assert!((quasi_ratio - 2.0).abs() < 1e-15);
    assert!((n_ones4 - 16.0).abs() < 1e-15);

    println!(
        "HOLDER_MINKOWSKI_LP_ORACLE PASS | holder_viol={}/5 max_ratio={:.6} sat_err={:.3e} mink_viol={}/6 min_margin={:.6} | WALL_QUASINORM_L05 n_e12={:.4} quasi_ratio={:.4} n_ones4={:.4}",
        holder_viol, max_holder_ratio, sat_err, mink_viol, min_mink_margin, n_e12, quasi_ratio, n_ones4
    );
}
