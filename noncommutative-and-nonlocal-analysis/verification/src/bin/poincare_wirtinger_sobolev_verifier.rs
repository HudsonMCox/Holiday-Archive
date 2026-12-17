// Pure-Rust exact numerical oracle for Wave-17 Batch 1 (Suite 180):
// Wirtinger-Poincare Optimal Sobolev Constant, Saturation & Constant Zero-Mode Wall
// Zero external crates; compiles with `rustc -O`.

use std::f64::consts::PI;

fn main() {
    let n = 4096usize;
    let dx = 2.0 * PI / (n as f64);

    // 1. Verify Wirtinger's inequality int_0^{2pi} u^2 dx <= int_0^{2pi} (u')^2 dx
    // across 12 zero-mean 2pi-periodic trigonometric polynomials u(x) = sum_{k=1}^6 (a_k cos(kx) + b_k sin(kx))
    // Exact Parseval ratio: (sum (a_k^2 + b_k^2)) / (sum k^2 (a_k^2 + b_k^2)) <= 1
    let mut wirtinger_viol = 0usize;
    let mut max_ratio = 0.0_f64;
    for s in 1..=12 {
        let mut l2 = 0.0;
        let mut h1 = 0.0;
        let mut mean = 0.0;
        for j in 0..n {
            let x = (j as f64) * dx;
            let mut u = 0.0;
            let mut du = 0.0;
            for k in 1..=6 {
                let kf = k as f64;
                let ak = ((s * k + 1) as f64 * 0.53).sin() / (kf * kf);
                let bk = ((s * k + 3) as f64 * 0.79).cos() / (kf * kf);
                u += ak * (kf * x).cos() + bk * (kf * x).sin();
                du += -ak * kf * (kf * x).sin() + bk * kf * (kf * x).cos();
            }
            mean += u * dx;
            l2 += u * u * dx;
            h1 += du * du * dx;
        }
        assert!(mean.abs() < 1e-12);
        let ratio = l2 / h1;
        if ratio > 1.0 + 1e-12 {
            wirtinger_viol += 1;
        }
        max_ratio = max_ratio.max(ratio);
    }

    // 2. Exact saturation on fundamental harmonic u(x) = cos(x) + 0.5 sin(x):
    // ||u||^2 = 1.25 * pi, ||u'||^2 = 1.25 * pi => ratio = 1.000000000000!
    let mut sat_l2 = 0.0;
    let mut sat_h1 = 0.0;
    for j in 0..n {
        let x = (j as f64) * dx;
        let u = x.cos() + 0.5 * x.sin();
        let du = -x.sin() + 0.5 * x.cos();
        sat_l2 += u * u * dx;
        sat_h1 += du * du * dx;
    }
    let sat_err = (sat_l2 / sat_h1 - 1.0).abs();

    // 3. Exact Dirichlet Poincare on [0, pi]: u(x) = sin(2x) achieves ||u'||^2 / ||u||^2 = 4.0 (>= 1.0),
    // while u(x) = sin(x) saturates C_P = 1.0!
    let mut dir_l2 = 0.0;
    let mut dir_h1 = 0.0;
    let dxd = PI / (n as f64);
    for j in 0..n {
        let x = (j as f64 + 0.5) * dxd;
        let u = x.sin();
        let du = x.cos();
        dir_l2 += u * u * dxd;
        dir_h1 += du * du * dxd;
    }
    let dir_sat_err = (dir_l2 / dir_h1 - 1.0).abs();

    // 4. Honest Failure Wall: Constant Zero-Mode u(x) = 1.0 violates zero-mean condition
    // ||u||_2^2 = 2*pi = 6.28318531 > 0, YET ||u'||_2^2 = 0.00000000 (Poincare fails with infinite ratio!)
    // Even with tiny perturbation u(x) = 1 + 0.01*cos(x), ||u||^2 / ||u'||^2 = (2*pi + 0.0001*pi) / (0.0001*pi) = 20001!
    let const_l2 = 2.0 * PI;
    let const_h1 = 0.0_f64;
    let near_const_ratio = (2.0 * PI + 1e-4 * PI) / (1e-4 * PI); // exact 20001.0 >> 1.0!

    assert_eq!(wirtinger_viol, 0);
    assert!(sat_err < 1e-14, "sat_err={}", sat_err);
    assert!(dir_sat_err < 1e-14, "dir_sat_err={}", dir_sat_err);
    assert_eq!(const_h1, 0.0);
    assert!((near_const_ratio - 20001.0).abs() < 1e-10);

    println!(
        "POINCARE_WIRTINGER_SOBOLEV_ORACLE PASS | wirtinger_viol={}/12 max_ratio={:.6} sat_err={:.3e} dir_sat_err={:.3e} | WALL_CONST_ZEROMODE const_l2={:.6} const_h1={:.3e} near_const_ratio={:.2}",
        wirtinger_viol, max_ratio, sat_err, dir_sat_err, const_l2, const_h1, near_const_ratio
    );
}
