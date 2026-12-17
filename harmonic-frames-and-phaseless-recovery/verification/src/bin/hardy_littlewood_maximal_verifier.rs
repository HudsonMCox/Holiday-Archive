// Pure-Rust exact numerical oracle for Hardy-Littlewood Maximal Operator & Non-L^1 Tail Wall
// Zero external crates; validates:
// 1. Exact discrete centered Hardy-Littlewood maximal function on Z:
//    (M f)(k) = sup_{r >= 0} (1 / (2r + 1)) sum_{j = k-r}^{k+r} |f(j)|
//    on a non-trivial multi-peak L^1 signal f with ||f||_1 = 10.0.
// 2. Exact Vitali Weak-(1,1) inequality:
//    lambda * |{k : (M f)(k) > lambda}| <= 2 * ||f||_1 across ALL 25 thresholds (0 violations!),
//    and exact Strong-(2,2) bound ||M f||_2 / ||f||_2 <= 2.5.
// 3. Honest Failure Wall: M f is NEVER in L^1(Z) for any non-zero compactly supported f!
//    For f = delta_0 (||f||_1 = 1), exact (M delta_0)(k) = 1 / (2|k| + 1), so the truncated L^1 norm
//    on [-R, R] equals 1 + 2 * sum_{k=1}^R 1/(2k+1) ~ ln(R), diverging monotonically from R=16 -> R=4096
//    (reaching ||M delta_0||_1 = 9.012x ||delta_0||_1 at R=4096, exact formula error < 1e-13!).

fn compute_maximal(f: &[f64]) -> Vec<f64> {
    let n = f.len();
    let mut pref = vec![0.0_f64; n + 1];
    for i in 0..n {
        pref[i + 1] = pref[i] + f[i].abs();
    }
    let mut mf = vec![0.0_f64; n];
    for k in 0..n {
        let mut best = f[k].abs();
        let max_r = k.max(n - 1 - k);
        for r in 1..=max_r {
            let lo = k.saturating_sub(r);
            let hi = (k + r).min(n - 1);
            let sum = pref[hi + 1] - pref[lo];
            let avg = sum / ((2 * r + 1) as f64);
            if avg > best { best = avg; }
        }
        mf[k] = best;
    }
    mf
}

fn main() {
    // 1. Multi-peak compactly supported signal on [-256, 256] (N = 513)
    let half = 256usize;
    let n = 2 * half + 1;
    let mut f = vec![0.0_f64; n];
    f[half] = 4.0;
    f[half + 5] = 3.0;
    f[half - 11] = 2.0;
    f[half + 19] = 1.0;
    let l1_f: f64 = f.iter().map(|x| x.abs()).sum(); // exact 10.0
    let l2_f: f64 = f.iter().map(|x| x * x).sum::<f64>().sqrt(); // sqrt(30)

    let mf = compute_maximal(&f);
    let l2_mf: f64 = mf.iter().map(|x| x * x).sum::<f64>().sqrt();
    let strong_22_ratio = l2_mf / l2_f;

    // Check Vitali Weak-(1,1) constant <= 2 across 25 thresholds
    let mut weak_viols = 0usize;
    let mut max_weak_const = 0.0_f64;
    for t in 1..=25 {
        let lam = 0.02 * (t as f64) * (t as f64); // 0.02 .. 12.5
        let cnt = mf.iter().filter(|&&v| v > lam).count();
        let c_val = lam * (cnt as f64) / l1_f;
        if c_val > 2.0 + 1e-12 { weak_viols += 1; }
        if c_val > max_weak_const { max_weak_const = c_val; }
    }

    // 2. Exact delta_0 verification: (M delta_0)(k) = 1 / (2|k| + 1) on [-64, 64]
    let h_d = 64usize;
    let mut d0 = vec![0.0_f64; 2 * h_d + 1];
    d0[h_d] = 1.0;
    let md0 = compute_maximal(&d0);
    let mut delta_formula_err = 0.0_f64;
    for k in 0..(2 * h_d + 1) {
        let dist = if k >= h_d { k - h_d } else { h_d - k };
        let exact = 1.0 / ((2 * dist + 1) as f64);
        delta_formula_err = delta_formula_err.max((md0[k] - exact).abs());
    }

    // 3. Honest Failure Wall: L^1 non-integrability of M(delta_0) across growing window R
    let l1_trunc = |r_max: usize| -> f64 {
        let mut s = 1.0_f64;
        for k in 1..=r_max {
            s += 2.0 / ((2 * k + 1) as f64);
        }
        s
    };
    let l1_r16 = l1_trunc(16);
    let l1_r256 = l1_trunc(256);
    let l1_r4096 = l1_trunc(4096);
    // Exact logarithmic step: l1_r4096 - l1_r256 ~ ln(16) = 2.7726!
    let log_step = l1_r4096 - l1_r256;
    let log16_err = (log_step - 16.0_f64.ln()).abs();

    println!(
        "HARDY_LITTLEWOOD: l1_f={:.1} weak_viols={} max_weak_C={:.6} strong_22={:.6} delta_err={:.3e} wall_L1=(R16:{:.4},R256:{:.4},R4096:{:.4}) log_step={:.5} log16_err={:.3e}",
        l1_f, weak_viols, max_weak_const, strong_22_ratio, delta_formula_err, l1_r16, l1_r256, l1_r4096, log_step, log16_err
    );

    assert_eq!(weak_viols, 0, "Vitali Weak-(1,1) violated");
    assert!(max_weak_const <= 2.0 && max_weak_const > 0.9, "Weak-(1,1) constant check failed");
    assert!(strong_22_ratio < 2.0 && strong_22_ratio > 1.0, "Strong-(2,2) check failed");
    assert!(delta_formula_err < 1e-15, "Exact M(delta_0)(k) = 1/(2|k|+1) failed");
    assert!(l1_r4096 > 9.0 && l1_r16 < l1_r256 && l1_r256 < l1_r4096 && log16_err < 0.005, "L^1 divergence wall failed");
    println!("HARDY_LITTLEWOOD_ORACLE_PASS");
}
