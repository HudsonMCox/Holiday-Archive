fn main() {
    // 1. Exact exhaustive Azuma-Hoeffding verification over ALL 2^12 = 4096 non-uniform Rademacher steps
    // c_k = 1.0 + 0.1 * k for k = 1..=12
    let n = 12usize;
    let mut c = [0.0_f64; 12];
    let mut sum_c2 = 0.0_f64;
    for k in 0..n {
        c[k] = 1.0 + 0.1 * ((k + 1) as f64);
        sum_c2 += c[k] * c[k];
    }

    let m = 1usize << n;
    let ts = [4.0_f64, 6.0, 8.0, 10.0, 12.0];
    let mut counts = [0usize; 5];
    let mut mgf_05 = 0.0_f64;
    for mask in 0..m {
        let mut s = 0.0_f64;
        for k in 0..n {
            if (mask >> k) & 1 == 1 { s += c[k]; } else { s -= c[k]; }
        }
        for (idx, &t) in ts.iter().enumerate() {
            if s >= t { counts[idx] += 1; }
        }
        mgf_05 += (0.5 * s).exp();
    }
    mgf_05 /= m as f64;
    let mgf_bound = (0.5 * 0.25 * sum_c2).exp();

    let mut ah_viols = 0usize;
    let mut max_ratio = 0.0_f64;
    for (idx, &t) in ts.iter().enumerate() {
        let p = (counts[idx] as f64) / (m as f64);
        let bound = (-(t * t) / (2.0 * sum_c2)).exp();
        if p > bound + 1e-15 { ah_viols += 1; }
        let r = p / bound;
        if r > max_ratio { max_ratio = r; }
    }

    // 2. Honest Failure Wall: Unbounded-Jump Zero-Mean Martingale (violates c_k = 1 bounded-difference hypothesis!)
    // X_k = +20 w.p. 1/21, X_k = -1 w.p. 20/21 => E[X_k] = (20 - 20)/21 = 0 exactly!
    // For n = 12: M_12 >= 15 occurs whenever >= 2 jumps of +20 happen? Actually even 1 jump gives +20 - 11 = +9,
    // and >= 1 jump gives M_12 >= 9! Let's check t = 9: P(at least 1 jump in 12 steps) = 1 - (20/21)^12 = 0.44306!
    // Naive c = 1 Azuma-Hoeffding bound for t = 9, n = 12: exp(-81 / 24) = 0.034218 (12.95x violation!)
    // Even sharper at t = 15 with X_k = +26 w.p. 1/27, -1 w.p. 26/27: 1 jump => +26 - 11 = +15!
    // P(M_12 >= 15) = 1 - (26/27)^12 = 0.36426 vs naive Azuma exp(-225 / 24) = 8.4818e-5 => 4294.6x violation!!
    let p_jump = 1.0 / 27.0_f64;
    let wall_mean_check = 26.0 * p_jump - 1.0 * (1.0 - p_jump);
    let wall_true_tail = 1.0 - (26.0 / 27.0_f64).powi(12);
    let wall_naive_ah = (-225.0 / 24.0_f64).exp();
    let wall_viol_ratio = wall_true_tail / wall_naive_ah;

    println!(
        "AZUMA_HOEFFDING_ORACLE: sum_c2={:.4} ah_viols={} max_ratio={:.6} mgf={:.4} mgf_b={:.4} wall_mean={:.3e} wall_tail={:.6} wall_ah={:.3e} wall_ratio={:.2}x",
        sum_c2, ah_viols, max_ratio, mgf_05, mgf_bound, wall_mean_check, wall_true_tail, wall_naive_ah, wall_viol_ratio
    );

    assert_eq!(ah_viols, 0);
    assert!(max_ratio < 1.0);
    assert!(mgf_05 < mgf_bound);
    assert!(wall_mean_check.abs() < 1e-15);
    assert!(wall_true_tail > 0.36);
    assert!(wall_viol_ratio > 4000.0);
    println!("AZUMA_HOEFFDING_MARTINGALE_ORACLE_PASS");
}
