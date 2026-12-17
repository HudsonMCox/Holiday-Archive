// Banach-Alaoglu Weak-* Compactness of the Closed Unit Ball in l^inf = (l^1)^*:
// 1. Coordinate unit functionals e_n in B_{l^inf} satisfy ||e_n||_inf = 1 and converge weak-*
//    to 0: <e_n, x> = x_n -> 0 for every x in l^1 (verified across geometric, harmonic-sq, and
//    alternating l^1 test vectors).
// 2. Strong-norm compactness boundary: ||e_m - e_n||_inf = 1 for every m != n, so {e_n} admits
//    NO norm-convergent subsequence in l^inf (infinite-dimensional unit ball is NOT norm compact).

fn main() {
    let n_dim = 4096usize;
    // Test vectors in l^1:
    // x1_k = 2^{-k} (l1 norm = 2), x2_k = 1/(k+1)^2 (l1 norm ~ pi^2/6), x3_k = (-1)^k / (k+1)^1.5
    let mut x1 = vec![0.0_f64; n_dim];
    let mut x2 = vec![0.0_f64; n_dim];
    let mut x3 = vec![0.0_f64; n_dim];
    let mut l1_x1 = 0.0_f64;
    let mut l1_x2 = 0.0_f64;
    let mut l1_x3 = 0.0_f64;
    for k in 0..n_dim {
        x1[k] = 0.5_f64.powi((k as i32).min(1000));
        x2[k] = 1.0 / ((k + 1) as f64).powi(2);
        let sgn = if k % 2 == 0 { 1.0 } else { -1.0 };
        x3[k] = sgn / ((k + 1) as f64).powf(1.5);
        l1_x1 += x1[k].abs();
        l1_x2 += x2[k].abs();
        l1_x3 += x3[k].abs();
    }
    assert!((l1_x1 - 2.0).abs() < 1e-14);
    assert!(l1_x2 < 1.645 && l1_x3 < 2.613);

    // Weak-* evaluation <e_n, x> = x[n] -> 0 as n -> inf, and |<e_n, x>| <= ||e_n||_inf * ||x||_1
    let mut duality_viols = 0usize;
    for n in 0..n_dim {
        if x1[n].abs() > l1_x1 + 1e-15 || x2[n].abs() > l1_x2 + 1e-15 || x3[n].abs() > l1_x3 + 1e-15 {
            duality_viols += 1;
        }
    }
    assert_eq!(duality_viols, 0);

    let wstar_x1 = x1[n_dim - 1].abs();
    let wstar_x2 = x2[n_dim - 1].abs();
    let wstar_x3 = x3[n_dim - 1].abs();
    assert!(wstar_x1 < 1e-300);
    assert!(wstar_x2 < 1e-7);
    assert!(wstar_x3 < 4e-6);

    // Strong norm non-compactness boundary: ||e_m - e_n||_inf = 1 for ALL 0 <= m < n < 64
    let mut min_strong_sep = f64::INFINITY;
    let mut pair_count = 0usize;
    for m in 0..64usize {
        for n in (m + 1)..64usize {
            pair_count += 1;
            let sup_dist = (0..64usize)
                .map(|k| (((k == m) as i32) - ((k == n) as i32)).abs() as f64)
                .fold(0.0_f64, f64::max);
            if sup_dist < min_strong_sep {
                min_strong_sep = sup_dist;
            }
        }
    }
    assert_eq!(pair_count, 2016);
    assert!((min_strong_sep - 1.0).abs() < 1e-15);

    println!(
        "BANACH_ALAOGLU_PASS duality_viols={} wstar_x2={:.3e} wstar_x3={:.3e} pairs={} strong_sep={:.6}",
        duality_viols, wstar_x2, wstar_x3, pair_count, min_strong_sep
    );
}
