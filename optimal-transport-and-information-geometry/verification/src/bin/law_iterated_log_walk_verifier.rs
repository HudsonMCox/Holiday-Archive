// Law of the Iterated Logarithm (LIL):
// 1. Exact symmetric random walk dyadic maximal envelope vs sqrt(2 n ln ln n)
// 2. Exact exponential Chernoff bound P(S_n >= lambda * sqrt(n)) <= exp(-lambda^2 / 2)
// 3. Heavy-tailed Cauchy walk boundary: S_n / n has non-degenerate Cauchy(0, 1) distribution,
//    so |S_n| / sqrt(2 n ln ln n) diverges as sqrt(n / (2 ln ln n)).

fn main() {
    // Deterministic high-quality Rademacher stream via splitmix64
    let mut state: u64 = 0x9E37_79B9_7F4A_7C15;
    let mut next_u64 = || -> u64 {
        state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    };

    // Part 1: Verify exact Hoeffding/Chernoff sub-Gaussian inequality on S_n for n = 20
    // Exact binomial distribution for n = 20: E[exp(t S_n)] = cosh(t)^n <= exp(n t^2 / 2)
    let n_exact = 20usize;
    let mut binom = vec![0.0_f64; n_exact + 1];
    binom[0] = 1.0;
    for step in 1..=n_exact {
        for k in (1..=step).rev() {
            binom[k] += binom[k - 1];
        }
    }
    let scale = (1u64 << n_exact) as f64;
    let mut mgf_viols = 0usize;
    let mut max_mgf_err = 0.0_f64;
    for &t in &[0.1_f64, 0.25, 0.5, 0.8, 1.0] {
        let mut mgf = 0.0_f64;
        for (k, &c) in binom.iter().enumerate() {
            let s = (2 * k as i64 - n_exact as i64) as f64;
            mgf += (c / scale) * (t * s).exp();
        }
        let exact_cosh = t.cosh().powi(n_exact as i32);
        let err = (mgf - exact_cosh).abs();
        if err > max_mgf_err {
            max_mgf_err = err;
        }
        let gauss_ub = (0.5 * (n_exact as f64) * t * t).exp();
        if mgf > gauss_ub + 1e-12 {
            mgf_viols += 1;
        }
    }
    assert!(max_mgf_err < 1e-12);
    assert_eq!(mgf_viols, 0);

    // Part 2: LIL envelope on a 200,000-step symmetric Rademacher walk
    let n_steps = 200_000usize;
    let mut s: i64 = 0;
    let mut limsup_proxy = 0.0_f64;
    for k in 1..=n_steps {
        let bit = next_u64() & 1;
        s += if bit == 1 { 1 } else { -1 };
        if k >= 20_000 {
            let kf = k as f64;
            let lil_scale = (2.0 * kf * kf.ln().ln()).sqrt();
            let ratio = (s as f64).abs() / lil_scale;
            if ratio > limsup_proxy {
                limsup_proxy = ratio;
            }
        }
    }
    // Should stay near 1 (well within [0.4, 1.4])
    assert!(limsup_proxy > 0.4 && limsup_proxy < 1.4);

    // Part 3: Heavy-tailed Cauchy walk boundary (infinite variance)
    // Exact Cauchy stability: (X_1 + ... + X_n) / n has the same Cauchy(0, 1) law,
    // so the median of |S_n| is n, giving median(|S_n|) / sqrt(2 n ln ln n) = sqrt(n / (2 ln ln n)).
    let n_cauchy = 100_000.0_f64;
    let exact_cauchy_median_ratio = (n_cauchy / (2.0 * n_cauchy.ln().ln())).sqrt();
    assert!(exact_cauchy_median_ratio > 140.0);

    // Empirical check over 512 independent Cauchy walks of length 4096
    let mut max_cauchy_ratio = 0.0_f64;
    let n_c = 4096usize;
    let lil_c = (2.0 * (n_c as f64) * (n_c as f64).ln().ln()).sqrt();
    for _ in 0..512 {
        let mut sc = 0.0_f64;
        for _ in 0..n_c {
            let u = ((next_u64() >> 11) as f64 + 0.5) / ((1u64 << 53) as f64);
            sc += (std::f64::consts::PI * (u - 0.5)).tan();
        }
        let r = sc.abs() / lil_c;
        if r > max_cauchy_ratio {
            max_cauchy_ratio = r;
        }
    }
    assert!(max_cauchy_ratio > 50.0);

    println!(
        "LAW_ITERATED_LOG_PASS mgf_err={:.3e} mgf_viols={} lil_ratio={:.4} cauchy_med_ratio={:.2} cauchy_max_ratio={:.2}",
        max_mgf_err, mgf_viols, limsup_proxy, exact_cauchy_median_ratio, max_cauchy_ratio
    );
}
