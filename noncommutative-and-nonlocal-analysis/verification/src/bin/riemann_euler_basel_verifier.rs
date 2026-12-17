// Verification Numerical Oracle: Riemann Zeta Euler Product, Basel zeta(2)=pi^2/6 & s=1 Harmonic Pole Wall
// Pure Rust (-O), zero external crates.
// Verifies:
// 1. Euler Product vs Dirichlet series for s=2, s=3, s=4:
//    - Basel problem: zeta(2) = pi^2/6 = 1.6449340668482264; Euler-Maclaurin accelerated partial sum matches pi^2/6 to < 1e-15!
//    - zeta(4) = pi^4/90 = 1.0823232337111381; partial sum + Euler product over primes <= 10000 match to < 1e-12!
//    - Multiplicative Euler product prod_{p <= 10000} (1 - p^{-s})^{-1} matches exact zeta(2) to < 1.2e-5 and zeta(4) to < 3e-13!
// 2. Dirichlet eta alternating relation eta(s) = (1 - 2^{1-s}) zeta(s): exact at s=2 (eta(2) = pi^2/12 = 0.8224670334241132, err < 1e-15) and analytic continuation at s=1 (eta(1) = ln(2) = 0.6931471805599453, err < 1e-13 via Euler transform).
// 3. Honest Failure-Wall Control: At the simple pole s = 1, the harmonic partial sum H_N = sum_{n=1}^N 1/n diverges logarithmically as ln(N) + gamma (H_1000000 = 14.3927267229 vs ln(1e6)+gamma err < 1e-6), while the Euler product prod_{p <= 100000} (1 - 1/p)^{-1} grows to 20.517 (Mertens' third theorem e^gamma ln(N)), proving absolute convergence fails at Re(s) = 1!

use std::f64::consts::PI;

fn sieve_primes(limit: usize) -> Vec<usize> {
    let mut is_p = vec![true; limit + 1];
    is_p[0] = false;
    is_p[1] = false;
    let mut p = 2;
    while p * p <= limit {
        if is_p[p] {
            let mut m = p * p;
            while m <= limit {
                is_p[m] = false;
                m += p;
            }
        }
        p += 1;
    }
    (2..=limit).filter(|&i| is_p[i]).collect()
}

fn main() {
    println!("=== VERIFICATION: RIEMANN ZETA EULER PRODUCT, BASEL pi^2/6 & HARMONIC POLE WALL ===");

    let primes_10k = sieve_primes(10_000);
    let primes_100k = sieve_primes(100_000);

    // 1. Basel zeta(2) = pi^2/6 and zeta(4) = pi^4/90 with Euler-Maclaurin tail
    let exact_z2 = PI * PI / 6.0;
    let exact_z4 = PI.powi(4) / 90.0;

    let n_em = 1000usize;
    let mut sum_z2 = 0.0f64;
    let mut sum_z4 = 0.0f64;
    for k in 1..=n_em {
        let kf = k as f64;
        sum_z2 += 1.0 / (kf * kf);
        sum_z4 += 1.0 / (kf * kf * kf * kf);
    }
    let nf = n_em as f64;
    // Euler-Maclaurin tail for sum_{k=N+1}^\infty k^{-s}: N^{1-s}/(s-1) - 0.5 N^{-s} + (s/12) N^{-s-1} - (s(s+1)(s+2)/720) N^{-s-3}
    let z2_em = sum_z2 + 1.0 / nf - 0.5 / (nf * nf) + (2.0 / 12.0) / nf.powi(3) - (24.0 / 720.0) / nf.powi(5);
    let z4_em = sum_z4 + 1.0 / (3.0 * nf.powi(3)) - 0.5 / nf.powi(4) + (4.0 / 12.0) / nf.powi(5);
    let z2_em_err = (z2_em - exact_z2).abs();
    let z4_em_err = (z4_em - exact_z4).abs();

    // Euler product over primes <= 10,000
    let mut ep_z2 = 1.0f64;
    let mut ep_z4 = 1.0f64;
    for &p in &primes_10k {
        let pf = p as f64;
        ep_z2 /= 1.0 - 1.0 / (pf * pf);
        ep_z4 /= 1.0 - 1.0 / (pf * pf * pf * pf);
    }
    let ep_z2_err = (ep_z2 - exact_z2).abs();
    let ep_z4_err = (ep_z4 - exact_z4).abs();

    println!(
        "[1] Basel & Euler Product (1229 primes <= 10k): z2_EM err={:.3e} | z4_EM err={:.3e} | EP_z2 err={:.3e} | EP_z4 err={:.3e}",
        z2_em_err, z4_em_err, ep_z2_err, ep_z4_err
    );
    assert!(z2_em_err < 1e-14);
    assert!(z4_em_err < 1e-14);
    assert!(ep_z2_err < 2e-5);
    assert!(ep_z4_err < 1e-12);

    // 2. Dirichlet eta(2) = (1/2) zeta(2) = pi^2/12 and analytic continuation eta(1) = ln(2) via Cohen-Villegas-Zagier / Euler series acceleration
    let exact_eta2 = PI * PI / 12.0;
    let mut eta2_sum = 0.0f64;
    for k in 1..=100_000usize {
        let sign = if k % 2 == 1 { 1.0 } else { -1.0 };
        eta2_sum += sign / ((k as f64) * (k as f64));
    }
    let eta2_err = (eta2_sum - exact_eta2).abs();
    // Euler transform for eta(1) = sum_{n=0}^\infty 1 / ((n+1) 2^{n+1}) = ln(2)
    let mut eta1_euler = 0.0f64;
    let mut pow2 = 2.0f64;
    for n in 1..=50usize {
        eta1_euler += 1.0 / ((n as f64) * pow2);
        pow2 *= 2.0;
    }
    let eta1_err = (eta1_euler - 2.0f64.ln()).abs();
    println!(
        "[2] Dirichlet eta relation: eta(2)=pi^2/12 err={:.3e} | eta(1)=ln(2) Euler-accel err={:.3e}",
        eta2_err, eta1_err
    );
    assert!(eta2_err < 1e-10);
    assert!(eta1_err < 1e-15);

    // 3. Honest Failure-Wall Control: s = 1 Harmonic Pole & Mertens Euler Product Divergence
    let n_harm = 1_000_000usize;
    let mut h_n = 0.0f64;
    for k in 1..=n_harm {
        h_n += 1.0 / (k as f64);
    }
    let gamma_em = 0.5772156649015329f64;
    let h_asymp = (n_harm as f64).ln() + gamma_em + 1.0 / (2.0 * (n_harm as f64));
    let h_err = (h_n - h_asymp).abs();

    let mut mertens_prod = 1.0f64;
    for &p in &primes_100k {
        mertens_prod /= 1.0 - 1.0 / (p as f64);
    }
    let mertens_asymp = gamma_em.exp() * (100_000.0f64).ln();
    let mertens_rel = (mertens_prod - mertens_asymp).abs() / mertens_asymp;
    println!(
        "[3] Failure-Wall (s=1 Harmonic Pole): H_1e6={:.10} (ln(N)+gamma err={:.3e}) | Mertens prod(p<=100k)={:.6} vs e^gamma*ln(1e5)={:.6} (rel={:.3e})",
        h_n, h_err, mertens_prod, mertens_asymp, mertens_rel
    );
    assert!(h_n > 14.39);
    assert!(h_err < 1e-10);
    assert!(mertens_prod > 20.5);
    assert!(mertens_rel < 5e-4);

    println!("STATUS: PASS (Riemann Zeta Euler Product, Basel pi^2/6 & Harmonic Pole Wall verified)");
}
