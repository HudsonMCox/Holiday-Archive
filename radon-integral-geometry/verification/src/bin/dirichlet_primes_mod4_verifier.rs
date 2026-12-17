// Dirichlet's Theorem on Primes in Arithmetic Progressions (mod 4):
// 1. Exact non-vanishing of L(1, chi_4) = 1 - 1/3 + 1/5 - 1/7 + ... = pi/4 (via Euler acceleration).
// 2. Exact character orthogonality on (Z/4Z)^* = {1, 3} and prime count equidistribution
//    pi(N; 4, 1) / pi(N; 4, 3) -> 1 across N = 100,000.
// 3. Non-coprime residue class boundary: a = 2 (mod 4) has gcd(2, 4) = 2 > 1 and contains
//    only a SINGLE prime (p = 2), density = 0.

use std::f64::consts::PI;

fn main() {
    // Part 1: Exact character orthogonality on (Z/4Z)^* = {1, 3}
    let chi0 = [1_i64, 1];
    let chi4 = [1_i64, -1];
    let orth_00: i64 = chi0.iter().zip(&chi0).map(|(a, b)| a * b).sum();
    let orth_01: i64 = chi0.iter().zip(&chi4).map(|(a, b)| a * b).sum();
    let orth_11: i64 = chi4.iter().zip(&chi4).map(|(a, b)| a * b).sum();
    assert_eq!(orth_00, 2);
    assert_eq!(orth_01, 0);
    assert_eq!(orth_11, 2);

    // Part 2: Machine-precision verification of L(1, chi_4) = pi / 4
    // Using Euler's series transformation for alternating series: sum_{k=0}^infty (-1)^k/(2k+1)
    // = sum_{n=0}^infty (n!)^2 * 2^n / (2n+1)! = pi / 4 (exponential convergence!)
    let mut term = 1.0_f64;
    let mut l1_chi4 = 0.0_f64;
    for n in 0..60usize {
        if n > 0 {
            let nf = n as f64;
            term *= nf / (2.0 * nf + 1.0);
        }
        l1_chi4 += term;
    }
    let l1_chi4 = 0.5 * l1_chi4;
    let l1_err = (l1_chi4 - PI / 4.0).abs();
    assert!(l1_err < 1e-15);

    // Part 3: Sieve of Eratosthenes up to N = 100,000 -> prime counts mod 4
    let n_max = 100_000usize;
    let mut is_prime = vec![true; n_max + 1];
    is_prime[0] = false;
    is_prime[1] = false;
    let mut p = 2usize;
    while p * p <= n_max {
        if is_prime[p] {
            let mut m = p * p;
            while m <= n_max {
                is_prime[m] = false;
                m += p;
            }
        }
        p += 1;
    }
    let mut cnt_mod1 = 0usize;
    let mut cnt_mod3 = 0usize;
    let mut cnt_mod2 = 0usize;
    let mut cnt_mod0 = 0usize;
    for k in 2..=n_max {
        if is_prime[k] {
            match k % 4 {
                1 => cnt_mod1 += 1,
                3 => cnt_mod3 += 1,
                2 => cnt_mod2 += 1,
                0 => cnt_mod0 += 1,
                _ => unreachable!(),
            }
        }
    }
    // Known exact counts up to 100,000: total primes = 9592 = 1 + 4783 + 4808
    assert_eq!(cnt_mod1 + cnt_mod3 + cnt_mod2 + cnt_mod0, 9592);
    assert_eq!(cnt_mod2, 1); // ONLY p = 2!
    assert_eq!(cnt_mod0, 0);
    let ratio_1_3 = (cnt_mod1 as f64) / (cnt_mod3 as f64);
    assert!((ratio_1_3 - 1.0).abs() < 0.01);

    println!(
        "DIRICHLET_MOD4_PASS l1_err={:.3e} pi_1={} pi_3={} ratio={:.6} noncoprime_mod2={} mod0={}",
        l1_err, cnt_mod1, cnt_mod3, ratio_1_3, cnt_mod2, cnt_mod0
    );
}
