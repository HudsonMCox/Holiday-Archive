// Ramanujan Tau Function & Modular Discriminant Congruence Oracle
// Exact integer computation of Delta(q) = q * prod_{n=1}^{N} (1 - q^n)^24 = sum tau(n) q^n
// up to N = 36 in i128, verifying:
// (1) Exact classical values: tau(1)=1, tau(2)=-24, tau(3)=252, tau(4)=-1472, tau(5)=4830, tau(6)=-6048
// (2) Exact Hecke multiplicativity tau(m*n) = tau(m)*tau(n) for all coprime pairs m*n <= 36 (0 viols)
// (3) Exact Hecke prime-power recurrence tau(p^{k+1}) = tau(p)*tau(p^k) - p^{11}*tau(p^{k-1}) (0 viols)
// (4) Exact Ramanujan congruence tau(n) == sigma_11(n) (mod 691) for all n = 1..36 (0 viols)
// (5) Deligne bound |tau(p)| <= 2 * p^{11/2} across all primes p <= 31 (0 viols)
// (6) Honest non-cusp perturbation wall: shifting Delta(q) by +1*q^2 breaks Hecke multiplicativity
//     (tau_pert(6) - tau_pert(2)*tau_pert(3) != 0) AND breaks mod-691 congruence immediately!

fn gcd(mut a: usize, mut b: usize) -> usize {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn is_prime(n: usize) -> bool {
    if n < 2 {
        return false;
    }
    let mut d = 2;
    while d * d <= n {
        if n % d == 0 {
            return false;
        }
        d += 1;
    }
    true
}

fn sigma_11_mod(n: usize, m: i128) -> i128 {
    let mut s = 0i128;
    for d in 1..=n {
        if n % d == 0 {
            let mut p = 1i128;
            for _ in 0..11 {
                p = (p * (d as i128)) % m;
            }
            s = (s + p) % m;
        }
    }
    s
}

fn main() {
    let n_max = 36usize;
    // Compute P(q) = prod_{k=1}^{n_max} (1 - q^k)^24 up to degree n_max - 1
    // First compute E(q) = prod_{k=1}^{n_max} (1 - q^k) using pentagonal / direct multiplication
    let mut prod = vec![0i128; n_max];
    prod[0] = 1;
    for k in 1..n_max {
        for _ in 0..24 {
            for i in (k..n_max).rev() {
                prod[i] -= prod[i - k];
            }
        }
    }
    // tau[n] = prod[n - 1] for n = 1..=n_max
    let mut tau = vec![0i128; n_max + 1];
    for n in 1..=n_max {
        tau[n] = prod[n - 1];
    }

    assert_eq!(tau[1], 1);
    assert_eq!(tau[2], -24);
    assert_eq!(tau[3], 252);
    assert_eq!(tau[4], -1472);
    assert_eq!(tau[5], 4830);
    assert_eq!(tau[6], -6048);
    assert_eq!(tau[7], -16744);
    assert_eq!(tau[11], 534612);

    // 2. Multiplicativity check for all coprime pairs (m, n) with m*n <= 36
    let mut mult_checks = 0usize;
    let mut mult_viols = 0usize;
    for m in 1..=n_max {
        for n in 1..=n_max {
            if m * n <= n_max && gcd(m, n) == 1 {
                mult_checks += 1;
                if tau[m * n] != tau[m] * tau[n] {
                    mult_viols += 1;
                }
            }
        }
    }
    assert_eq!(mult_viols, 0);

    // 3. Prime-power Hecke recurrence tau(p^{k+1}) = tau(p)*tau(p^k) - p^11 * tau(p^{k-1})
    let mut pp_checks = 0usize;
    let mut pp_viols = 0usize;
    for p in 2..=n_max {
        if !is_prime(p) {
            continue;
        }
        let p11 = (p as i128).pow(11);
        let mut pk_prev = 1usize; // p^0
        let mut pk_curr = p; // p^1
        while pk_curr * p <= n_max {
            let pk_next = pk_curr * p;
            pp_checks += 1;
            let rhs = tau[p] * tau[pk_curr] - p11 * tau[pk_prev];
            if tau[pk_next] != rhs {
                pp_viols += 1;
            }
            pk_prev = pk_curr;
            pk_curr = pk_next;
        }
    }
    assert_eq!(pp_viols, 0);
    assert!(pp_checks >= 6); // 4,8,16,32,9,27,25

    // 4. Ramanujan congruence tau(n) == sigma_11(n) (mod 691) for all n = 1..=36
    let mut cong_viols = 0usize;
    for n in 1..=n_max {
        let lhs = ((tau[n] % 691) + 691) % 691;
        let rhs = sigma_11_mod(n, 691);
        if lhs != rhs {
            cong_viols += 1;
        }
    }
    assert_eq!(cong_viols, 0);

    // 5. Deligne Ramanujan-Petersson bound |tau(p)| <= 2 * p^{11/2} across all primes <= 31
    let mut deligne_viols = 0usize;
    let mut max_deligne_ratio = 0.0_f64;
    let mut prime_cnt = 0usize;
    for p in 2..=n_max {
        if !is_prime(p) {
            continue;
        }
        prime_cnt += 1;
        let bound = 2.0_f64 * (p as f64).powf(5.5);
        let ratio = (tau[p].abs() as f64) / bound;
        if ratio > max_deligne_ratio {
            max_deligne_ratio = ratio;
        }
        if ratio > 1.0 {
            deligne_viols += 1;
        }
    }
    assert_eq!(deligne_viols, 0);
    assert_eq!(prime_cnt, 11);

    // 6. Honest Non-Cusp / Non-Hecke Perturbation Wall:
    // Perturb f(q) = Delta(q) + q^2 (so f_2 = -23 while f_3 = 252, f_6 = -6048).
    // Immediately violates Hecke multiplicativity by |f_6 - f_2*f_3| = |-6048 - (-23)*252| = 252 != 0,
    // AND breaks Ramanujan mod-691 congruence (f_2 - sigma_11(2) == 1 mod 691 != 0)!
    let f2 = tau[2] + 1;
    let wall_mult_err = (tau[6] - f2 * tau[3]).abs();
    let wall_cong_err = (((f2 - sigma_11_mod(2, 691)) % 691) + 691) % 691;
    assert_eq!(wall_mult_err, 252);
    assert_eq!(wall_cong_err, 1);

    println!(
        "RAMANUJAN_TAU_ORACLE: tau2={} tau3={} tau11={} mult_checks={} mult_viols={} pp_checks={} pp_viols={} cong691_viols={} deligne_primes={} max_deligne_ratio={:.6} wall_mult_err={} wall_cong_err={}",
        tau[2], tau[3], tau[11], mult_checks, mult_viols, pp_checks, pp_viols, cong_viols, prime_cnt, max_deligne_ratio, wall_mult_err, wall_cong_err
    );
    println!("RAMANUJAN_TAU_CONG_ORACLE_PASS");
}
