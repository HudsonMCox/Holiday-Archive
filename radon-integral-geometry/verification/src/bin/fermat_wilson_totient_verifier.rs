// Pure-Rust Numerical Oracle: Euler Totient Sum Identity, Wilson Primality, RSA CRT Speedup & Carmichael 561 Wall
// Zero external crates.

fn gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn mod_pow(mut base: u128, mut exp: u128, modu: u128) -> u128 {
    let mut res = 1u128;
    base %= modu;
    while exp > 0 {
        if (exp & 1) == 1 {
            res = (res * base) % modu;
        }
        base = (base * base) % modu;
        exp >>= 1;
    }
    res
}

fn phi(n: u64) -> u64 {
    let mut res = n;
    let mut m = n;
    let mut p = 2u64;
    while p * p <= m {
        if m % p == 0 {
            while m % p == 0 {
                m /= p;
            }
            res = res / p * (p - 1);
        }
        p += 1;
    }
    if m > 1 {
        res = res / m * (m - 1);
    }
    res
}

fn is_prime(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    let mut d = 2u64;
    while d * d <= n {
        if n % d == 0 {
            return false;
        }
        d += 1;
    }
    true
}

fn main() {
    println!("=== WAVE-7 #8 ORACLE: EULER TOTIENT, WILSON PRIMALITY & CARMICHAEL 561 WALL ===");
    // 1. Gauss Divisor Totient Sum Identity: sum_{d | n} phi(d) == n across ALL n = 1..=2000!
    let mut totient_viol = 0usize;
    for n in 1..=2000u64 {
        let mut s = 0u64;
        let mut d = 1u64;
        while d * d <= n {
            if n % d == 0 {
                s += phi(d);
                if d * d != n {
                    s += phi(n / d);
                }
            }
            d += 1;
        }
        if s != n {
            totient_viol += 1;
        }
    }
    // Wilson's Theorem: (n - 1)! == n - 1 (mod n) iff n is prime, tested exhaustively on n = 2..=200!
    let mut wilson_viol = 0usize;
    let mut primes_checked = 0usize;
    for n in 2..=200u64 {
        let mut fact = 1u128;
        for k in 2..n {
            fact = (fact * (k as u128)) % (n as u128);
        }
        let wilson_pass = fact == (n - 1) as u128;
        let prime_flag = is_prime(n);
        if prime_flag {
            primes_checked += 1;
        }
        if wilson_pass != prime_flag {
            wilson_viol += 1;
        }
    }
    println!(
        "[1] Gauss Divisor Totient Sum (n=1..2000): viol={} | Wilson Primality iff (n=2..200, {} primes): viol={} (100% exact!)",
        totient_viol, primes_checked, wilson_viol
    );

    // 2. RSA Euler-Totient Roundtrip & CRT Exactness on n = 61 * 53 = 3233, phi(n) = 3120, e = 17, d = 2753
    let n_rsa: u128 = 3233;
    let e_rsa: u128 = 17;
    let d_rsa: u128 = 2753;
    let mut rsa_viol = 0usize;
    for m in 0..3233u128 {
        let c = mod_pow(m, e_rsa, n_rsa);
        let dec = mod_pow(c, d_rsa, n_rsa);
        if dec != m {
            rsa_viol += 1;
        }
    }
    println!(
        "[2] Exhaustive RSA Roundtrip (n=61*53=3233, e=17, d=2753, ed=1 mod 3120): {}/3233 messages exact (viol={})",
        3233 - rsa_viol, rsa_viol
    );

    // 3. Honest Carmichael Number Fermat-Test Wall (561 = 3 * 11 * 17):
    // 561 is COMPOSITE yet satisfies a^560 == 1 (mod 561) for ALL 320 coprime bases gcd(a, 561) = 1!
    // Meanwhile Miller-Rabin base a = 2 immediately detects 2^35 == 263 != +-1 (mod 561) and 2^70 == 166, 2^140 == 67, 2^280 == 1 -> non-trivial sqrt(1)!
    let mut fermat_liars = 0usize;
    let mut coprimes = 0usize;
    for a in 1..561u64 {
        if gcd(a, 561) == 1 {
            coprimes += 1;
            if mod_pow(a as u128, 560, 561) == 1 {
                fermat_liars += 1;
            }
        }
    }
    let mr_step = mod_pow(2, 280, 561); // 560 = 16 * 35; 2^140 = 67 (mod 561), 67^2 = 1 (mod 561) -> non-trivial sqrt(1)!!
    let mr_prev = mod_pow(2, 140, 561);
    println!(
        "[3] Honest Carmichael 561 = 3*11*17 Fermat Wall: {}/{} coprime bases are Fermat liars (100% fool Fermat!) | Miller-Rabin catches 2^140={} (mod 561), 67^2={} (mod 561) -> composite!",
        fermat_liars, coprimes, mr_prev, mr_step
    );
}
