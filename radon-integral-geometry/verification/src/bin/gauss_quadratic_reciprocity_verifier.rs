// Pure-Rust Numerical Oracle: Gauss Quadratic Reciprocity Law, Euler Criterion, Jacobi Symbol & Non-Residue Wall
// Zero external crates.

fn mod_pow(mut base: u64, mut exp: u64, m: u64) -> u64 {
    let mut res = 1u64;
    base %= m;
    while exp > 0 {
        if (exp & 1) == 1 {
            res = ((res as u128 * base as u128) % m as u128) as u64;
        }
        base = ((base as u128 * base as u128) % m as u128) as u64;
        exp >>= 1;
    }
    res
}

fn legendre(a: u64, p: u64) -> i64 {
    let r = mod_pow(a % p, (p - 1) / 2, p);
    if r == 0 { 0 } else if r == 1 { 1 } else { -1 }
}

fn is_prime(n: u64) -> bool {
    if n < 2 { return false; }
    let mut d = 2u64;
    while d * d <= n {
        if n % d == 0 { return false; }
        d += 1;
    }
    true
}

fn main() {
    println!("=== WAVE-8 #8 ORACLE: GAUSS QUADRATIC RECIPROCITY, EULER CRITERION & NON-RESIDUE WALL ===");
    // 1. Exhaustive Gauss Quadratic Reciprocity over ALL distinct odd prime pairs (p, q) < 200:
    // (p/q) * (q/p) == (-1)^(((p-1)/2) * ((q-1)/2))!
    let primes: Vec<u64> = (3..200u64).filter(|&n| is_prime(n)).collect();
    let mut pairs_checked = 0usize;
    let mut qr_viol = 0usize;
    let mut supp1_viol = 0usize; // (-1/p) == (-1)^((p-1)/2)
    let mut supp2_viol = 0usize; // (2/p) == (-1)^((p^2-1)/8)
    for &p in &primes {
        let e1 = if ((p - 1) / 2) % 2 == 0 { 1 } else { -1 };
        if legendre(p - 1, p) != e1 { supp1_viol += 1; }
        let e2 = if ((p * p - 1) / 8) % 2 == 0 { 1 } else { -1 };
        if legendre(2, p) != e2 { supp2_viol += 1; }
        for &q in &primes {
            if p >= q { continue; }
            pairs_checked += 1;
            let lhs = legendre(p, q) * legendre(q, p);
            let exp_odd = (((p - 1) / 2) * ((q - 1) / 2)) % 2 == 1;
            let rhs = if exp_odd { -1 } else { 1 };
            if lhs != rhs { qr_viol += 1; }
        }
    }
    println!(
        "[1] Exhaustive Gauss Quadratic Reciprocity (all {} odd prime pairs < 200): QR_viol={} | First-Supp(-1/p)_viol={} | Second-Supp(2/p)_viol={} (100% exact!)",
        pairs_checked, qr_viol, supp1_viol, supp2_viol
    );

    // 2. Exact Legendre Multiplicativity & Exact Half-QR Split in F_101:
    // Exactly (101 - 1)/2 = 50 quadratic residues and 50 non-residues!
    let p = 101u64;
    let mut qr_cnt = 0usize;
    let mut qnr_cnt = 0usize;
    let mut mul_viol = 0usize;
    for a in 1..p {
        let la = legendre(a, p);
        if la == 1 { qr_cnt += 1; } else if la == -1 { qnr_cnt += 1; }
        for b in 1..p {
            if legendre((a * b) % p, p) != la * legendre(b, p) {
                mul_viol += 1;
            }
        }
    }
    println!(
        "[2] F_101 Quadratic Residue Partition & Multiplicativity: QR={}, QNR={} (exact 50/50 split) | multiplicativity viol={}/10000",
        qr_cnt, qnr_cnt, mul_viol
    );

    // 3. Honest Composite Jacobi-Symbol Trap & Non-Residue Wall:
    // For composite n = 15 = 3 * 5, a = 2 has Jacobi (2/15) = (2/3)(2/5) = (-1)(-1) = +1,
    // YET x^2 == 2 (mod 15) has ZERO solutions! (Jacobi = +1 does NOT imply quadratic residue for composite n!)
    let j_2_15 = legendre(2, 3) * legendre(2, 5);
    let mut sols_mod15 = 0usize;
    for x in 0..15u64 {
        if (x * x) % 15 == 2 {
            sols_mod15 += 1;
        }
    }
    println!(
        "[3] Honest Composite Jacobi Trap (n=15=3*5, a=2): Jacobi (2/15)=(2/3)(2/5)=({})*({})={} YET x^2 == 2 (mod 15) has {} solutions!",
        legendre(2, 3), legendre(2, 5), j_2_15, sols_mod15
    );
}
