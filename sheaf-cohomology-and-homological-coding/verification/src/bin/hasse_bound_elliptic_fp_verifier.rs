fn mod_pow(mut base: u64, mut exp: u64, m: u64) -> u64 {
    let mut res = 1u64;
    base %= m;
    while exp > 0 {
        if exp & 1 == 1 { res = (res * base) % m; }
        base = (base * base) % m;
        exp >>= 1;
    }
    res
}

fn count_elliptic_y2_x3_minus_x(p: u64) -> u64 {
    // Count projective points on E: y^2 = x^3 - x over F_p (including 1 point at infinity)
    let mut pts = 1u64;
    for x in 0..p {
        let rhs = (x * x % p * x % p + p - x) % p;
        if rhs == 0 {
            pts += 1;
        } else {
            // Euler criterion: rhs^{(p-1)/2} == 1 mod p iff quadratic residue
            if mod_pow(rhs, (p - 1) / 2, p) == 1 {
                pts += 2;
            }
        }
    }
    pts
}

fn main() {
    let primes: [u64; 23] = [
        5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    ];
    let mut hasse_viols = 0usize;
    let mut supersing_viols = 0usize;
    let mut max_ratio = 0.0_f64;

    for &p in &primes {
        let n_pts = count_elliptic_y2_x3_minus_x(p);
        let a_p = (p as i64 + 1) - (n_pts as i64);
        let bound = 2.0 * (p as f64).sqrt();
        let ratio = (a_p.abs() as f64) / bound;
        if ratio > max_ratio { max_ratio = ratio; }
        if (a_p * a_p) as u64 > 4 * p {
            hasse_viols += 1;
        }
        // CM by Z[i]: for every prime p == 3 (mod 4), E is supersingular => a_p == 0 identically!
        if p % 4 == 3 && a_p != 0 {
            supersing_viols += 1;
        }
    }

    // Specific famous check: p = 97 => 97 = 9^2 + 4^2, a_97 = 18 => 18^2 = 324 <= 4*97 = 388!
    let n97 = count_elliptic_y2_x3_minus_x(97);
    let a97 = 98i64 - (n97 as i64);

    // Honest Failure Wall: Higher-genus hyperelliptic curve C: y^2 = x^17 - x + 1 over F_17 (genus g = 8)
    // By Fermat's Little Theorem, x^17 - x = 0 for EVERY x in F_17, so y^2 = 1 has 2 solutions for all 17 x!
    // Total projective points = 2 * 17 + 1 = 35 => |a_17| = |18 - 35| = 17 > 2 * sqrt(17) = 8.2462!
    let p_wall = 17u64;
    let mut wall_pts = 1u64; // point at infinity
    for x in 0..p_wall {
        let rhs = (mod_pow(x, 17, p_wall) + p_wall - x + 1) % p_wall;
        if rhs == 0 {
            wall_pts += 1;
        } else if mod_pow(rhs, (p_wall - 1) / 2, p_wall) == 1 {
            wall_pts += 2;
        }
    }
    let wall_trace = ((p_wall as i64 + 1) - (wall_pts as i64)).abs(); // 17
    let wall_g1_ratio = (wall_trace as f64) / (2.0 * (p_wall as f64).sqrt()); // 17 / 8.2462 = 2.0616x!

    println!(
        "HASSE_BOUND_ORACLE: primes=23 hasse_viols={} ss_viols={} max_ratio={:.6} a97={} wall_pts={} wall_trace={} wall_g1_ratio={:.4}",
        hasse_viols, supersing_viols, max_ratio, a97, wall_pts, wall_trace, wall_g1_ratio
    );

    assert_eq!(hasse_viols, 0);
    assert_eq!(supersing_viols, 0);
    assert!(max_ratio < 1.0);
    assert_eq!(a97.abs(), 18);
    assert_eq!(wall_pts, 35);
    assert_eq!(wall_trace, 17);
    assert!(wall_g1_ratio > 2.06);
    println!("HASSE_BOUND_ELLIPTIC_FP_ORACLE_PASS");
}
