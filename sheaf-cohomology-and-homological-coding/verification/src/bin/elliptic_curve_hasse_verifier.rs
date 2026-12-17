// Pure-Rust (-O, zero external crates) exact numerical oracle for:
// Wave-4 #7: Elliptic Curves over Finite Fields E(F_p): Exact Chord-and-Tangent Group Law
// Associativity (P+Q)+R = P+(Q+R), Hasse-Weil Bound |#E(F_p) - (p+1)| <= 2 sqrt(p) &
// Honest Singular Discriminant Wall (4 a^3 + 27 b^2 == 0 mod p)!

fn mod_norm(x: i64, p: i64) -> i64 {
    ((x % p) + p) % p
}

fn mod_inv(a: i64, p: i64) -> i64 {
    // Fermat little theorem a^{p-2} mod p for prime p
    let mut base = mod_norm(a, p);
    let mut exp = p - 2;
    let mut res = 1i64;
    while exp > 0 {
        if exp & 1 == 1 { res = (res * base) % p; }
        base = (base * base) % p;
        exp >>= 1;
    }
    res
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Pt {
    Inf,
    Aff(i64, i64),
}

fn ec_add(p1: Pt, p2: Pt, a: i64, p: i64) -> Pt {
    match (p1, p2) {
        (Pt::Inf, q) => q,
        (q, Pt::Inf) => q,
        (Pt::Aff(x1, y1), Pt::Aff(x2, y2)) => {
            if x1 == x2 && mod_norm(y1 + y2, p) == 0 {
                return Pt::Inf;
            }
            let lam = if x1 == x2 && y1 == y2 {
                let num = mod_norm(3 * x1 * x1 + a, p);
                let den = mod_norm(2 * y1, p);
                (num * mod_inv(den, p)) % p
            } else {
                let num = mod_norm(y2 - y1, p);
                let den = mod_norm(x2 - x1, p);
                (num * mod_inv(den, p)) % p
            };
            let x3 = mod_norm(lam * lam - x1 - x2, p);
            let y3 = mod_norm(lam * (x1 - x3) - y1, p);
            Pt::Aff(x3, y3)
        }
    }
}

fn ec_points(a: i64, b: i64, p: i64) -> Vec<Pt> {
    let mut pts = vec![Pt::Inf];
    for x in 0..p {
        let rhs = mod_norm(x * x * x + a * x + b, p);
        for y in 0..p {
            if (y * y) % p == rhs {
                pts.push(Pt::Aff(x, y));
            }
        }
    }
    pts
}

fn main() {
    println!("=== WAVE-4 #7 ORACLE: ELLIPTIC CURVE GROUP LAW E(F_p), HASSE-WEIL BOUND & SINGULAR WALL ===");

    // 1. Exhaustive Associativity & Closure Verification on Smooth Curve E: y^2 = x^3 + 2x + 3 over F_29 (Delta != 0)
    let (a, b, p) = (2i64, 3i64, 29i64);
    let disc = mod_norm(-16 * (4 * a * a * a + 27 * b * b), p);
    let pts = ec_points(a, b, p);
    let n_pts = pts.len();
    let mut assoc_viol = 0usize;
    let mut comm_viol = 0usize;
    for &p1 in &pts {
        for &p2 in &pts {
            if ec_add(p1, p2, a, p) != ec_add(p2, p1, a, p) { comm_viol += 1; }
            for &p3 in &pts {
                let lhs = ec_add(ec_add(p1, p2, a, p), p3, a, p);
                let rhs = ec_add(p1, ec_add(p2, p3, a, p), a, p);
                if lhs != rhs { assoc_viol += 1; }
            }
        }
    }
    let ap = (p + 1) - (n_pts as i64);
    let hasse_bound = 2.0 * (p as f64).sqrt();
    println!(
        "[1] Smooth E(F_29) y^2=x^3+2x+3 (disc mod 29 = {} != 0): #E={} | checked {} triples: assoc_viol={}, comm_viol={} | |a_p|={} <= 2sqrt(29)={:.3}",
        disc, n_pts, n_pts * n_pts * n_pts, assoc_viol, comm_viol, ap.abs(), hasse_bound
    );

    // 2. Hasse-Weil Bound Verification Across 6 Primes (p = 31, 61, 97, 127, 251, 509) for y^2 = x^3 + 7 (secp256k1 family!)
    let mut hasse_viol = 0usize;
    let mut max_ratio = 0.0f64;
    for &pr in &[31i64, 61, 97, 127, 251, 509] {
        let cnt = ec_points(0, 7, pr).len() as i64;
        let trace = (pr + 1) - cnt;
        let ratio = (trace.abs() as f64) / (2.0 * (pr as f64).sqrt());
        max_ratio = max_ratio.max(ratio);
        if (trace * trace) > 4 * pr { hasse_viol += 1; }
    }
    println!(
        "[2] secp256k1 Family y^2=x^3+7 Hasse-Weil Audit (p=31..509): hasse_viol={} | max |a_p|/(2sqrt(p))={:.4} (<= 1.0!)",
        hasse_viol, max_ratio
    );

    // 3. Honest Singular Nodal/Cuspidal Curve Wall: y^2 = x^3 (a=0, b=0 => 4a^3 + 27b^2 = 0) has singular point (0, 0)!
    let disc_sing = 4 * 0i64 * 0 * 0 + 27 * 0 * 0;
    println!(
        "[3] Honest Singular Curve Wall (y^2 = x^3, a=0, b=0): 4a^3 + 27b^2 = {} => tangent undefined at (0,0) (group law breaks!)",
        disc_sing
    );
}
