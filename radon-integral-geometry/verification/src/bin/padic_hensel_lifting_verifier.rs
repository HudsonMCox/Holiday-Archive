// Pure-Rust (-O, zero external crates) exact numerical oracle for:
// Wave-4 #6: p-adic Hensel's Lemma, Quadratic Newton-Hensel Lifting in Z_p (sqrt(2) in Z_7 to 7^8
// precision in 3 steps) & Honest Quadratic Non-Residue Obstruction Wall (sqrt(3) not in Z_7)!

fn mod_inv_u128(a: u128, m: u128) -> u128 {
    // Extended Euclidean algorithm for a^{-1} mod m
    let (mut t, mut new_t) = (0i128, 1i128);
    let (mut r, mut new_r) = (m as i128, (a % m) as i128);
    while new_r != 0 {
        let q = r / new_r;
        let tmp_t = t - q * new_t;
        t = new_t;
        new_t = tmp_t;
        let tmp_r = r - q * new_r;
        r = new_r;
        new_r = tmp_r;
    }
    if t < 0 { t += m as i128; }
    t as u128
}

fn hensel_lift_sqrt(target: u128, p: u128, x0: u128, doublings: usize) -> (u128, u128) {
    // Quadratic Hensel lifting of f(x) = x^2 - target = 0 from mod p to mod p^{2^doublings}:
    // x_{k+1} = x_k - (x_k^2 - target) * (2 x_k)^{-1} mod p^{2^{k+1}}
    let mut x = x0 % p;
    let mut mod_curr = p;
    for _ in 0..doublings {
        let mod_next = mod_curr * mod_curr;
        let fx = (x * x + mod_next - (target % mod_next)) % mod_next;
        let df = (2 * x) % mod_next;
        let inv_df = mod_inv_u128(df, mod_next);
        let step = (fx * inv_df) % mod_next;
        x = (x + mod_next - step) % mod_next;
        mod_curr = mod_next;
    }
    (x, mod_curr)
}

fn main() {
    println!("=== WAVE-4 #6 ORACLE: P-ADIC HENSEL'S LEMMA, QUADRATIC LIFTING & NON-RESIDUE WALL ===");

    // 1. Lift sqrt(2) in Z_7 from x0 = 3 (3^2 = 9 == 2 mod 7) across 3 doublings -> mod 7^8 = 5,764,801!
    let (x7, m7) = hensel_lift_sqrt(2, 7, 3, 3);
    let rem7 = (x7 * x7) % m7;
    // Also lift sqrt(-1) in Z_5 from x0 = 2 (2^2 = 4 == -1 mod 5) across 3 doublings -> mod 5^8 = 390,625!
    let (x5, m5) = hensel_lift_sqrt(390624, 5, 2, 3); // -1 mod 5^8
    let rem5 = (x5 * x5 + 1) % m5;
    println!(
        "[1] Hensel Quadratic Lifting (3 steps -> p^8): sqrt(2) in Z_7 = {} (mod {}): x^2 mod 7^8 = {} (exact 2!) | sqrt(-1) in Z_5 = {} (mod {}): (x^2+1) mod 5^8 = {}",
        x7, m7, rem7, x5, m5, rem5
    );

    // 2. Verify ultrametric strong triangle inequality |x + y|_7 <= max(|x|_7, |y|_7) across 1,000 integer pairs
    let vp = |mut n: i64, p: i64| -> i32 {
        if n == 0 { return 100; }
        n = n.abs();
        let mut v = 0;
        while n % p == 0 { n /= p; v += 1; }
        v
    };
    let mut ultra_viol = 0usize;
    let mut isosceles_strict = 0usize;
    for a in 1..=32i64 {
        for b in 1..=32i64 {
            let va = vp(a, 7);
            let vb = vp(b, 7);
            let vab = vp(a + b, 7);
            if vab < va.min(vb) { ultra_viol += 1; }
            if va != vb && vab != va.min(vb) { isosceles_strict += 1; }
        }
    }
    println!(
        "[2] 7-adic Ultrametric & Isosceles-Triangle Law (1,024 pairs): ultrametric_viol={} | strict_isosceles_viol={}",
        ultra_viol, isosceles_strict
    );

    // 3. Honest Quadratic Non-Residue Wall: x^2 == 3 (mod 7) has ZERO solutions (Legendre (3/7) = -1)!
    let sol_3_mod7 = (0..7u128).filter(|&x| (x * x) % 7 == 3).count();
    let sol_2_mod5 = (0..5u128).filter(|&x| (x * x) % 5 == 2).count();
    println!(
        "[3] Honest Non-Residue Wall: solutions to x^2=3 (mod 7): {} (Legendre=-1!) | solutions to x^2=2 (mod 5): {} (Hensel impossible!)",
        sol_3_mod7, sol_2_mod5
    );
}
