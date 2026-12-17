// Pure-Rust (-O, zero external crates) exact numerical oracle for:
// Wave-4 #3: Finite-Field Galois Polynomial Algebra, Frobenius Endomorphism (x+y)^p = x^p + y^p,
// Primitive Polynomial LFSR Maximal-Length (2^m - 1) m-Sequences & Reducible Period-Collapse Wall!

fn lfsr_period(deg: usize, taps_mask: u32, init_state: u32) -> usize {
    // Fibonacci LFSR over F_2 with feedback polynomial 1 + sum_{i in taps} x^i
    let mask = (1u32 << deg) - 1;
    let mut st = init_state & mask;
    let start = st;
    for step in 1..=(1usize << deg) {
        let fb = (st & taps_mask).count_ones() & 1;
        st = ((st >> 1) | (fb << (deg - 1))) & mask;
        if st == start {
            return step;
        }
    }
    0
}

fn poly_mul_f2(a: u64, b: u64) -> u64 {
    let mut res = 0u64;
    let mut x = a;
    let mut y = b;
    while y != 0 {
        if y & 1 == 1 { res ^= x; }
        x <<= 1;
        y >>= 1;
    }
    res
}

fn poly_mod_f2(mut a: u64, m: u64) -> u64 {
    let dm = 63 - m.leading_zeros() as i32;
    while a != 0 {
        let da = 63 - a.leading_zeros() as i32;
        if da < dm { break; }
        a ^= m << (da - dm);
    }
    a
}

fn main() {
    println!("=== WAVE-4 #3 ORACLE: GALOIS F_2^m PRIMITIVE LFSR, FROBENIUS & AUTOCORRELATION ===");

    // 1. Exact Maximal-Length m-Sequences for Primitive Polynomials over F_2:
    // deg 5: x^5 + x^2 + 1 -> taps bits 0 and 2 (mask 0b00101 = 5? Wait: shifts right, bit 0 is x^5, bit 3 is x^2 -> mask 0b01001 or standard taps)
    // Test deg 5 (x^5+x^2+1 -> 0b00101), deg 7 (x^7+x+1 -> 0b0000011), deg 10 (x^10+x^3+1 -> 0b0000001001), deg 12 (x^12+x^6+x^4+x+1 -> 0b000001010011)
    let p5 = lfsr_period(5, (1 << 0) | (1 << 2), 1);
    let p7 = lfsr_period(7, (1 << 0) | (1 << 1), 1);
    let p10 = lfsr_period(10, (1 << 0) | (1 << 3), 1);
    let p12 = lfsr_period(12, (1 << 0) | (1 << 1) | (1 << 4) | (1 << 6), 1);
    println!(
        "[1] Primitive LFSR Maximal Periods (2^m - 1): deg5={} (31), deg7={} (127), deg10={} (1023), deg12={} (4095)",
        p5, p7, p10, p12
    );

    // 2. Exact Two-Level Ideal Periodic Autocorrelation of m-Sequence (deg 7, L = 127):
    // R(0) = +127, R(tau) = -1 for EVERY non-zero shift 1 <= tau <= 126 (optimal Welch/Golomb!)
    let mut seq = Vec::with_capacity(127);
    let mut st = 1u32;
    let taps7 = (1u32 << 0) | (1u32 << 1);
    for _ in 0..127 {
        seq.push(if st & 1 == 1 { 1i32 } else { -1i32 });
        let fb = (st & taps7).count_ones() & 1;
        st = ((st >> 1) | (fb << 6)) & 0x7f;
    }
    let r0: i32 = seq.iter().map(|&x| x * x).sum();
    let mut max_off_dev = 0i32;
    for tau in 1..127 {
        let r: i32 = (0..127).map(|i| seq[i] * seq[(i + tau) % 127]).sum();
        max_off_dev = max_off_dev.max((r - (-1)).abs());
    }
    println!(
        "[2] Ideal Golomb Two-Level Autocorrelation (L=127): R(0)=+{} | max |R(tau) - (-1)| across all 126 shifts = {} (exact!)",
        r0, max_off_dev
    );

    // 3. Exact Frobenius Endomorphism (a + b)^2 = a^2 + b^2 in F_{2^8} = F_2[x]/(x^8 + x^4 + x^3 + x + 1) (AES field!)
    let aes_mod = 0x11bu64;
    let mut frob_viol = 0usize;
    for a in 0..256u64 {
        for b in 0..256u64 {
            let lhs = poly_mod_f2(poly_mul_f2(a ^ b, a ^ b), aes_mod);
            let rhs = poly_mod_f2(poly_mul_f2(a, a), aes_mod) ^ poly_mod_f2(poly_mul_f2(b, b), aes_mod);
            if lhs != rhs { frob_viol += 1; }
        }
    }
    // 4. Honest Non-Primitive / Reducible LFSR Collapse Wall: x^7 + x^6 + x^5 + x^4 + x^3 + x^2 + x + 1 = (x^8 - 1)/(x - 1) has period 8 << 127!
    let p7_bad = lfsr_period(7, 0x7f, 1);
    println!(
        "[3] AES F_256 Frobenius Endomorphism (65,536 pairs): violations={} | Honest Reducible deg-7 LFSR Collapse: period={} << 127 ({:.1}x shorter!)",
        frob_viol, p7_bad, 127.0 / (p7_bad as f64)
    );
}
