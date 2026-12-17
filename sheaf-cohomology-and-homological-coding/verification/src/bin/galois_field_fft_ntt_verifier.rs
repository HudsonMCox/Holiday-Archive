// Pure-Rust exact numerical oracle for Wave-14 Batch 2 (Suite 162):
// Exact Number-Theoretic Transform (NTT) over F_998244353, Finite-Field Parseval & Non-NTT Prime Wall
// Zero external crates; compiles with `rustc -O`.

const MOD: u64 = 998_244_353; // 119 * 2^23 + 1
const PRIM_ROOT: u64 = 3;

fn mod_pow(mut base: u64, mut exp: u64, m: u64) -> u64 {
    let mut res = 1u64;
    base %= m;
    while exp > 0 {
        if exp & 1 == 1 {
            res = ((res as u128 * base as u128) % m as u128) as u64;
        }
        base = ((base as u128 * base as u128) % m as u128) as u64;
        exp >>= 1;
    }
    res
}

fn ntt(a: &mut [u64], invert: bool) {
    let n = a.len();
    let mut j = 0usize;
    for i in 1..n {
        let mut bit = n >> 1;
        while j & bit != 0 {
            j ^= bit;
            bit >>= 1;
        }
        j ^= bit;
        if i < j {
            a.swap(i, j);
        }
    }
    let mut len = 2usize;
    while len <= n {
        let mut wlen = mod_pow(PRIM_ROOT, (MOD - 1) / (len as u64), MOD);
        if invert {
            wlen = mod_pow(wlen, MOD - 2, MOD);
        }
        for i in (0..n).step_by(len) {
            let mut w = 1u64;
            for k in 0..(len / 2) {
                let u = a[i + k];
                let v = ((a[i + k + len / 2] as u128 * w as u128) % MOD as u128) as u64;
                a[i + k] = if u + v >= MOD { u + v - MOD } else { u + v };
                a[i + k + len / 2] = if u >= v { u - v } else { u + MOD - v };
                w = ((w as u128 * wlen as u128) % MOD as u128) as u64;
            }
        }
        len <<= 1;
    }
    if invert {
        let inv_n = mod_pow(n as u64, MOD - 2, MOD);
        for x in a.iter_mut() {
            *x = ((*x as u128 * inv_n as u128) % MOD as u128) as u64;
        }
    }
}

fn main() {
    // 1. Verify exact primitive 256th root of unity omega in F_998244353:
    // omega^256 == 1 and omega^128 == MOD - 1 == -1
    let n = 256usize;
    let omega = mod_pow(PRIM_ROOT, (MOD - 1) / (n as u64), MOD);
    let w_n = mod_pow(omega, n as u64, MOD);
    let w_half = mod_pow(omega, (n / 2) as u64, MOD);
    assert_eq!(w_n, 1);
    assert_eq!(w_half, MOD - 1);

    // 2. Exact O(N log N) NTT cyclic convolution vs O(N^2) schoolbook convolution for N = 256
    let mut a = vec![0u64; n];
    let mut b = vec![0u64; n];
    for i in 0..n {
        a[i] = ((i * i + 7 * i + 13) as u64) % 1000;
        b[i] = ((3 * i * i + 5 * i + 19) as u64) % 1000;
    }
    let mut school = vec![0u64; n];
    for i in 0..n {
        for j in 0..n {
            let idx = (i + j) % n;
            let prod = ((a[i] as u128 * b[j] as u128) % MOD as u128) as u64;
            school[idx] = (school[idx] + prod) % MOD;
        }
    }
    let mut fa = a.clone();
    let mut fb = b.clone();
    ntt(&mut fa, false);
    ntt(&mut fb, false);
    let mut fc = vec![0u64; n];
    for i in 0..n {
        fc[i] = ((fa[i] as u128 * fb[i] as u128) % MOD as u128) as u64;
    }
    ntt(&mut fc, true);

    let mut conv_mismatches = 0usize;
    for i in 0..n {
        if fc[i] != school[i] {
            conv_mismatches += 1;
        }
    }

    // 3. Exact Finite-Field Parseval Identity:
    // sum_{k=0}^{N-1} fa[k] * fa[(N-k) % N] == N * sum_{j=0}^{N-1} a[j]^2 (mod MOD)
    let mut lhs_parseval = 0u64;
    let mut rhs_parseval = 0u64;
    for k in 0..n {
        let mk = (n - k) % n;
        let term = ((fa[k] as u128 * fa[mk] as u128) % MOD as u128) as u64;
        lhs_parseval = (lhs_parseval + term) % MOD;
        let sq = ((a[k] as u128 * a[k] as u128) % MOD as u128) as u64;
        rhs_parseval = (rhs_parseval + sq) % MOD;
    }
    rhs_parseval = ((rhs_parseval as u128 * n as u128) % MOD as u128) as u64;
    assert_eq!(lhs_parseval, rhs_parseval);

    // 4. Honest Failure Wall A: Non-NTT-Friendly Prime q = 1_000_000_007
    // q - 1 = 2 * 500_000_003 => 2-adic valuation v_2(q - 1) = 1 => NO 4th root of unity exists!
    let bad_q = 1_000_000_007u64;
    let v2_good = (MOD - 1).trailing_zeros(); // 23
    let v2_bad = (bad_q - 1).trailing_zeros(); // 1
    // Verify -1 is a quadratic non-residue mod bad_q via Euler's criterion: (-1)^((q-1)/2) == q - 1 == -1!
    let euler_neg1 = mod_pow(bad_q - 1, (bad_q - 1) / 2, bad_q);
    assert_eq!(v2_good, 23);
    assert_eq!(v2_bad, 1);
    assert_eq!(euler_neg1, bad_q - 1);

    // 5. Honest Failure Wall B: Cyclic Wrap-Around Aliasing when deg(A) + deg(B) >= N
    // For length-256 linear polynomial multiplication of two degree-255 polynomials, cyclic NTT wraps x^256 -> 1:
    // linear_sum_c0 = a[0]*b[0] = 13*19 = 247, whereas cyclic fc[0] includes all wrapped cross terms!
    let linear_c0 = a[0] * b[0];
    let cyclic_c0 = fc[0];
    assert_ne!(linear_c0, cyclic_c0);
    assert_eq!(conv_mismatches, 0);

    println!(
        "GALOIS_FIELD_FFT_NTT_ORACLE PASS | mod={} omega256={} w_half_is_neg1={} conv_mismatches={}/256 parseval_match={} | WALL_NON_NTT_PRIME v2_good={} v2_bad={} bad_q_euler_neg1_is_neg1={} | WALL_CYCLIC_ALIAS linear_c0={} cyclic_c0={}",
        MOD, omega, w_half == MOD - 1, conv_mismatches, lhs_parseval == rhs_parseval,
        v2_good, v2_bad, euler_neg1 == bad_q - 1, linear_c0, cyclic_c0
    );
}
