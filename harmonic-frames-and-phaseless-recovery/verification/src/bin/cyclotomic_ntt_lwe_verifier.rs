// Stage 1 (Round 3) — Exact Rust Oracle for Cyclotomic Ring-LWE Ideal-Lattice Geometry,
// Negacyclic Number-Theoretic Transforms over Z_q[x]/(x^N + 1) (q = 12289, 3329, 8380417),
// Exact Montgomery/Barrett Modular Reduction, and Micciancio-Peikert Base-b Gadget Decomposition.
//
// Strictly ZERO twistor theory. Pure Rust std (`rustc -O`).

use std::time::Instant;

const Q_12289: u64 = 12289;
const Q_KYBER: u64 = 3329;
const Q_DILITHIUM: u64 = 8380417;

struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Self {
        Self(seed)
    }
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    /// Centered binomial noise CBD_eta in [-eta, eta] (standard Ring-LWE discrete sub-Gaussian).
    fn next_cbd(&mut self, eta: usize) -> i64 {
        let mut a = 0i64;
        let mut b = 0i64;
        let bits = self.next_u64();
        for i in 0..eta {
            a += ((bits >> i) & 1) as i64;
            b += ((bits >> (i + eta)) & 1) as i64;
        }
        a - b
    }
}

fn mod_pow(mut base: u64, mut exp: u64, q: u64) -> u64 {
    let mut acc = 1u64;
    base %= q;
    while exp > 0 {
        if (exp & 1) == 1 {
            acc = ((acc as u128 * base as u128) % (q as u128)) as u64;
        }
        base = ((base as u128 * base as u128) % (q as u128)) as u64;
        exp >>= 1;
    }
    acc
}

fn mod_inv(a: u64, q: u64) -> u64 {
    mod_pow(a, q - 2, q)
}

/// Montgomery arithmetic context for odd modulus q with R = 2^32.
struct MontCtx {
    q: u64,
    q_prime: u64, // -q^{-1} mod 2^32
    r2_mod_q: u64,
}

impl MontCtx {
    fn new(q: u64) -> Self {
        // Newton iteration for q^{-1} mod 2^32
        let mut inv = 1u64;
        for _ in 0..5 {
            inv = inv.wrapping_mul(2u64.wrapping_sub(q.wrapping_mul(inv)));
        }
        let q_prime = inv.wrapping_neg() & 0xFFFF_FFFF;
        let r_mod_q = ((1u128 << 32) % (q as u128)) as u64;
        let r2_mod_q = ((r_mod_q as u128 * r_mod_q as u128) % (q as u128)) as u64;
        Self { q, q_prime, r2_mod_q }
    }

    #[inline]
    fn reduce(&self, t: u64) -> u64 {
        let m = (t & 0xFFFF_FFFF).wrapping_mul(self.q_prime) & 0xFFFF_FFFF;
        let u = (t + m * self.q) >> 32;
        if u >= self.q { u - self.q } else { u }
    }

    #[inline]
    fn to_mont(&self, a: u64) -> u64 {
        self.reduce((a % self.q) * self.r2_mod_q)
    }

    #[inline]
    fn mul(&self, a_m: u64, b_m: u64) -> u64 {
        self.reduce(a_m * b_m)
    }

    #[inline]
    fn from_mont(&self, a_m: u64) -> u64 {
        self.reduce(a_m)
    }
}

/// Exact O(N^2) schoolbook negacyclic multiplication in Z_q[x]/(x^N + 1).
fn negacyclic_schoolbook(a: &[u64], b: &[u64], q: u64) -> Vec<u64> {
    let n = a.len();
    let mut out = vec![0i128; n];
    for i in 0..n {
        let ai = a[i] as i128;
        for j in 0..n {
            let prod = ai * (b[j] as i128);
            let idx = i + j;
            if idx < n {
                out[idx] += prod;
            } else {
                out[idx - n] -= prod;
            }
        }
    }
    let qi = q as i128;
    out.into_iter().map(|v| (((v % qi) + qi) % qi) as u64).collect()
}

/// Exact O(N^2) cyclic multiplication in Z_q[x]/(x^N - 1) (control showing cyclic != negacyclic!).
fn cyclic_schoolbook(a: &[u64], b: &[u64], q: u64) -> Vec<u64> {
    let n = a.len();
    let mut out = vec![0u128; n];
    for i in 0..n {
        let ai = a[i] as u128;
        for j in 0..n {
            out[(i + j) % n] += ai * (b[j] as u128);
        }
    }
    out.into_iter().map(|v| (v % (q as u128)) as u64).collect()
}

/// Precomputed Negacyclic Cooley-Tukey / Gentleman-Sande NTT Engine with Montgomery Reduction.
struct NegacyclicNtt {
    n: usize,
    q: u64,
    mont: MontCtx,
    psi_pows_m: Vec<u64>,
    psi_inv_pows_m: Vec<u64>,
    omega_pows_m: Vec<u64>,
    omega_inv_pows_m: Vec<u64>,
    n_inv_m: u64,
}

impl NegacyclicNtt {
    fn new(n: usize, q: u64, prim_root_g: u64) -> Self {
        assert!(n.is_power_of_two());
        assert_eq!((q - 1) % ((2 * n) as u64), 0);
        let mont = MontCtx::new(q);
        let psi = mod_pow(prim_root_g, (q - 1) / ((2 * n) as u64), q);
        assert_eq!(mod_pow(psi, n as u64, q), q - 1, "psi^N must equal -1 mod q");
        let psi_inv = mod_inv(psi, q);
        let omega = (psi * psi) % q;
        let omega_inv = mod_inv(omega, q);

        let mut psi_pows_m = vec![0u64; n];
        let mut psi_inv_pows_m = vec![0u64; n];
        let mut omega_pows_m = vec![0u64; n];
        let mut omega_inv_pows_m = vec![0u64; n];
        let mut p = 1u64;
        let mut pi = 1u64;
        let mut w = 1u64;
        let mut wi = 1u64;
        for i in 0..n {
            psi_pows_m[i] = mont.to_mont(p);
            psi_inv_pows_m[i] = mont.to_mont(pi);
            omega_pows_m[i] = mont.to_mont(w);
            omega_inv_pows_m[i] = mont.to_mont(wi);
            p = (p * psi) % q;
            pi = (pi * psi_inv) % q;
            w = (w * omega) % q;
            wi = (wi * omega_inv) % q;
        }
        let n_inv_m = mont.to_mont(mod_inv(n as u64, q));
        Self {
            n,
            q,
            mont,
            psi_pows_m,
            psi_inv_pows_m,
            omega_pows_m,
            omega_inv_pows_m,
            n_inv_m,
        }
    }

    fn bit_reverse(a: &mut [u64]) {
        let n = a.len();
        let mut j = 0usize;
        for i in 1..n {
            let mut bit = n >> 1;
            while (j & bit) != 0 {
                j ^= bit;
                bit >>= 1;
            }
            j ^= bit;
            if i < j {
                a.swap(i, j);
            }
        }
    }

    /// Forward twisted Cooley-Tukey NTT (output in Montgomery domain).
    fn forward_mont(&self, poly: &[u64]) -> Vec<u64> {
        let n = self.n;
        let q = self.q;
        let mut a = vec![0u64; n];
        for i in 0..n {
            a[i] = self.mont.mul(self.mont.to_mont(poly[i]), self.psi_pows_m[i]);
        }
        Self::bit_reverse(&mut a);
        let mut len = 2usize;
        while len <= n {
            let half = len >> 1;
            let step = n / len;
            for start in (0..n).step_by(len) {
                let mut w_idx = 0usize;
                for j in 0..half {
                    let u = a[start + j];
                    let v = self.mont.mul(a[start + j + half], self.omega_pows_m[w_idx]);
                    let s = u + v;
                    a[start + j] = if s >= q { s - q } else { s };
                    a[start + j + half] = if u >= v { u - v } else { u + q - v };
                    w_idx += step;
                }
            }
            len <<= 1;
        }
        a
    }

    /// Inverse Gentleman-Sande / Cooley-Tukey untwisted NTT (returns standard residues mod q).
    fn inverse_from_mont(&self, hat: &[u64]) -> Vec<u64> {
        let n = self.n;
        let q = self.q;
        let mut a = hat.to_vec();
        Self::bit_reverse(&mut a);
        let mut len = 2usize;
        while len <= n {
            let half = len >> 1;
            let step = n / len;
            for start in (0..n).step_by(len) {
                let mut w_idx = 0usize;
                for j in 0..half {
                    let u = a[start + j];
                    let v = self.mont.mul(a[start + j + half], self.omega_inv_pows_m[w_idx]);
                    let s = u + v;
                    a[start + j] = if s >= q { s - q } else { s };
                    a[start + j + half] = if u >= v { u - v } else { u + q - v };
                    w_idx += step;
                }
            }
            len <<= 1;
        }
        let mut out = vec![0u64; n];
        for i in 0..n {
            let scaled = self.mont.mul(a[i], self.n_inv_m);
            let untwisted = self.mont.mul(scaled, self.psi_inv_pows_m[i]);
            out[i] = self.mont.from_mont(untwisted);
        }
        out
    }

    fn mul_negacyclic(&self, a: &[u64], b: &[u64]) -> Vec<u64> {
        let ha = self.forward_mont(a);
        let hb = self.forward_mont(b);
        let mut hc = vec![0u64; self.n];
        for i in 0..self.n {
            hc[i] = self.mont.mul(ha[i], hb[i]);
        }
        self.inverse_from_mont(&hc)
    }
}

/// Center residue mod q into (-q/2, q/2].
#[inline]
fn center_mod(x: u64, q: u64) -> i64 {
    let half = (q / 2) as i64;
    let xi = (x % q) as i64;
    if xi > half { xi - (q as i64) } else { xi }
}

/// Balanced Micciancio-Peikert base-b gadget decomposition of centered x in (-q/2, q/2].
fn gadget_decompose_balanced(mut x: i64, base_b: i64, digits: usize) -> Vec<i64> {
    let mut out = vec![0i64; digits];
    let half = base_b / 2;
    for k in 0..digits {
        let mut rem = x.rem_euclid(base_b);
        if rem > half {
            rem -= base_b;
        }
        out[k] = rem;
        x = (x - rem) / base_b;
    }
    out
}

fn main() {
    println!("=== STAGE 1 (ROUND 3): CYCLOTOMIC RING-LWE, NEGACYCLIC NTT & GADGET ORACLE ===");

    // 1. Verify primitive 2N-th roots for Kyber (q=3329), Dilithium (q=8380417), and q=12289
    let psi_kyber = mod_pow(17, 1, Q_KYBER); // 17^128 == -1 mod 3329 (N=128)
    let psi_dilithium = mod_pow(1753, 1, Q_DILITHIUM); // 1753^256 == -1 mod 8380417 (N=256)
    let psi_12289_n1024 = mod_pow(11, (Q_12289 - 1) / 2048, Q_12289);
    println!(
        "[0] PRIMITIVE 2N-TH ROOTS: Kyber(3329,N=128) 17^128={} | Dilithium(8380417,N=256) 1753^256={} | q=12289(N=1024) psi={} psi^1024={}",
        mod_pow(psi_kyber, 128, Q_KYBER),
        mod_pow(psi_dilithium, 256, Q_DILITHIUM),
        psi_12289_n1024,
        mod_pow(psi_12289_n1024, 1024, Q_12289),
    );
    assert_eq!(mod_pow(psi_kyber, 128, Q_KYBER), Q_KYBER - 1);
    assert_eq!(mod_pow(psi_dilithium, 256, Q_DILITHIUM), Q_DILITHIUM - 1);
    assert_eq!(mod_pow(psi_12289_n1024, 1024, Q_12289), Q_12289 - 1);

    // 2. Head-to-Head Negacyclic NTT vs Schoolbook O(N^2) across N = 256, 512, 1024 (q = 12289)
    println!("\n[1] NEGACYCLIC NTT O(N log N) vs SCHOOLBOOK O(N^2) in Z_12289[x]/(x^N + 1):");
    println!(
        "{:>5} | {:>11} | {:>11} | {:>9} | {:>8} | {:>12}",
        "N", "School(ms)", "NTT(ms)", "Speedup", "BitErrs", "CyclicDiffs"
    );
    let mut rng = Rng::new(0x12289_C7C10);
    for &n in &[256usize, 512, 1024] {
        let ntt = NegacyclicNtt::new(n, Q_12289, 11);
        let a: Vec<u64> = (0..n).map(|_| rng.next_u64() % Q_12289).collect();
        let b: Vec<u64> = (0..n).map(|_| rng.next_u64() % Q_12289).collect();

        let s_reps = if n == 256 { 40 } else if n == 512 { 15 } else { 6 };
        let ts = Instant::now();
        let mut ref_neg = Vec::new();
        for _ in 0..s_reps {
            ref_neg = negacyclic_schoolbook(&a, &b, Q_12289);
        }
        let school_ms = (ts.elapsed().as_secs_f64() * 1000.0) / (s_reps as f64);

        let n_reps = 200usize;
        let tn = Instant::now();
        let mut ntt_neg = Vec::new();
        for _ in 0..n_reps {
            ntt_neg = ntt.mul_negacyclic(&a, &b);
        }
        let ntt_ms = (tn.elapsed().as_secs_f64() * 1000.0) / (n_reps as f64);

        let bit_errs = ref_neg.iter().zip(ntt_neg.iter()).filter(|(x, y)| x != y).count();
        let cyc = cyclic_schoolbook(&a, &b, Q_12289);
        let cyc_diffs = ref_neg.iter().zip(cyc.iter()).filter(|(x, y)| x != y).count();
        assert_eq!(bit_errs, 0);
        println!(
            "{:>5} | {:>11.4} | {:>11.5} | {:>8.1}x | {:>8} | {:>8}/{}",
            n,
            school_ms,
            ntt_ms,
            school_ms / ntt_ms.max(1e-9),
            bit_errs,
            cyc_diffs,
            n
        );
    }

    // 3. Micciancio-Peikert Base-b Gadget Decomposition Noise Collapse vs Naive External Product
    println!("\n[2] MICCIANCIO-PEIKERT BASE-b GADGET DECOMPOSITION vs NAIVE HOMOMORPHIC PRODUCT (N=256, q=12289, q/4=3072):");
    let n = 256usize;
    let q = Q_12289;
    let ntt = NegacyclicNtt::new(n, q, 11);
    let q_quarter = (q / 4) as i64;
    let trials = 40usize;

    for &(base_b, digits) in &[(4i64, 8usize), (8, 5), (16, 4)] {
        let mut naive_max_err = 0i64;
        let mut gadget_max_err = 0i64;
        let mut naive_ok = 0usize;
        let mut gadget_ok = 0usize;

        for _ in 0..trials {
            // Ciphertext component a(x) uniform in Z_q[x]/(x^N + 1)
            let a_poly: Vec<u64> = (0..n).map(|_| rng.next_u64() % q).collect();
            // Fresh LWE noise e_fresh with small CBD_2 coefficients in [-2, 2]
            let e_fresh: Vec<u64> = (0..n)
                .map(|_| (((rng.next_cbd(2) % (q as i64)) + (q as i64)) % (q as i64)) as u64)
                .collect();

            // Naive external product error: a(x) * e_fresh(x) in R_q -> huge O(q) wraparound!
            let naive_prod = ntt.mul_negacyclic(&a_poly, &e_fresh);
            let n_inf = naive_prod.iter().map(|&v| center_mod(v, q).abs()).max().unwrap_or(0);
            if n_inf > naive_max_err {
                naive_max_err = n_inf;
            }
            if n_inf < q_quarter {
                naive_ok += 1;
            }

            // Gadget-decomposed external product error: sum_{k=0}^{ell-1} d_k(x) * e_k(x)
            // where a_i = sum_k b^k d_{i,k} with |d_{i,k}| <= b/2!
            let mut d_polys = vec![vec![0u64; n]; digits];
            for i in 0..n {
                let c = center_mod(a_poly[i], q);
                let digs = gadget_decompose_balanced(c, base_b, digits);
                // Verify exact algebraic reconstruction sum b^k d_k == c!
                let mut recon = 0i64;
                let mut pow = 1i64;
                for k in 0..digits {
                    recon += digs[k] * pow;
                    pow *= base_b;
                    d_polys[k][i] = (((digs[k] % (q as i64)) + (q as i64)) % (q as i64)) as u64;
                }
                assert_eq!(recon, c);
            }
            let mut acc = vec![0i64; n];
            for k in 0..digits {
                let ek: Vec<u64> = (0..n)
                    .map(|_| (((rng.next_cbd(2) % (q as i64)) + (q as i64)) % (q as i64)) as u64)
                    .collect();
                let pk = ntt.mul_negacyclic(&d_polys[k], &ek);
                for i in 0..n {
                    acc[i] += center_mod(pk[i], q);
                }
            }
            let g_inf = acc.iter().map(|&v| v.abs()).max().unwrap_or(0);
            if g_inf > gadget_max_err {
                gadget_max_err = g_inf;
            }
            if g_inf < q_quarter {
                gadget_ok += 1;
            }
        }
        println!(
            "  base_b={:>2} ell={} | Naive max||e||_inf={:>4} (dec_ok={:>2}/{}) | Gadget max||e||_inf={:>4} (dec_ok={:>2}/{}) | NoiseCollapse={:.1}x",
            base_b,
            digits,
            naive_max_err,
            naive_ok,
            trials,
            gadget_max_err,
            gadget_ok,
            trials,
            (naive_max_err as f64) / (gadget_max_err.max(1) as f64)
        );
    }
}
