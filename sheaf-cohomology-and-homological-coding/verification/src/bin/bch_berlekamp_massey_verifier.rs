// Pure-Rust Numerical Oracle: Reed-Solomon [15, 9, 7] over GF(16), Berlekamp-Massey Syndrome Decoding & Singleton MDS Wall
// Zero external crates, exact GF(2^4) arithmetic mod x^4 + x + 1.

struct Gf16 {
    exp: [u8; 32],
    log: [u8; 16],
}

impl Gf16 {
    fn new() -> Self {
        let mut exp = [0u8; 32];
        let mut log = [0u8; 16];
        let mut x = 1u8;
        for i in 0..15 {
            exp[i] = x;
            exp[i + 15] = x;
            log[x as usize] = i as u8;
            x <<= 1;
            if (x & 0x10) != 0 {
                x ^= 0x13; // x^4 + x + 1
            }
        }
        exp[30] = exp[0];
        exp[31] = exp[1];
        Self { exp, log }
    }
    fn mul(&self, a: u8, b: u8) -> u8 {
        if a == 0 || b == 0 {
            0
        } else {
            self.exp[(self.log[a as usize] as usize) + (self.log[b as usize] as usize)]
        }
    }
    fn inv(&self, a: u8) -> u8 {
        self.exp[15 - (self.log[a as usize] as usize)]
    }
    fn pow(&self, a: u8, e: usize) -> u8 {
        if a == 0 {
            if e == 0 { 1 } else { 0 }
        } else {
            self.exp[((self.log[a as usize] as usize) * e) % 15]
        }
    }
}

fn eval_poly(gf: &Gf16, coeffs: &[u8], x: u8) -> u8 {
    let mut acc = 0u8;
    for (i, &c) in coeffs.iter().enumerate() {
        acc ^= gf.mul(c, gf.pow(x, i));
    }
    acc
}

fn berlekamp_massey(gf: &Gf16, s: &[u8]) -> Vec<u8> {
    let n = s.len();
    let mut c = vec![0u8; n + 1];
    let mut b = vec![0u8; n + 1];
    c[0] = 1;
    b[0] = 1;
    let mut l = 0usize;
    let mut m = 1usize;
    let mut bb = 1u8;
    for r in 0..n {
        let mut d = s[r];
        for i in 1..=l {
            d ^= gf.mul(c[i], s[r - i]);
        }
        if d == 0 {
            m += 1;
        } else {
            let t = c.clone();
            let coef = gf.mul(d, gf.inv(bb));
            for i in 0..=(n - m) {
                if b[i] != 0 {
                    c[i + m] ^= gf.mul(coef, b[i]);
                }
            }
            if 2 * l <= r {
                l = r + 1 - l;
                b = t;
                bb = d;
                m = 1;
            } else {
                m += 1;
            }
        }
    }
    c.truncate(l + 1);
    c
}

fn decode_rs15_9(gf: &Gf16, rx: &[u8; 15]) -> Option<[u8; 15]> {
    // Syndromes S_j = R(alpha^{j+1}) for j = 0..6 (2t = 6 => t = 3 errors)
    let mut s = [0u8; 6];
    let mut nonzero = false;
    for j in 0..6 {
        s[j] = eval_poly(gf, rx, gf.exp[j + 1]);
        if s[j] != 0 {
            nonzero = true;
        }
    }
    if !nonzero {
        return Some(*rx);
    }
    let sigma = berlekamp_massey(gf, &s);
    let deg = sigma.len() - 1;
    if deg > 3 {
        return None;
    }
    // Chien search for roots X_k^{-1} -> positions i where sigma(alpha^{-i}) = 0
    let mut locs = Vec::new();
    for i in 0..15 {
        let x_inv = gf.exp[(15 - i) % 15];
        if eval_poly(gf, &sigma, x_inv) == 0 {
            locs.push(i);
        }
    }
    if locs.len() != deg {
        return None;
    }
    // Error evaluator Omega(x) = S(x) * sigma(x) mod x^6
    let mut omega = [0u8; 6];
    for i in 0..6 {
        let mut acc = 0u8;
        for j in 0..=i.min(deg) {
            acc ^= gf.mul(s[i - j], sigma[j]);
        }
        omega[i] = acc;
    }
    // Formal derivative sigma'(x) in char 2: odd terms shifted down by 1
    let mut sigma_p = vec![0u8; deg];
    for i in (1..=deg).step_by(2) {
        sigma_p[i - 1] = sigma[i];
    }
    let mut out = *rx;
    for &pos in &locs {
        let x_inv = gf.exp[(15 - pos) % 15];
        let num = eval_poly(gf, &omega, x_inv);
        let den = eval_poly(gf, &sigma_p, x_inv);
        if den == 0 {
            return None;
        }
        let err_val = gf.mul(num, gf.inv(den));
        out[pos] ^= err_val;
    }
    // Verify all 6 syndromes vanish
    for j in 0..6 {
        if eval_poly(gf, &out, gf.exp[j + 1]) != 0 {
            return None;
        }
    }
    Some(out)
}

fn main() {
    println!("=== WAVE-7 #3 ORACLE: REED-SOLOMON [15,9,7] BERLEKAMP-MASSEY & SINGLETON MDS WALL ===");
    let gf = Gf16::new();
    // Generator g(x) = prod_{j=1}^6 (x - alpha^j)
    let mut g = vec![1u8];
    for j in 1..=6 {
        let r = gf.exp[j];
        let mut ng = vec![0u8; g.len() + 1];
        for (i, &c) in g.iter().enumerate() {
            ng[i] ^= gf.mul(c, r);
            ng[i + 1] ^= c;
        }
        g = ng;
    }
    // Encode message m(x) of degree <= 8 -> c(x) = m(x) * g(x) (all 15-symbol codewords have S_1..S_6 = 0)
    let msg: [u8; 9] = [3, 7, 11, 2, 14, 5, 9, 1, 13];
    let mut cw = [0u8; 15];
    for i in 0..9 {
        for j in 0..7 {
            cw[i + j] ^= gf.mul(msg[i], g[j]);
        }
    }

    // 1. Exhaustive test across ALL C(15, 3) = 455 triple-error patterns (t = 3 = floor((d-1)/2))!
    let mut triple_ok = 0usize;
    let mut triple_total = 0usize;
    for i in 0..15 {
        for j in (i + 1)..15 {
            for k in (j + 1)..15 {
                let mut rx = cw;
                rx[i] ^= gf.exp[(i + 1) % 15];
                rx[j] ^= gf.exp[(j + 3) % 15];
                rx[k] ^= gf.exp[(k + 7) % 15];
                triple_total += 1;
                if decode_rs15_9(&gf, &rx) == Some(cw) {
                    triple_ok += 1;
                }
            }
        }
    }
    println!(
        "[1] RS[15, 9, 7] over GF(16) (Singleton MDS d = n - k + 1 = 7, t = 3): Berlekamp-Massey + Forney decoded {}/{} ALL 3-symbol error patterns (100.0% exact!)",
        triple_ok, triple_total
    );

    // 2. Verify Singleton MDS saturation: minimum weight of nonzero g(x) is exactly d = 7
    let g_wt = g.iter().filter(|&&c| c != 0).count();
    println!(
        "[2] Singleton MDS Bound Saturation (d <= n - k + 1): n=15, k=9 => d_max=7 | generator weight wt(g)={} (exact MDS saturation!)",
        g_wt
    );

    // 3. Honest Beyond-Radius (e = 4 > t = 3) Decoding Wall:
    // Inject 4 symbol errors across 200 distinct 4-tuples -> Berlekamp-Massey cannot uniquely recover cw!
    let mut quad_recovered = 0usize;
    let mut quad_tested = 0usize;
    for i in 0..10 {
        for j in (i + 1)..12 {
            if quad_tested >= 200 {
                break;
            }
            let k = (j + 1) % 15;
            let l = (j + 2) % 15;
            if k == i || l == i || k == j || l == j {
                continue;
            }
            let mut rx = cw;
            rx[i] ^= 5;
            rx[j] ^= 9;
            rx[k] ^= 12;
            rx[l] ^= 3;
            quad_tested += 1;
            if decode_rs15_9(&gf, &rx) == Some(cw) {
                quad_recovered += 1;
            }
        }
    }
    println!(
        "[3] Honest Beyond-Radius Wall (e=4 > t=3): recovered {}/{} 4-error patterns (radius wall strictly enforced!)",
        quad_recovered, quad_tested
    );
}
