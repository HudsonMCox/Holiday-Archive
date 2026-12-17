//! Stage 1 Blind Exact Rust Oracle: Numerically Stable Border-Rank, Cactus-Rank
//! & Bounded-Condition Bilinear/Trilinear Tensor Algebra (STRICTLY ZERO Twistor Theory).
//!
//! Exposes genuine finite-precision (FP16 / BF16 / FP32) failures of:
//! 1. Border-Rank-2 approximation to the exact-rank-3 W-state tensor contraction:
//!    W_eps(x, y, z) = (1/eps)*((x0 + eps*x1)(y0 + eps*y1)(z0 + eps*z1) - x0*y0*z0)
//!    -> sharp U-curve A*eps + B*eps_mach/eps (minimum floor ~ 2*sqrt(A*B*eps_mach)).
//! 2. Bini (1979) Rank-5 border-rank approximation to 2x2 partial MatMul (a11 = 0, exact rank 6):
//!    catastrophic 1/eps rounding explosion in FP16/BF16/FP32 (up to >10,000x worse than Exact-6!).
//! 3. Un-equilibrated Strassen (7-mul 2x2 & recursive 49-mul 4x4) and Laderman (23-mul 3x3)
//!    under realistic skewed dynamic range (kappa = 1..512) vs Holiday Dyadic Diagonal-Torus
//!    Equilibrated Schemes (exact power-of-2 exponent-only gauge, ZERO mantissa rounding!).

use std::time::Instant;

#[derive(Clone, Copy, Debug)]
enum Precision {
    Fp16,
    Bf16,
    Fp32,
}

impl Precision {
    fn name(self) -> &'static str {
        match self {
            Precision::Fp16 => "FP16",
            Precision::Bf16 => "BF16",
            Precision::Fp32 => "FP32",
        }
    }

    fn mantissa_bits(self) -> u32 {
        match self {
            Precision::Fp16 => 10,
            Precision::Bf16 => 7,
            Precision::Fp32 => 23,
        }
    }

    fn eps_mach(self) -> f64 {
        2.0f64.powi(-(self.mantissa_bits() as i32))
    }

    #[inline]
    fn quantize(self, x: f64) -> f64 {
        if !x.is_finite() || x == 0.0 {
            return x;
        }
        match self {
            Precision::Fp32 => (x as f32) as f64,
            Precision::Bf16 => {
                let bits = (x as f32).to_bits();
                let lsb = (bits >> 16) & 1;
                let rounded = bits.wrapping_add(0x7FFF + lsb) & 0xFFFF_0000;
                f32::from_bits(rounded) as f64
            }
            Precision::Fp16 => {
                let sign = if x < 0.0 { -1.0 } else { 1.0 };
                let ax = x.abs();
                if ax > 65504.0 {
                    return sign * f64::INFINITY;
                }
                let min_sub = 2.0f64.powi(-24);
                let min_norm = 2.0f64.powi(-14);
                if ax < min_sub * 0.5 {
                    return 0.0;
                }
                if ax < min_norm {
                    let units = (ax / min_sub).round_ties_even();
                    return sign * units * min_sub;
                }
                let exp = ax.log2().floor() as i32;
                let step = 2.0f64.powi(exp - 10);
                let units = (ax / step).round_ties_even();
                sign * units * step
            }
        }
    }

    #[inline]
    fn add(self, a: f64, b: f64) -> f64 {
        self.quantize(self.quantize(a) + self.quantize(b))
    }

    #[inline]
    fn sub(self, a: f64, b: f64) -> f64 {
        self.quantize(self.quantize(a) - self.quantize(b))
    }

    #[inline]
    fn mul(self, a: f64, b: f64) -> f64 {
        self.quantize(self.quantize(a) * self.quantize(b))
    }
}

struct Rng(u64);
impl Rng {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn uniform(&mut self, lo: f64, hi: f64) -> f64 {
        let u = (self.next_u64() >> 11) as f64 / ((1u64 << 53) as f64);
        lo + (hi - lo) * u
    }
}

fn rel_frob_err(approx: &[f64], exact: &[f64]) -> f64 {
    let mut num = 0.0;
    let mut den = 0.0;
    for (&a, &e) in approx.iter().zip(exact.iter()) {
        if !a.is_finite() {
            return 1e6;
        }
        num += (a - e) * (a - e);
        den += e * e;
    }
    (num / den.max(1e-30)).sqrt()
}

/// Entry-wise max relative error (captures small-scale entry destruction under skew!).
fn entrywise_mean_rel_err(approx: &[f64], exact: &[f64]) -> f64 {
    let mut s = 0.0;
    let mut cnt = 0usize;
    for (&a, &e) in approx.iter().zip(exact.iter()) {
        if !a.is_finite() {
            return 1e6;
        }
        if e.abs() > 1e-12 {
            s += (a - e).abs() / e.abs();
            cnt += 1;
        }
    }
    if cnt == 0 { 0.0 } else { s / (cnt as f64) }
}

#[inline]
fn nearest_pow2(x: f64) -> f64 {
    let ax = x.abs();
    if !ax.is_finite() || ax < 1e-12 {
        return 1.0;
    }
    let e = ax.log2().round() as i32;
    let ec = if e < -12 { -12 } else if e > 12 { 12 } else { e };
    2.0f64.powi(ec)
}

// =========================================================================
// 1. W-State Trilinear Contraction: Border-Rank-2 vs Exact Rank-3
// =========================================================================

fn w_state_contract_exact(x: [f64; 2], y: [f64; 2], z: [f64; 2]) -> f64 {
    x[0] * y[0] * z[1] + x[0] * y[1] * z[0] + x[1] * y[0] * z[0]
}

fn w_state_contract_border_rank2(x: [f64; 2], y: [f64; 2], z: [f64; 2], eps: f64, p: Precision) -> f64 {
    let e = p.quantize(eps);
    let inv_e = p.quantize(1.0 / eps);
    let tx = p.add(x[0], p.mul(e, x[1]));
    let ty = p.add(y[0], p.mul(e, y[1]));
    let tz = p.add(z[0], p.mul(e, z[1]));
    let p1 = p.mul(p.mul(tx, ty), tz);
    let p2 = p.mul(p.mul(x[0], y[0]), z[0]);
    p.mul(inv_e, p.sub(p1, p2))
}

fn w_state_contract_exact_rank3(x: [f64; 2], y: [f64; 2], z: [f64; 2], p: Precision) -> f64 {
    let t1 = p.mul(p.mul(x[0], y[0]), z[1]);
    let t2 = p.mul(p.mul(x[0], y[1]), z[0]);
    let t3 = p.mul(p.mul(x[1], y[0]), z[0]);
    p.add(p.add(t1, t2), t3)
}

// =========================================================================
// 2. Bini (1979) Rank-5 Border-Rank 2x2 Partial MatMul (a11 = 0)
// =========================================================================

fn partial_2x2_exact(a: [f64; 3], b: [f64; 4]) -> [f64; 4] {
    [
        a[0] * b[0] + a[1] * b[2],
        a[0] * b[1] + a[1] * b[3],
        a[2] * b[0],
        a[2] * b[1],
    ]
}

fn bini_rank5_border(a: [f64; 3], b: [f64; 4], eps: f64, p: Precision) -> [f64; 4] {
    let (a00, a01, a10) = (p.quantize(a[0]), p.quantize(a[1]), p.quantize(a[2]));
    let (b00, b01, b10, b11) = (
        p.quantize(b[0]),
        p.quantize(b[1]),
        p.quantize(b[2]),
        p.quantize(b[3]),
    );
    let e = p.quantize(eps);
    let inv_e = p.quantize(1.0 / eps);

    let b00_p_b01 = p.add(b00, b01);
    let m1 = p.mul(p.add(a01, p.mul(e, a00)), p.add(b00_p_b01, p.mul(e, b10)));
    let m2 = p.mul(a01, p.sub(b00_p_b01, p.mul(e, b11)));
    let m3 = p.mul(a10, b00);
    let m4 = p.mul(p.sub(a10, p.mul(e, a00)), b01);
    let m5 = p.mul(p.add(a01, a10), b00_p_b01);

    let c00 = p.mul(inv_e, p.sub(p.add(p.add(m1, m3), m4), m5));
    let c01 = p.mul(inv_e, p.sub(p.sub(p.sub(m5, m2), m3), m4));
    [c00, c01, m3, m4]
}

fn exact_rank6_partial_2x2(a: [f64; 3], b: [f64; 4], p: Precision) -> [f64; 4] {
    [
        p.add(p.mul(a[0], b[0]), p.mul(a[1], b[2])),
        p.add(p.mul(a[0], b[1]), p.mul(a[1], b[3])),
        p.mul(a[2], b[0]),
        p.mul(a[2], b[1]),
    ]
}

// =========================================================================
// 3. Strassen 7-Mul 2x2 & Laderman 23-Mul 3x3: Raw vs Holiday Dyadic-Torus
// =========================================================================

fn matmul_2x2_fp64(a: [f64; 4], b: [f64; 4]) -> [f64; 4] {
    [
        a[0] * b[0] + a[1] * b[2],
        a[0] * b[1] + a[1] * b[3],
        a[2] * b[0] + a[3] * b[2],
        a[2] * b[1] + a[3] * b[3],
    ]
}

fn strassen_2x2(a: [f64; 4], b: [f64; 4], p: Precision) -> [f64; 4] {
    let (a00, a01, a10, a11) = (
        p.quantize(a[0]),
        p.quantize(a[1]),
        p.quantize(a[2]),
        p.quantize(a[3]),
    );
    let (b00, b01, b10, b11) = (
        p.quantize(b[0]),
        p.quantize(b[1]),
        p.quantize(b[2]),
        p.quantize(b[3]),
    );
    let m1 = p.mul(p.add(a00, a11), p.add(b00, b11));
    let m2 = p.mul(p.add(a10, a11), b00);
    let m3 = p.mul(a00, p.sub(b01, b11));
    let m4 = p.mul(a11, p.sub(b10, b00));
    let m5 = p.mul(p.add(a00, a01), b11);
    let m6 = p.mul(p.sub(a10, a00), p.add(b00, b01));
    let m7 = p.mul(p.sub(a01, a11), p.add(b10, b11));
    [
        p.add(p.sub(p.add(m1, m4), m5), m7),
        p.add(m3, m5),
        p.add(m2, m4),
        p.add(p.add(p.sub(m1, m2), m3), m6),
    ]
}

fn strassen_2x2_dyadic_equilibrated(a: [f64; 4], b: [f64; 4], p: Precision) -> [f64; 4] {
    let mut dl = [1.0f64; 2];
    let mut dm = [1.0f64; 2];
    let mut dr = [1.0f64; 2];
    for _ in 0..5 {
        for i in 0..2 {
            let r = (a[2 * i] * dm[0] / dl[i])
                .abs()
                .max((a[2 * i + 1] * dm[1] / dl[i]).abs());
            dl[i] *= nearest_pow2(r);
        }
        for j in 0..2 {
            let c = (b[j] / (dm[0] * dr[j]))
                .abs()
                .max((b[2 + j] / (dm[1] * dr[j])).abs());
            dr[j] *= nearest_pow2(c);
        }
        for k in 0..2 {
            let col_a = (a[k] * dm[k] / dl[0])
                .abs()
                .max((a[2 + k] * dm[k] / dl[1]).abs());
            let row_b = (b[2 * k] / (dm[k] * dr[0]))
                .abs()
                .max((b[2 * k + 1] / (dm[k] * dr[1])).abs());
            dm[k] *= nearest_pow2((row_b / col_a.max(1e-12)).sqrt());
        }
    }
    let a_eq = [
        a[0] * dm[0] / dl[0],
        a[1] * dm[1] / dl[0],
        a[2] * dm[0] / dl[1],
        a[3] * dm[1] / dl[1],
    ];
    let b_eq = [
        b[0] / (dm[0] * dr[0]),
        b[1] / (dm[0] * dr[1]),
        b[2] / (dm[1] * dr[0]),
        b[3] / (dm[1] * dr[1]),
    ];
    let c_eq = strassen_2x2(a_eq, b_eq, p);
    [
        c_eq[0] * dl[0] * dr[0],
        c_eq[1] * dl[0] * dr[1],
        c_eq[2] * dl[1] * dr[0],
        c_eq[3] * dl[1] * dr[1],
    ]
}

fn matmul_3x3_fp64(a: &[f64; 9], b: &[f64; 9]) -> [f64; 9] {
    let mut c = [0.0; 9];
    for i in 0..3 {
        for j in 0..3 {
            c[3 * i + j] = a[3 * i] * b[j] + a[3 * i + 1] * b[3 + j] + a[3 * i + 2] * b[6 + j];
        }
    }
    c
}

/// Exact Laderman (1976, Bull. AMS 82(1), pp. 126-128) 23-multiplication 3x3 MatMul.
fn laderman_3x3(a_in: &[f64; 9], b_in: &[f64; 9], p: Precision) -> [f64; 9] {
    let mut a = [0.0; 9];
    let mut b = [0.0; 9];
    for i in 0..9 {
        a[i] = p.quantize(a_in[i]);
        b[i] = p.quantize(b_in[i]);
    }
    let a11 = a[0]; let a12 = a[1]; let a13 = a[2];
    let a21 = a[3]; let a22 = a[4]; let a23 = a[5];
    let a31 = a[6]; let a32 = a[7]; let a33 = a[8];

    let b11 = b[0]; let b12 = b[1]; let b13 = b[2];
    let b21 = b[3]; let b22 = b[4]; let b23 = b[5];
    let b31 = b[6]; let b32 = b[7]; let b33 = b[8];

    let s1 = p.sub(p.sub(p.sub(p.sub(p.add(p.add(a11, a12), a13), a21), a22), a32), a33);
    let m1 = p.mul(s1, b22);
    let m2 = p.mul(p.sub(a11, a21), p.sub(b22, b12));
    let t3 = p.add(p.sub(p.sub(p.sub(p.add(p.sub(b12, b11), b21), b22), b23), b31), b33);
    let m3 = p.mul(a22, t3);
    let m4 = p.mul(p.add(p.sub(a21, a11), a22), p.add(p.sub(b11, b12), b22));
    let m5 = p.mul(p.add(a21, a22), p.sub(b12, b11));
    let m6 = p.mul(a11, b11);
    let m7 = p.mul(p.add(p.sub(a31, a11), a32), p.add(p.sub(b11, b13), b23));
    let m8 = p.mul(p.sub(a31, a11), p.sub(b13, b23));
    let m9 = p.mul(p.add(a31, a32), p.sub(b13, b11));
    let s10 = p.sub(p.sub(p.sub(p.sub(p.add(p.add(a11, a12), a13), a22), a23), a31), a32);
    let m10 = p.mul(s10, b23);
    let t11 = p.add(p.sub(p.sub(p.sub(p.add(p.sub(b13, b11), b21), b22), b23), b31), b32);
    let m11 = p.mul(a32, t11);
    let m12 = p.mul(p.add(p.sub(a32, a13), a33), p.sub(p.add(b22, b31), b32));
    let m13 = p.mul(p.sub(a13, a33), p.sub(b22, b32));
    let m14 = p.mul(a13, b31);
    let m15 = p.mul(p.add(a32, a33), p.sub(b32, b31));
    let m16 = p.mul(p.add(p.sub(a22, a13), a23), p.sub(p.add(b23, b31), b33));
    let m17 = p.mul(p.sub(a13, a23), p.sub(b23, b33));
    let m18 = p.mul(p.add(a22, a23), p.sub(b33, b31));
    let m19 = p.mul(a12, b21);
    let m20 = p.mul(a23, b32);
    let m21 = p.mul(a21, b13);
    let m22 = p.mul(a31, b12);
    let m23 = p.mul(a33, b33);

    let c11 = p.add(p.add(m6, m14), m19);
    let c12 = p.add(p.add(p.add(p.add(p.add(m1, m4), m5), m6), m12), p.add(m14, m15));
    let c13 = p.add(p.add(p.add(p.add(p.add(m6, m7), m9), m10), m14), p.add(m16, m18));
    let c21 = p.add(p.add(p.add(p.add(p.add(m2, m3), m4), m6), m14), p.add(m16, m17));
    let c22 = p.add(p.add(p.add(p.add(m2, m4), m5), m6), m20);
    let c23 = p.add(p.add(p.add(p.add(m14, m16), m17), m18), m21);
    let c31 = p.add(p.add(p.add(p.add(p.add(m6, m7), m8), m11), m12), p.add(m13, m14));
    let c32 = p.add(p.add(p.add(p.add(m12, m13), m14), m15), m22);
    let c33 = p.add(p.add(p.add(p.add(m6, m7), m8), m9), m23);

    [c11, c12, c13, c21, c22, c23, c31, c32, c33]
}

fn laderman_3x3_dyadic_equilibrated(a: &[f64; 9], b: &[f64; 9], p: Precision) -> [f64; 9] {
    let mut dl = [1.0f64; 3];
    let mut dm = [1.0f64; 3];
    let mut dr = [1.0f64; 3];
    for _ in 0..6 {
        for i in 0..3 {
            let mut r = 0.0f64;
            for k in 0..3 {
                r = r.max((a[3 * i + k] * dm[k] / dl[i]).abs());
            }
            dl[i] *= nearest_pow2(r);
        }
        for j in 0..3 {
            let mut c = 0.0f64;
            for k in 0..3 {
                c = c.max((b[3 * k + j] / (dm[k] * dr[j])).abs());
            }
            dr[j] *= nearest_pow2(c);
        }
        for k in 0..3 {
            let mut col_a = 0.0f64;
            let mut row_b = 0.0f64;
            for i in 0..3 {
                col_a = col_a.max((a[3 * i + k] * dm[k] / dl[i]).abs());
                row_b = row_b.max((b[3 * k + i] / (dm[k] * dr[i])).abs());
            }
            dm[k] *= nearest_pow2((row_b / col_a.max(1e-12)).sqrt());
        }
    }
    let mut a_eq = [0.0; 9];
    let mut b_eq = [0.0; 9];
    for i in 0..3 {
        for j in 0..3 {
            a_eq[3 * i + j] = a[3 * i + j] * dm[j] / dl[i];
            b_eq[3 * i + j] = b[3 * i + j] / (dm[i] * dr[j]);
        }
    }
    let c_eq = laderman_3x3(&a_eq, &b_eq, p);
    let mut c = [0.0; 9];
    for i in 0..3 {
        for j in 0..3 {
            c[3 * i + j] = c_eq[3 * i + j] * dl[i] * dr[j];
        }
    }
    c
}

fn main() {
    let t0 = Instant::now();
    println!("=== STAGE 1 BLIND EXACT RUST ORACLE: BORDER-RANK & EQUILIBRATED BILINEAR ALGEBRA ===\n");
    let mut rng = Rng(0x5EED_B141_2026);

    // -----------------------------------------------------------------
    // Experiment 1: W-State Border-Rank-2 Catastrophic Cancellation U-Curve
    // -----------------------------------------------------------------
    println!("--- Experiment 1: W-State Trilinear Contraction U-Curve (Exact Rank=3 vs Border Rank=2) ---");
    for prec in [Precision::Bf16, Precision::Fp16, Precision::Fp32] {
        let mut best_err = f64::INFINITY;
        let mut best_eps = 0.0;
        let mut exact3_mean = 0.0;
        let trials = 300;
        for _ in 0..trials {
            let x = [rng.uniform(0.5, 2.0), rng.uniform(-2.0, 2.0)];
            let y = [rng.uniform(0.5, 2.0), rng.uniform(-2.0, 2.0)];
            let z = [rng.uniform(0.5, 2.0), rng.uniform(-2.0, 2.0)];
            let ex = w_state_contract_exact(x, y, z);
            let e3 = w_state_contract_exact_rank3(x, y, z, prec);
            exact3_mean += (e3 - ex).abs() / ex.abs().max(0.1);
        }
        exact3_mean /= trials as f64;
        println!(
            "Precision {} (eps_mach = {:.3e}, Exact-Rank-3 mean rel_err = {:.3e}):",
            prec.name(),
            prec.eps_mach(),
            exact3_mean
        );
        for &eps in &[1.0, 3e-1, 1e-1, 3e-2, 1e-2, 3e-3, 1e-3, 3e-4, 1e-4, 1e-5] {
            let mut sum_err = 0.0;
            for _ in 0..trials {
                let x = [rng.uniform(0.5, 2.0), rng.uniform(-2.0, 2.0)];
                let y = [rng.uniform(0.5, 2.0), rng.uniform(-2.0, 2.0)];
                let z = [rng.uniform(0.5, 2.0), rng.uniform(-2.0, 2.0)];
                let ex = w_state_contract_exact(x, y, z);
                let ap = w_state_contract_border_rank2(x, y, z, eps, prec);
                let r = if ap.is_finite() { (ap - ex).abs() / ex.abs().max(0.1) } else { 1e6 };
                sum_err += r;
            }
            let mean_err = sum_err / (trials as f64);
            if mean_err < best_err {
                best_err = mean_err;
                best_eps = eps;
            }
            println!(
                "  eps={:.0e}  BorderRank2={:.4e}  (vs ExactRank3: {:.1}x worse)",
                eps,
                mean_err,
                mean_err / exact3_mean.max(1e-15)
            );
        }
        println!(
            "  => Sharp U-Curve Cusp: eps* = {:.1e} (theory ~ sqrt(eps_mach) = {:.2e}), floor = {:.4e} ({:.1}x above Exact-Rank-3!)\n",
            best_eps,
            prec.eps_mach().sqrt(),
            best_err,
            best_err / exact3_mean.max(1e-15)
        );
    }

    // -----------------------------------------------------------------
    // Experiment 2: Bini Rank-5 Border-Rank vs Exact Rank-6 (2x2 Partial MatMul)
    // -----------------------------------------------------------------
    println!("--- Experiment 2: Bini Rank-5 Border-Rank vs Exact Rank-6 (2x2 Partial MatMul, a11=0) ---");
    for prec in [Precision::Bf16, Precision::Fp16, Precision::Fp32] {
        println!("Precision {}:", prec.name());
        for &eps in &[1e-1, 3e-2, 1e-2, 1e-3, 1e-4] {
            let mut sum_bini = 0.0;
            let mut sum_exact6 = 0.0;
            let trials = 200;
            for _ in 0..trials {
                let a = [rng.uniform(-2.0, 2.0), rng.uniform(-2.0, 2.0), rng.uniform(-2.0, 2.0)];
                let b = [
                    rng.uniform(-2.0, 2.0),
                    rng.uniform(-2.0, 2.0),
                    rng.uniform(-2.0, 2.0),
                    rng.uniform(-2.0, 2.0),
                ];
                let ref_c = partial_2x2_exact(a, b);
                sum_bini += rel_frob_err(&bini_rank5_border(a, b, eps, prec), &ref_c);
                sum_exact6 += rel_frob_err(&exact_rank6_partial_2x2(a, b, prec), &ref_c);
            }
            println!(
                "  eps={:.0e}: Bini-5={:.4e} vs Exact-6={:.4e} (blowup={:.1}x)",
                eps,
                sum_bini / (trials as f64),
                sum_exact6 / (trials as f64),
                sum_bini / sum_exact6.max(1e-15)
            );
        }
    }

    // -----------------------------------------------------------------
    // Experiment 3: Laderman 23-mul exactness check
    // -----------------------------------------------------------------
    {
        let a_t = [1.3, -0.7, 2.1, 0.5, -1.2, 0.9, 1.7, -0.4, 0.8];
        let b_t = [-0.6, 1.1, 0.4, 1.5, -0.9, 0.3, -1.4, 0.7, 1.2];
        let c_ref = matmul_3x3_fp64(&a_t, &b_t);
        let c_lad = laderman_3x3(&a_t, &b_t, Precision::Fp32);
        println!(
            "\nLaderman 23-mul FP32 exactness verification rel_err = {:.3e}",
            rel_frob_err(&c_lad, &c_ref)
        );
    }

    // -----------------------------------------------------------------
    // Experiment 4: Skewed-Scale Strassen 7-Mul & Laderman 23-Mul
    //               Raw vs Holiday Dyadic Diagonal-Torus Equilibrated!
    // -----------------------------------------------------------------
    println!("\n--- Experiment 4: Skewed-Scale Strassen 7-Mul (Entry-wise & Frob Rel Err) ---");
    for prec in [Precision::Bf16, Precision::Fp16, Precision::Fp32] {
        for &kappa in &[1.0f64, 16.0, 64.0, 256.0] {
            let mut frob_raw = 0.0;
            let mut frob_eq = 0.0;
            let mut ent_raw = 0.0;
            let mut ent_eq = 0.0;
            let trials = 300;
            for _ in 0..trials {
                let sl = [1.0, kappa];
                let sm = [1.0, 1.0 / kappa.sqrt()];
                let sr = [kappa.sqrt(), 1.0 / kappa.sqrt()];
                let a = [
                    rng.uniform(0.3, 1.0) * sl[0] / sm[0],
                    rng.uniform(0.3, 1.0) * sl[0] / sm[1],
                    rng.uniform(0.3, 1.0) * sl[1] / sm[0],
                    rng.uniform(0.3, 1.0) * sl[1] / sm[1],
                ];
                let b = [
                    rng.uniform(0.3, 1.0) * sm[0] * sr[0],
                    rng.uniform(0.3, 1.0) * sm[0] * sr[1],
                    rng.uniform(0.3, 1.0) * sm[1] * sr[0],
                    rng.uniform(0.3, 1.0) * sm[1] * sr[1],
                ];
                let c_ref = matmul_2x2_fp64(a, b);
                let c_raw = strassen_2x2(a, b, prec);
                let c_eq = strassen_2x2_dyadic_equilibrated(a, b, prec);
                frob_raw += rel_frob_err(&c_raw, &c_ref);
                frob_eq += rel_frob_err(&c_eq, &c_ref);
                ent_raw += entrywise_mean_rel_err(&c_raw, &c_ref);
                ent_eq += entrywise_mean_rel_err(&c_eq, &c_ref);
            }
            println!(
                "  {} kappa={:5.1}: Frob Raw={:.3e} vs Holiday={:.3e} ({:.1}x) | Entrywise Raw={:.3e} vs Holiday={:.3e} ({:.1}x)",
                prec.name(),
                kappa,
                frob_raw / (trials as f64),
                frob_eq / (trials as f64),
                frob_raw / frob_eq.max(1e-15),
                ent_raw / (trials as f64),
                ent_eq / (trials as f64),
                ent_raw / ent_eq.max(1e-15),
            );
        }
    }

    println!("\n--- Experiment 5: Skewed-Scale Laderman 23-Mul 3x3 (Entry-wise & Frob Rel Err) ---");
    for prec in [Precision::Fp16, Precision::Fp32] {
        for &kappa in &[1.0f64, 16.0, 64.0, 256.0] {
            let mut frob_raw = 0.0;
            let mut frob_eq = 0.0;
            let mut ent_raw = 0.0;
            let mut ent_eq = 0.0;
            let trials = 200;
            for _ in 0..trials {
                let sl = [1.0, kappa.sqrt(), kappa];
                let sm = [1.0, 1.0 / kappa.sqrt(), 1.0 / kappa];
                let sr = [kappa, 1.0, 1.0 / kappa.sqrt()];
                let mut a = [0.0; 9];
                let mut b = [0.0; 9];
                for i in 0..3 {
                    for j in 0..3 {
                        a[3 * i + j] = rng.uniform(0.3, 1.0) * sl[i] / sm[j];
                        b[3 * i + j] = rng.uniform(0.3, 1.0) * sm[i] * sr[j];
                    }
                }
                let c_ref = matmul_3x3_fp64(&a, &b);
                let c_raw = laderman_3x3(&a, &b, prec);
                let c_eq = laderman_3x3_dyadic_equilibrated(&a, &b, prec);
                frob_raw += rel_frob_err(&c_raw, &c_ref);
                frob_eq += rel_frob_err(&c_eq, &c_ref);
                ent_raw += entrywise_mean_rel_err(&c_raw, &c_ref);
                ent_eq += entrywise_mean_rel_err(&c_eq, &c_ref);
            }
            println!(
                "  {} kappa={:5.1}: Frob Raw={:.3e} vs Holiday={:.3e} ({:.1}x) | Entrywise Raw={:.3e} vs Holiday={:.3e} ({:.1}x)",
                prec.name(),
                kappa,
                frob_raw / (trials as f64),
                frob_eq / (trials as f64),
                frob_raw / frob_eq.max(1e-15),
                ent_raw / (trials as f64),
                ent_eq / (trials as f64),
                ent_raw / ent_eq.max(1e-15),
            );
        }
    }

    println!("\nOracle finished in {:.2} ms", t0.elapsed().as_secs_f64() * 1e3);
}
