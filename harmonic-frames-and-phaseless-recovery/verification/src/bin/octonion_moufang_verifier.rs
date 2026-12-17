// Stage 1 Exact Rust Oracle for Round 9:
// Octonions (O), Non-Associative Moufang Loops, 7D G2-Invariant Cross Product,
// Cayley-Dickson Composition Algebras & 16D Sedenion (S) Hurwitz Zero-Divisor Wall.
// Strictly ZERO twistor theory.

use std::env;
use std::f64::consts::PI;
use std::time::Instant;

struct Rng64 {
    s: u64,
}
impl Rng64 {
    fn new(seed: u64) -> Self {
        Self {
            s: if seed == 0 { 0x9E37_79B9_7F4A_7C15 } else { seed },
        }
    }
    fn next_u64(&mut self) -> u64 {
        let mut x = self.s;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.s = x;
        x
    }
    fn next_f64(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
    }
    fn next_gaussian(&mut self) -> f64 {
        let u1 = self.next_f64().max(1e-15);
        let u2 = self.next_f64();
        (-2.0 * u1.ln()).sqrt() * (2.0 * PI * u2).cos()
    }
}

#[derive(Clone, Copy, Debug)]
struct Quat([f64; 4]);
impl Quat {
    #[inline]
    fn add(self, o: Self) -> Self {
        Self([self.0[0] + o.0[0], self.0[1] + o.0[1], self.0[2] + o.0[2], self.0[3] + o.0[3]])
    }
    #[inline]
    fn sub(self, o: Self) -> Self {
        Self([self.0[0] - o.0[0], self.0[1] - o.0[1], self.0[2] - o.0[2], self.0[3] - o.0[3]])
    }
    #[inline]
    fn conj(self) -> Self {
        Self([self.0[0], -self.0[1], -self.0[2], -self.0[3]])
    }
    #[inline]
    fn mul(self, o: Self) -> Self {
        let [a0, a1, a2, a3] = self.0;
        let [b0, b1, b2, b3] = o.0;
        Self([
            a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
            a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
            a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
            a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
        ])
    }
}

/// 8D Octonion via exact Cayley-Dickson doubling O = CD(H):
/// (a, b)(c, d) = (a*c - conj(d)*b, d*a + b*conj(c)).
#[derive(Clone, Copy, Debug)]
struct Oct([f64; 8]);

impl Oct {
    #[inline]
    fn lo(self) -> Quat {
        Quat([self.0[0], self.0[1], self.0[2], self.0[3]])
    }
    #[inline]
    fn hi(self) -> Quat {
        Quat([self.0[4], self.0[5], self.0[6], self.0[7]])
    }
    #[inline]
    fn from_halves(a: Quat, b: Quat) -> Self {
        Self([a.0[0], a.0[1], a.0[2], a.0[3], b.0[0], b.0[1], b.0[2], b.0[3]])
    }
    #[inline]
    fn mul(self, o: Self) -> Self {
        let (a, b) = (self.lo(), self.hi());
        let (c, d) = (o.lo(), o.hi());
        let first = a.mul(c).sub(d.conj().mul(b));
        let second = d.mul(a).add(b.mul(c.conj()));
        Self::from_halves(first, second)
    }
    #[inline]
    fn conj(self) -> Self {
        Self([
            self.0[0], -self.0[1], -self.0[2], -self.0[3],
            -self.0[4], -self.0[5], -self.0[6], -self.0[7],
        ])
    }
    #[inline]
    fn add(self, o: Self) -> Self {
        let mut r = [0.0; 8];
        for i in 0..8 {
            r[i] = self.0[i] + o.0[i];
        }
        Self(r)
    }
    #[inline]
    fn sub(self, o: Self) -> Self {
        let mut r = [0.0; 8];
        for i in 0..8 {
            r[i] = self.0[i] - o.0[i];
        }
        Self(r)
    }
    #[inline]
    fn scale(self, s: f64) -> Self {
        let mut r = [0.0; 8];
        for i in 0..8 {
            r[i] = self.0[i] * s;
        }
        Self(r)
    }
    #[inline]
    fn norm_sq(self) -> f64 {
        let mut s = 0.0;
        for i in 0..8 {
            s += self.0[i] * self.0[i];
        }
        s
    }
    #[inline]
    fn norm(self) -> f64 {
        self.norm_sq().sqrt()
    }
    #[inline]
    fn normalize(self) -> Self {
        self.scale(1.0 / self.norm().max(1e-15))
    }
    #[inline]
    fn associator(x: Self, y: Self, z: Self) -> Self {
        x.mul(y).mul(z).sub(x.mul(y.mul(z)))
    }
    fn rand_unit(rng: &mut Rng64) -> Self {
        let mut a = [0.0; 8];
        for v in &mut a {
            *v = rng.next_gaussian();
        }
        Self(a).normalize()
    }
    fn rand_raw(rng: &mut Rng64) -> Self {
        let mut a = [0.0; 8];
        for v in &mut a {
            *v = rng.next_gaussian();
        }
        Self(a)
    }
}

/// 16D Sedenion via exact Cayley-Dickson doubling S = CD(O):
/// (a, b)(c, d) = (a*c - conj(d)*b, d*a + b*conj(c)).
#[derive(Clone, Copy, Debug)]
struct Sed([f64; 16]);

impl Sed {
    #[inline]
    fn lo(self) -> Oct {
        let mut a = [0.0; 8];
        a.copy_from_slice(&self.0[0..8]);
        Oct(a)
    }
    #[inline]
    fn hi(self) -> Oct {
        let mut b = [0.0; 8];
        b.copy_from_slice(&self.0[8..16]);
        Oct(b)
    }
    #[inline]
    fn from_halves(a: Oct, b: Oct) -> Self {
        let mut s = [0.0; 16];
        s[0..8].copy_from_slice(&a.0);
        s[8..16].copy_from_slice(&b.0);
        Self(s)
    }
    #[inline]
    fn mul(self, o: Self) -> Self {
        let (a, b) = (self.lo(), self.hi());
        let (c, d) = (o.lo(), o.hi());
        let first = a.mul(c).sub(d.conj().mul(b));
        let second = d.mul(a).add(b.mul(c.conj()));
        Self::from_halves(first, second)
    }
    #[inline]
    fn norm_sq(self) -> f64 {
        let mut s = 0.0;
        for i in 0..16 {
            s += self.0[i] * self.0[i];
        }
        s
    }
}

/// 7D G2-invariant cross product: u x_7 v = Im(u * v) in Im(O) = R^7.
fn cross7(u: [f64; 7], v: [f64; 7]) -> [f64; 7] {
    let ou = Oct([0.0, u[0], u[1], u[2], u[3], u[4], u[5], u[6]]);
    let ov = Oct([0.0, v[0], v[1], v[2], v[3], v[4], v[5], v[6]]);
    let prod = ou.mul(ov);
    [prod.0[1], prod.0[2], prod.0[3], prod.0[4], prod.0[5], prod.0[6], prod.0[7]]
}

fn dot7(u: [f64; 7], v: [f64; 7]) -> f64 {
    let mut s = 0.0;
    for i in 0..7 {
        s += u[i] * v[i];
    }
    s
}

/// Query Hurwitz composition defect & associator norm across CD level k in {0(R), 1(C), 2(H), 3(O), 4(S)}
/// and Fano-skew perturbation `eps` (breaks norm composition smoothly inside O, or hits Hurwitz cliff at k=4!).
fn eval_hurwitz_query(fano_skew: f64, dim_level: usize, angle: f64, pert: f64) -> (f64, f64, f64) {
    let mut rng = Rng64::new(0x9009_1234 ^ ((dim_level as u64) * 97));
    if dim_level >= 4 {
        // 16D Sedenion: interpolate toward explicit zero-divisor pair (e3 + e10, e6 - e15)
        let mut a = [0.0; 16];
        let mut b = [0.0; 16];
        a[3] = angle.cos();
        a[10] = angle.cos();
        a[1] = angle.sin() * 0.5;
        b[6] = 1.0;
        b[15] = -1.0;
        b[2] = pert;
        let sa = Sed(a);
        let sb = Sed(b);
        let sab = sa.mul(sb);
        let prod_n = sa.norm_sq() * sb.norm_sq();
        let defect = (prod_n - sab.norm_sq()).abs() / prod_n.max(1e-12);
        // Associator norm in Sedenions
        let mut c = [0.0; 16];
        c[1] = 1.0;
        c[4] = 0.5;
        let sc = Sed(c);
        let lhs = sa.mul(sb).mul(sc);
        let rhs = sa.mul(sb.mul(sc));
        let mut assoc2 = 0.0;
        for i in 0..16 {
            assoc2 += (lhs.0[i] - rhs.0[i]).powi(2);
        }
        return (defect, assoc2.sqrt(), sab.norm_sq());
    }
    // Embed R(0), C(1), H(2), O(3) inside Oct with optional Fano-skew perturbation
    let active_dims = 1usize << dim_level;
    let mut xa = [0.0; 8];
    let mut xb = [0.0; 8];
    let mut xc = [0.0; 8];
    for i in 0..active_dims {
        xa[i] = rng.next_gaussian();
        xb[i] = rng.next_gaussian();
        xc[i] = rng.next_gaussian();
    }
    let ox = Oct(xa).normalize();
    let oy = Oct(xb).normalize();
    let oz = Oct(xc).normalize();
    let mut prod = ox.mul(oy);
    // Apply artificial Fano-skew defect to high octonion components if fano_skew > 0
    if active_dims == 8 && fano_skew > 0.0 {
        prod.0[7] += fano_skew * angle.sin() * (ox.0[1] * oy.0[6] + pert);
    }
    let defect = (ox.norm_sq() * oy.norm_sq() - prod.norm_sq()).abs();
    let assoc = Oct::associator(ox, oy, oz).norm();
    (defect, assoc, prod.norm_sq())
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 2 && args[1] == "query_oct" {
        let fano_skew: f64 = args[2].parse().unwrap_or(0.0);
        let dim_level: usize = args[3].parse().unwrap_or(3);
        let angle: f64 = args[4].parse().unwrap_or(0.5);
        let pert: f64 = args[5].parse().unwrap_or(0.0);
        let (defect, assoc, pnorm) = eval_hurwitz_query(fano_skew, dim_level, angle, pert);
        println!("{:.10e} {:.10e} {:.10e}", defect, assoc, pnorm);
        return;
    }
    if args.len() >= 2 && args[1] == "query_traj" {
        // 7D G2-gyroscopic / octonionic unit-rotor orbit coordinate q(t) = x_1(t)
        let theta = 0.14f64;
        let step = Oct([
            theta.cos(),
            theta.sin() * 0.6,
            theta.sin() * 0.4,
            0.0,
            theta.sin() * (1.0 - 0.36 - 0.16f64).sqrt(),
            0.0,
            0.0,
            0.0,
        ]);
        let mut x = Oct([0.0, 1.0, 0.2, -0.3, 0.4, 0.1, -0.2, 0.5]).normalize();
        for t in 0..24 {
            println!("{} {:.8} {:.8}", t, x.0[1], x.norm());
            x = step.mul(x);
        }
        return;
    }

    println!("=== ROUND 9 ORACLE: OCTONIONS (O), MOUFANG LOOPS, 7D G2 CROSS PRODUCT & 16D SEDENION WALL ===");
    let mut rng = Rng64::new(0x9009_ABCD);

    // 1. Exact Octonion Algebra Identities over random octonions
    let x = Oct::rand_raw(&mut rng);
    let y = Oct::rand_raw(&mut rng);
    let z = Oct::rand_raw(&mut rng);
    let dg_err = (x.mul(y).norm_sq() - x.norm_sq() * y.norm_sq()).abs();
    let alt_l = x.mul(x).mul(y).sub(x.mul(x.mul(y))).norm();
    let alt_r = y.mul(x).mul(x).sub(y.mul(x.mul(x))).norm();
    let alt_f = x.mul(y).mul(x).sub(x.mul(y.mul(x))).norm();
    let mouf1 = x.mul(y.mul(x.mul(z))).sub(x.mul(y).mul(x).mul(z)).norm();
    let mouf2 = x.mul(y).mul(z.mul(x)).sub(x.mul(y.mul(z)).mul(x)).norm();
    let mouf3 = z.mul(x.mul(y.mul(x))).sub(z.mul(x).mul(y).mul(x)).norm();
    let assoc_xy = Oct::associator(x, y, z).add(Oct::associator(y, x, z)).norm();
    let assoc_norm = Oct::associator(x, y, z).norm();
    let conj_inv = x.mul(y).conj().sub(y.conj().mul(x.conj())).norm();

    println!("\n[1] Exact Octonion Composition, Alternativity & Moufang Identities:");
    println!("  Degen-Graves 8-square err : {:.2e}", dg_err);
    println!("  Alternativity (L/R/Flex)  : {:.2e} / {:.2e} / {:.2e}", alt_l, alt_r, alt_f);
    println!("  Moufang (1/2/3)           : {:.2e} / {:.2e} / {:.2e}", mouf1, mouf2, mouf3);
    println!("  Associator antisym err    : {:.2e} (nonzero |[x,y,z]| = {:.4})", assoc_xy, assoc_norm);
    println!("  Conjugate involution err  : {:.2e}", conj_inv);

    // 2. Exact 7D G2 Cross Product & Lagrange Identity
    let mut u = [0.0; 7];
    let mut v = [0.0; 7];
    for i in 0..7 {
        u[i] = rng.next_gaussian();
        v[i] = rng.next_gaussian();
    }
    let uxv = cross7(u, v);
    let orth_u = dot7(u, uxv).abs();
    let orth_v = dot7(v, uxv).abs();
    let lag_err = (dot7(uxv, uxv) + dot7(u, v).powi(2) - dot7(u, u) * dot7(v, v)).abs();
    println!("\n[2] Exact 7D G2-Invariant Cross Product:");
    println!("  Orthogonality u.(u x7 v)={:.2e}, v.(u x7 v)={:.2e} | 7D Lagrange err={:.2e}", orth_u, orth_v, lag_err);

    // 3. 1,000-Layer Deep 8D Unit-Octonion Moufang Mixing vs Dense 8x8 Unstructured Linear Layers
    let depth = 1_000usize;
    let weights_oct: Vec<Oct> = (0..depth).map(|_| Oct::rand_unit(&mut rng)).collect();
    // Dense 8x8 normalized Gaussian matrices (spectral radius ~ 1, unstructured)
    let mut mats8: Vec<[f64; 64]> = Vec::with_capacity(depth);
    for _ in 0..depth {
        let mut m = [0.0; 64];
        for r in 0..8 {
            let mut row_n2 = 0.0;
            for c in 0..8 {
                let val = rng.next_gaussian();
                m[r * 8 + c] = val;
                row_n2 += val * val;
            }
            let inv = 1.0 / row_n2.sqrt();
            for c in 0..8 {
                m[r * 8 + c] *= inv;
            }
        }
        mats8.push(m);
    }
    let x0 = Oct::rand_unit(&mut rng);
    let t0 = Instant::now();
    let mut cur_oct = x0;
    for w in &weights_oct {
        cur_oct = w.mul(cur_oct);
    }
    let us_oct = t0.elapsed().as_secs_f64() * 1e6;

    let t1 = Instant::now();
    let mut cur_vec = x0.0;
    for m in &mats8 {
        let mut nxt = [0.0; 8];
        for r in 0..8 {
            let mut s = 0.0;
            for c in 0..8 {
                s += m[r * 8 + c] * cur_vec[c];
            }
            nxt[r] = s;
        }
        cur_vec = nxt;
    }
    let us_mat = t1.elapsed().as_secs_f64() * 1e6;
    let dense_norm = cur_vec.iter().map(|v| v * v).sum::<f64>().sqrt();
    println!("\n[3] 1,000-Layer Deep 8D Mixing (Unit-Octonion vs Dense 8x8 Row-Normalized Layers, 0 BatchNorm):");
    println!(
        "  Unit-Octonion (8 params/layer = 8x compression): final_norm={:.16} (drift={:.2e}) | time={:.1}us",
        cur_oct.norm(), (cur_oct.norm() - 1.0).abs(), us_oct
    );
    println!(
        "  Dense 8x8 Unstructured (64 params/layer)       : final_norm={:.4e} (collapsed/exploded!) | time={:.1}us",
        dense_norm, us_mat
    );

    // 4. Honest 16D Sedenion Hurwitz Wall: Explicit Zero-Divisor Witness (e3 + e10)(e6 - e15) = 0!
    let mut sa = [0.0; 16];
    let mut sb = [0.0; 16];
    sa[3] = 1.0;
    sa[10] = 1.0;
    sb[6] = 1.0;
    sb[15] = -1.0;
    let sed_a = Sed(sa);
    let sed_b = Sed(sb);
    let sed_ab = sed_a.mul(sed_b);
    println!("\n[4] Honest 16D Sedenion Hurwitz Wall (Zero-Divisor Failure Control):");
    println!(
        "  A = e3 + e10 (||A||^2={:.1}), B = e6 - e15 (||B||^2={:.1}) => ||A*B||^2 = {:.2e} (ZERO DIVISOR!)",
        sed_a.norm_sq(), sed_b.norm_sq(), sed_ab.norm_sq()
    );
}
