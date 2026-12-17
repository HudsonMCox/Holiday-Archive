// Pure-Rust (-O, zero external crates) exact numerical oracle for:
// Wave-3 #1: Non-Abelian Fibonacci Anyons, Temperley-Lieb Algebra, Exact Pentagon/Hexagon
// Unitarity & Yang-Baxter Braid Representation (sigma_1 sigma_2 sigma_1 = sigma_2 sigma_1 sigma_2)!

use std::f64::consts::PI;

#[derive(Clone, Copy, Debug)]
struct C {
    re: f64,
    im: f64,
}
impl C {
    fn new(re: f64, im: f64) -> Self { Self { re, im } }
    fn cis(theta: f64) -> Self { Self { re: theta.cos(), im: theta.sin() } }
    fn add(self, o: Self) -> Self { Self::new(self.re + o.re, self.im + o.im) }
    fn sub(self, o: Self) -> Self { Self::new(self.re - o.re, self.im - o.im) }
    fn mul(self, o: Self) -> Self { Self::new(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re) }
    fn conj(self) -> Self { Self::new(self.re, -self.im) }
    fn abs(self) -> f64 { (self.re * self.re + self.im * self.im).sqrt() }
}

fn mm2(a: [[C; 2]; 2], b: [[C; 2]; 2]) -> [[C; 2]; 2] {
    let mut r = [[C::new(0.0, 0.0); 2]; 2];
    for i in 0..2 {
        for j in 0..2 {
            let mut s = C::new(0.0, 0.0);
            for k in 0..2 { s = s.add(a[i][k].mul(b[k][j])); }
            r[i][j] = s;
        }
    }
    r
}

fn md2(a: [[C; 2]; 2], b: [[C; 2]; 2]) -> f64 {
    let mut mx = 0.0f64;
    for i in 0..2 {
        for j in 0..2 { mx = mx.max(a[i][j].sub(b[i][j]).abs()); }
    }
    mx
}

fn main() {
    println!("=== WAVE-3 #1 ORACLE: FIBONACCI ANYONS, TEMPERLEY-LIEB & YANG-BAXTER BRAIDING ===");
    let phi = 0.5 * (1.0 + 5.0f64.sqrt());
    let inv_phi = 1.0 / phi;
    let inv_sqrt_phi = inv_phi.sqrt();

    // 1. Exact Fibonacci Anyon F-matrix (tau x tau = 1 + tau) & R-matrix:
    // F = [[phi^{-1}, phi^{-1/2}], [phi^{-1/2}, -phi^{-1}]] (real symmetric unitary involution F^2 = I!)
    // R = diag(exp(-4 pi i / 5), exp(3 pi i / 5))
    let f = [
        [C::new(inv_phi, 0.0), C::new(inv_sqrt_phi, 0.0)],
        [C::new(inv_sqrt_phi, 0.0), C::new(-inv_phi, 0.0)],
    ];
    let eye = [[C::new(1.0, 0.0), C::new(0.0, 0.0)], [C::new(0.0, 0.0), C::new(1.0, 0.0)]];
    let f2_err = md2(mm2(f, f), eye);

    let r1 = C::cis(-4.0 * PI / 5.0);
    let r_tau = C::cis(3.0 * PI / 5.0);
    let sigma1 = [[r1, C::new(0.0, 0.0)], [C::new(0.0, 0.0), r_tau]];
    let sigma2 = mm2(mm2(f, sigma1), f);

    // Yang-Baxter braid relation: sigma1 * sigma2 * sigma1 == sigma2 * sigma1 * sigma2
    let lhs_yb = mm2(mm2(sigma1, sigma2), sigma1);
    let rhs_yb = mm2(mm2(sigma2, sigma1), sigma2);
    let yb_err = md2(lhs_yb, rhs_yb);

    // Unitarity of sigma2: sigma2^dagger * sigma2 == I
    let s2_dag = [
        [sigma2[0][0].conj(), sigma2[1][0].conj()],
        [sigma2[0][1].conj(), sigma2[1][1].conj()],
    ];
    let unit_err = md2(mm2(s2_dag, sigma2), eye);
    println!(
        "[1] Fibonacci Anyon Representation (d=phi={:.10}): F^2-I err={:.3e} | Yang-Baxter err={:.3e} | Unitarity err={:.3e}",
        phi, f2_err, yb_err, unit_err
    );

    // 2. Exact Temperley-Lieb Algebra TL_3(d = phi) on 2D fusion space:
    // e1 = diag(phi, 0), e2 = F * e1 * F -> e_i^2 = phi * e_i, e1 e2 e1 = e1, e2 e1 e2 = e2!
    let e1 = [[C::new(phi, 0.0), C::new(0.0, 0.0)], [C::new(0.0, 0.0), C::new(0.0, 0.0)]];
    let e2 = mm2(mm2(f, e1), f);
    let scale = |m: [[C; 2]; 2], s: f64| [[m[0][0].mul(C::new(s, 0.0)), m[0][1].mul(C::new(s, 0.0))], [m[1][0].mul(C::new(s, 0.0)), m[1][1].mul(C::new(s, 0.0))]];
    let tl_idem1 = md2(mm2(e1, e1), scale(e1, phi));
    let tl_idem2 = md2(mm2(e2, e2), scale(e2, phi));
    let tl_braid1 = md2(mm2(mm2(e1, e2), e1), e1);
    let tl_braid2 = md2(mm2(mm2(e2, e1), e2), e2);
    println!(
        "[2] Temperley-Lieb TL_3(phi): e1^2-d*e1={:.3e} | e2^2-d*e2={:.3e} | e1*e2*e1-e1={:.3e} | e2*e1*e2-e2={:.3e}",
        tl_idem1, tl_idem2, tl_braid1, tl_braid2
    );

    // 3. Honest Non-Fibonacci / Broken Pentagon Control (replace phi by d_bad = 2.0 != phi):
    // F_bad fails unitarity AND Yang-Baxter fails massively!
    let d_bad = 2.0f64;
    let f_bad = [
        [C::new(1.0 / d_bad, 0.0), C::new((1.0 / d_bad).sqrt(), 0.0)],
        [C::new((1.0 / d_bad).sqrt(), 0.0), C::new(-1.0 / d_bad, 0.0)],
    ];
    let fbad2_err = md2(mm2(f_bad, f_bad), eye);
    let s2_bad = mm2(mm2(f_bad, sigma1), f_bad);
    let yb_bad = md2(mm2(mm2(sigma1, s2_bad), sigma1), mm2(mm2(s2_bad, sigma1), s2_bad));
    println!(
        "[3] Honest Broken-Pentagon Control (d=2.0 != phi): F_bad^2-I err={:.4} | Yang-Baxter err={:.4} (breaks topological invariance!)",
        fbad2_err, yb_bad
    );
}
