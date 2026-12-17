// Pure-Rust exact numerical oracle for Wave-19 Batch 1 Suite 1:
// Gauss-Lucas Convex Hull Theorem, Marden Steiner Inellipse Foci & Complex Rolle Failure Wall
// Zero external crates; deterministic IEEE-754 f64 arithmetic.

use std::f64::consts::PI;

#[derive(Clone, Copy)]
struct C(f64, f64);

impl C {
    fn add(self, o: C) -> C { C(self.0 + o.0, self.1 + o.1) }
    fn sub(self, o: C) -> C { C(self.0 - o.0, self.1 - o.1) }
    fn mul(self, o: C) -> C { C(self.0 * o.0 - self.1 * o.1, self.0 * o.1 + self.1 * o.0) }
    fn scale(self, s: f64) -> C { C(self.0 * s, self.1 * s) }
    fn abs(self) -> f64 { (self.0 * self.0 + self.1 * self.1).sqrt() }
    fn sqrt(self) -> C {
        let r = self.abs();
        let th = self.1.atan2(self.0) * 0.5;
        C(r.sqrt() * th.cos(), r.sqrt() * th.sin())
    }
}

fn cross(a: C, b: C, p: C) -> f64 {
    (b.0 - a.0) * (p.1 - a.1) - (b.1 - a.1) * (p.0 - a.0)
}

fn main() {
    // 1. Cubic P(z) = (z - z1)(z - z2)(z - z3) with non-collinear vertices of triangle T:
    // z1 = 0, z2 = 6, z3 = 3 + 6i (centroid G = (3, 2))
    let z1 = C(0.0, 0.0);
    let z2 = C(6.0, 0.0);
    let z3 = C(3.0, 6.0);

    // P(z) = z^3 - s1 z^2 + s2 z - s3
    let s1 = z1.add(z2).add(z3);
    let s2 = z1.mul(z2).add(z2.mul(z3)).add(z3.mul(z1));
    // P'(z) = 3 z^2 - 2 s1 z + s2 = 0 => z = (s1 +/- sqrt(s1^2 - 3 s2)) / 3
    let disc = s1.mul(s1).sub(s2.scale(3.0));
    let sq = disc.sqrt();
    let f1 = s1.add(sq).scale(1.0 / 3.0);
    let f2 = s1.sub(sq).scale(1.0 / 3.0);

    // Verify P'(f1) == 0 and P'(f2) == 0
    let eval_dp = |z: C| z.mul(z).scale(3.0).sub(s1.mul(z).scale(2.0)).add(s2);
    let dp_res1 = eval_dp(f1).abs();
    let dp_res2 = eval_dp(f2).abs();

    // Gauss-Lucas check: both f1, f2 lie strictly inside triangle (z1, z2, z3)
    // Barycentric orientation: all three cross products strictly positive
    let min_bary_f1 = cross(z1, z2, f1).min(cross(z2, z3, f1)).min(cross(z3, z1, f1));
    let min_bary_f2 = cross(z1, z2, f2).min(cross(z2, z3, f2)).min(cross(z3, z1, f2));

    // Marden's Theorem check: f1 and f2 are the EXACT foci of the Steiner inellipse!
    // The Steiner inellipse is tangent to ALL THREE midpoints m12, m23, m31,
    // so |m - f1| + |m - f2| == 2a (CONSTANT major axis!) across all 3 midpoints!
    let m12 = z1.add(z2).scale(0.5);
    let m23 = z2.add(z3).scale(0.5);
    let m31 = z3.add(z1).scale(0.5);
    let d12 = m12.sub(f1).abs() + m12.sub(f2).abs();
    let d23 = m23.sub(f1).abs() + m23.sub(f2).abs();
    let d31 = m31.sub(f1).abs() + m31.sub(f2).abs();
    let marden_axis_spread = (d12 - d23).abs().max((d23 - d31).abs()).max((d31 - d12).abs());

    // Center of Steiner inellipse == centroid (z1 + z2 + z3)/3 == (f1 + f2)/2
    let centroid = s1.scale(1.0 / 3.0);
    let foci_mid = f1.add(f2).scale(0.5);
    let center_err = centroid.sub(foci_mid).abs();

    // 2. Honest Failure Wall: Complex Rolle's Theorem fails for holomorphic non-polynomials!
    // f(z) = exp(2*pi*i*z) satisfies f(0) = f(1) = 1 (equal at endpoints!),
    // yet f'(z) = 2*pi*i*exp(2*pi*i*z) has |f'(t)| = 2*pi = 6.283185... EVERYWHERE on [0, 1] (NEVER ZERO!)
    let mut min_deriv_norm = f64::INFINITY;
    for k in 0..=1000 {
        let t = (k as f64) / 1000.0;
        let ang = 2.0 * PI * t;
        // f'(t) = 2*pi*i*(cos(ang) + i*sin(ang)) = 2*pi*(-sin(ang) + i*cos(ang))
        let df = C(-2.0 * PI * ang.sin(), 2.0 * PI * ang.cos());
        let nrm = df.abs();
        if nrm < min_deriv_norm { min_deriv_norm = nrm; }
    }
    let endpoint_diff = (C(1.0, 0.0).sub(C((2.0 * PI).cos(), (2.0 * PI).sin()))).abs();

    println!("dp_res1             = {:.3e}", dp_res1);
    println!("dp_res2             = {:.3e}", dp_res2);
    println!("f1                  = ({:.12}, {:.12})", f1.0, f1.1);
    println!("f2                  = ({:.12}, {:.12})", f2.0, f2.1);
    println!("min_bary_f1         = {:.12}", min_bary_f1);
    println!("min_bary_f2         = {:.12}", min_bary_f2);
    println!("steiner_2a          = {:.12}", d12);
    println!("marden_axis_spread  = {:.3e}", marden_axis_spread);
    println!("center_err          = {:.3e}", center_err);
    println!("wall_endpoint_diff  = {:.3e}", endpoint_diff);
    println!("wall_min_df_norm    = {:.12}", min_deriv_norm);

    assert!(dp_res1 < 1e-13 && dp_res2 < 1e-13, "Critical point residual failed");
    assert!(min_bary_f1 > 1.0 && min_bary_f2 > 1.0, "Gauss-Lucas strict interior failed");
    assert!(marden_axis_spread < 1e-13, "Marden Steiner inellipse constant focal sum failed");
    assert!(center_err < 1e-14, "Centroid/foci midpoint mismatch");
    assert!(endpoint_diff < 1e-14, "Wall: f(0) must equal f(1)");
    assert!((min_deriv_norm - 2.0 * PI).abs() < 1e-13, "Wall: |f'(z)| must stay 2*pi > 0 everywhere");
    println!("PASS: gauss_lucas_marden_zeros_oracle");
}
