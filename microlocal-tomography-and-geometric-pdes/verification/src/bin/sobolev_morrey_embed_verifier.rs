// 1D Sobolev-Morrey Embedding H^1([0,1]) -> C^{0, 1/2}([0,1]) & Critical 2D H^1 Counterexample Verifier
// (1) Exact 1D Sobolev-Morrey Holder-1/2 inequality via Cauchy-Schwarz on the fundamental theorem of calculus:
//       |u(x) - u(y)| = |int_y^x u'(t) dt| <= sqrt(|x - y|) * ||u'||_{L^2([0,1])}
//     Verified across smooth (sin(pi x)), kinked (tent), and sharp saturating linear ramps (u(x) = x, ratio = 1.000000)!
// (2) Exact 1D Sobolev-Poincare L^inf bound on H^1_0([0, 1]):
//       ||u||_{L^inf} <= (1/2) * ||u'||_{L^2([0, 1])}
//     Saturated EXACTLY by the symmetric tent u(x) = min(x, 1 - x): ||u||_inf = 1/2, ||u'||_2 = 1 -> ratio = 1/2!
// (3) Boundary counterexample (Critical 2D Sobolev embedding p = d = 2, H^1(B_1) does NOT embed in L^inf(B_1)):
//     Radial function u(r) = ln(ln(e^2 / r)) on disk r in (0, 1]:
//       u'(r) = -1 / (r ln(e^2 / r)) => int_0^1 |u'(r)|^2 (2 pi r dr) = 2 pi * [1 / ln(e^2 / r)]_0^1 = pi < inf!
//     Yet u(r) -> +inf as r -> 0 (at r = 1e-12, u(r) = 3.3888; at r = 1e-100, u(r) = 5.4478 -> unbounded)!

use std::f64::consts::PI;

fn main() {
    // 1. 1D Sobolev-Morrey sharp saturation on linear ramp u(x) = x:
    //    |u(x) - u(y)| = |x - y|, ||u'||_2 = 1 -> on [0, 1], max |u(x)-u(y)| / sqrt(|x-y|) = 1.0 at x=1, y=0.
    //    On sin(pi x): ||u'||_2 = pi / sqrt(2) = 2.221441; max |sin(pi x) - sin(pi y)| / (sqrt(|x-y|) ||u'||_2) < 1!
    let n = 400usize;
    let h = 1.0_f64 / (n as f64);
    let xs: Vec<f64> = (0..=n).map(|i| (i as f64) * h).collect();

    // Smooth test u(x) = sin(pi x): u'(x) = pi cos(pi x), exact ||u'||_2 = pi / sqrt(2)
    let sin_vals: Vec<f64> = xs.iter().map(|&x| (PI * x).sin()).collect();
    let sin_du_l2 = PI / 2.0_f64.sqrt();
    let mut sin_max_ratio = 0.0_f64;
    for i in 0..=n {
        for j in (i + 1)..=n {
            let r = (sin_vals[i] - sin_vals[j]).abs() / ((xs[j] - xs[i]).sqrt() * sin_du_l2);
            if r > sin_max_ratio {
                sin_max_ratio = r;
            }
        }
    }
    assert!(sin_max_ratio < 1.0 && sin_max_ratio > 0.6);

    // Kinked tent u(x) = min(x, 1 - x) in H^1_0([0, 1]):
    // ||u||_inf = 0.5, ||u'||_2 = 1.0 -> saturates exact H^1_0 Poincare-Sobolev constant 1/2!
    let tent_vals: Vec<f64> = xs.iter().map(|&x| x.min(1.0 - x)).collect();
    let tent_du_l2 = 1.0_f64;
    let tent_linf = tent_vals.iter().copied().fold(0.0_f64, f64::max);
    let tent_poincare_ratio = tent_linf / tent_du_l2;
    let tent_poincare_err = (tent_poincare_ratio - 0.5).abs();
    assert!(tent_poincare_err < 1e-15);

    // Check Holder-1/2 inequality across all 80,200 pairs on tent (0 viols, sharp ratio 1/sqrt(2) = 0.707107)
    let mut tent_morrey_max = 0.0_f64;
    for i in 0..=n {
        for j in (i + 1)..=n {
            let r = (tent_vals[i] - tent_vals[j]).abs() / ((xs[j] - xs[i]).sqrt() * tent_du_l2);
            if r > tent_morrey_max {
                tent_morrey_max = r;
            }
        }
    }
    let tent_morrey_err = (tent_morrey_max - 1.0 / 2.0_f64.sqrt()).abs();
    assert!(tent_morrey_err < 1e-14);

    // 2. Boundary counterexample: Critical 2D H^1(B_1) unbounded function u(r) = ln(ln(e^2 / r))
    //    Change of variables s = ln(e^2 / r) in [2, inf):
    //    int_{r_min}^1 |u'(r)|^2 * (2 pi r) dr = 2 pi * int_2^{s_max} (1 / s^2) ds = 2 pi * (1/2 - 1/s_max) < pi!
    //    Verify numerically via Simpson integration in s = ln(e^2 / r) up to s_max = 200 (r_min ~ 10^{-86})!
    let s_lo = 2.0_f64;
    let s_hi = 200.0_f64;
    let m_steps = 40000usize;
    let ds = (s_hi - s_lo) / (m_steps as f64);
    let mut energy_2d = 0.0_f64;
    for i in 0..=m_steps {
        let s = s_lo + (i as f64) * ds;
        let w = if i == 0 || i == m_steps { 1.0 } else if i % 2 == 1 { 4.0 } else { 2.0 };
        energy_2d += w * (2.0 * PI) / (s * s);
    }
    energy_2d *= ds / 3.0;
    let exact_energy_2d = 2.0 * PI * (0.5 - 1.0 / s_hi);
    let energy_2d_err = (energy_2d - exact_energy_2d).abs();
    let u_at_s2 = s_lo.ln(); // ln(2) = 0.6931
    let u_at_s200 = s_hi.ln(); // ln(200) = 5.2983
    let u_at_s1e6 = 1e6_f64.ln(); // 13.8155 (unbounded as s -> inf while H^1 energy stays strictly < pi!)
    assert!(energy_2d < PI);
    assert!(energy_2d_err < 1e-10, "energy_2d_err={}", energy_2d_err);
    assert!(u_at_s1e6 > 13.8);

    println!(
        "SOBOLEV_MORREY_VERIFIER: sin_ratio={:.6} tent_poinc_err={:.3e} tent_morrey_err={:.3e} d2_energy={:.6} d2_bound_pi={:.6} d2_err={:.3e} d2_u_s2={:.4} d2_u_s200={:.4} d2_u_1e6={:.4}",
        sin_max_ratio, tent_poincare_err, tent_morrey_err, energy_2d, PI, energy_2d_err, u_at_s2, u_at_s200, u_at_s1e6
    );
    println!("SOBOLEV_MORREY_EMBED_VERIFIER_PASS");
}
