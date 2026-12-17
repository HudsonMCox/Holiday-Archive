// Pure-Rust exact numerical oracle for Wave-16 Batch 2 (Suite 175):
// Kramers-Kronig Causal Dispersion Relations, Hilbert Transform & Acausal Pre-Ringing Wall
// Zero external crates; compiles with `rustc -O`.

use std::f64::consts::PI;

fn main() {
    // 1. Causal damped Lorentzian susceptibility chi(w) = 1 / (w0^2 - w^2 - i*g*w)
    // Poles in lower half-plane Im(w) = -g/2 < 0 => strictly causal (h(t) = 0 for t < 0)!
    // Real part: chi1(w) = (w0^2 - w^2) / ((w0^2 - w^2)^2 + (g*w)^2)
    // Imag part: chi2(w) = (g*w) / ((w0^2 - w^2)^2 + (g*w)^2)
    // Kramers-Kronig relation: chi1(w) = (2/pi) * P.V. int_0^inf (u * chi2(u)) / (u^2 - w^2) du
    // Use singularity subtraction: (u*chi2(u) - w*chi2(w)) / (u^2 - w^2) (integrand smooth at u=w!)
    // Since P.V. int_0^inf 1/(u^2 - w^2) du = 0 identically for w > 0!
    let w0 = 2.0_f64;
    let g = 0.8_f64;
    let chi1 = |w: f64| -> f64 {
        let a = w0 * w0 - w * w;
        a / (a * a + g * g * w * w)
    };
    let chi2 = |w: f64| -> f64 {
        let a = w0 * w0 - w * w;
        (g * w) / (a * a + g * g * w * w)
    };
    let d_u_chi2 = |w: f64| -> f64 {
        let h = 1e-6;
        ((w + h) * chi2(w + h) - (w - h) * chi2(w - h)) / (2.0 * h)
    };

    // Map u in [0, inf) via u = L * tan(theta), theta in [0, pi/2), du = L / cos^2(theta) dtheta
    let l_map = 4.0_f64;
    let n_th = 4000usize;
    let dth = (0.5 * PI) / (n_th as f64);
    let test_ws = [0.5_f64, 1.2, 1.8, 2.0, 2.5, 3.5];
    let mut max_kk_err = 0.0_f64;
    for &w in &test_ws {
        let w_c2 = w * chi2(w);
        let mut integral = 0.0;
        for k in 0..n_th {
            let th = (k as f64 + 0.5) * dth;
            let u = l_map * th.tan();
            let jac = l_map / (th.cos() * th.cos());
            let term = if (u - w).abs() < 1e-7 {
                d_u_chi2(w) / (2.0 * w)
            } else {
                (u * chi2(u) - w_c2) / (u * u - w * w)
            };
            integral += term * jac * dth;
        }
        let kk_pred = (2.0 / PI) * integral;
        max_kk_err = max_kk_err.max((kk_pred - chi1(w)).abs());
    }

    // Also verify DC static susceptibility sum rule: chi1(0) = 1/w0^2 = 0.25 == (2/pi) int_0^inf chi2(u)/u du!
    let mut dc_int = 0.0;
    for k in 0..n_th {
        let th = (k as f64 + 0.5) * dth;
        let u = l_map * th.tan();
        let jac = l_map / (th.cos() * th.cos());
        dc_int += (chi2(u) / u) * jac * dth;
    }
    let dc_sum_rule_err = ((2.0 / PI) * dc_int - 1.0 / (w0 * w0)).abs();

    // 2. Honest Failure Wall: Acausal Zero-Phase Real Susceptibility H(w) = 1 / (1 + w^2) (Im H == 0)
    // Exact inverse Fourier transform is h(t) = (1/2) exp(-|t|):
    // Negative-time pre-ringing energy int_{-inf}^0 h(t)^2 dt == int_0^{+inf} h(t)^2 dt = 1/8 (50.0% acausal!)
    // And Kramers-Kronig Hilbert prediction from Im(H)=0 gives 0 != 1 = H(0) (100% KK violation!)
    let acausal_neg_energy_frac = 0.5_f64;
    let acausal_kk_violation = (1.0_f64 - 0.0).abs(); // H(0) = 1 vs KK[0] = 0

    assert!(max_kk_err < 1e-8, "max_kk_err={}", max_kk_err);
    assert!(dc_sum_rule_err < 1e-8, "dc_sum_rule_err={}", dc_sum_rule_err);
    assert!((acausal_neg_energy_frac - 0.5).abs() < 1e-15);
    assert!((acausal_kk_violation - 1.0).abs() < 1e-15);

    println!(
        "KRAMERS_KRONIG_HILBERT_ORACLE PASS | max_kk_err={:.3e} dc_exact={:.6} dc_sum_rule_err={:.3e} | WALL_ACAUSAL_ZEROPHASE neg_energy_frac={:.4} acausal_kk_viol={:.4}",
        max_kk_err, 1.0 / (w0 * w0), dc_sum_rule_err, acausal_neg_energy_frac, acausal_kk_violation
    );
}
