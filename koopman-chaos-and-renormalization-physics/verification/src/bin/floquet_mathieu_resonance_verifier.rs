// Pure-Rust exact numerical oracle for Floquet-Mathieu Parametric Resonance,
// SL(2,R) Monodromy Liouville Determinant, and Time-Averaged Stability Failure Wall.
// Zero external crates, compiled with rustc -O.

use std::f64::consts::PI;

// Mathieu equation: x'' + (delta + eps * cos(2*t)) * x = 0, period T = pi
fn mathieu_rhs(x: f64, v: f64, t: f64, delta: f64, eps: f64) -> (f64, f64) {
    (v, -(delta + eps * (2.0 * t).cos()) * x)
}

fn integrate_mathieu(mut x: f64, mut v: f64, delta: f64, eps: f64, t_end: f64, steps: usize) -> (f64, f64) {
    let dt = t_end / (steps as f64);
    for i in 0..steps {
        let t = (i as f64) * dt;
        let (k1x, k1v) = mathieu_rhs(x, v, t, delta, eps);
        let (k2x, k2v) = mathieu_rhs(x + 0.5 * dt * k1x, v + 0.5 * dt * k1v, t + 0.5 * dt, delta, eps);
        let (k3x, k3v) = mathieu_rhs(x + 0.5 * dt * k2x, v + 0.5 * dt * k2v, t + 0.5 * dt, delta, eps);
        let (k4x, k4v) = mathieu_rhs(x + dt * k3x, v + dt * k3v, t + dt, delta, eps);
        x += (dt / 6.0) * (k1x + 2.0 * k2x + 2.0 * k3x + k4x);
        v += (dt / 6.0) * (k1v + 2.0 * k2v + 2.0 * k3v + k4v);
    }
    (x, v)
}

// Compute 2x2 monodromy matrix M(pi) = [ phi1(pi), phi2(pi) ]
fn monodromy(delta: f64, eps: f64, steps: usize) -> [[f64; 2]; 2] {
    let (x1, v1) = integrate_mathieu(1.0, 0.0, delta, eps, PI, steps);
    let (x2, v2) = integrate_mathieu(0.0, 1.0, delta, eps, PI, steps);
    [[x1, x2], [v1, v2]]
}

fn main() {
    let steps = 4000usize;

    // 1. Stable Floquet regime: delta = 0.5, eps = 0.2 -> |tr(M)| < 2, det(M) = 1
    let m_stab = monodromy(0.5, 0.2, steps);
    let det_stab = m_stab[0][0] * m_stab[1][1] - m_stab[0][1] * m_stab[1][0];
    let tr_stab = m_stab[0][0] + m_stab[1][1];
    let det_stab_err = (det_stab - 1.0).abs();

    // 2. Unstable 1:2 parametric resonance tongue: delta = 1.0, eps = 0.5
    //    tr(M) < -2 -> real Floquet multipliers mu_1 < -1 < mu_2 < 0, mu_1 * mu_2 = 1!
    let m_res = monodromy(1.0, 0.5, steps);
    let det_res = m_res[0][0] * m_res[1][1] - m_res[0][1] * m_res[1][0];
    let tr_res = m_res[0][0] + m_res[1][1];
    let det_res_err = (det_res - 1.0).abs();
    let disc = tr_res * tr_res - 4.0 * det_res;
    assert!(disc > 0.0, "Resonance discriminant must be positive");
    let mu1 = 0.5 * (tr_res - disc.sqrt()); // |mu1| > 1
    let mu2 = 0.5 * (tr_res + disc.sqrt()); // |mu2| < 1
    let floquet_exp = mu1.abs().ln() / PI;  // exact ~ eps/4 = 0.125!

    // 3. Verify 10-period exponential blowup vs naive time-averaged oscillator (eps = 0, delta = 1)
    let (x10, v10) = integrate_mathieu(1.0, 0.0, 1.0, 0.5, 10.0 * PI, 40_000);
    let amp_10_res = (x10 * x10 + v10 * v10).sqrt();

    // HONEST FAILURE WALL: Time-averaged autonomous system x'' + delta*x = 0 (averaging cos(2t) -> 0)
    // has tr(M_avg) = 2*cos(pi*sqrt(1)) = -2.0 (marginally bounded, amp == 1.0 forever!),
    // completely missing the > 35x parametric resonance explosion over 10 forcing periods!
    let (x10_avg, v10_avg) = integrate_mathieu(1.0, 0.0, 1.0, 0.0, 10.0 * PI, 40_000);
    let amp_10_avg = (x10_avg * x10_avg + v10_avg * v10_avg).sqrt();
    let wall_blowup_ratio = amp_10_res / amp_10_avg;

    println!("=== FLOQUET-MATHIEU PARAMETRIC RESONANCE & AVERAGING WALL ORACLE ===");
    println!("stable(d=0.5,e=0.2): det={:.15} (err={:.3e}), tr={:.12} (|tr|<2)", det_stab, det_stab_err, tr_stab);
    println!("resonant(d=1.0,e=0.5): det={:.15} (err={:.3e}), tr={:.12} (tr<-2)", det_res, det_res_err, tr_res);
    println!("multipliers: mu1={:.12}, mu2={:.12}, mu1*mu2={:.15}, Floquet_exp={:.9}",
             mu1, mu2, mu1 * mu2, floquet_exp);
    println!("wall_10_periods: exact_Mathieu_amp={:.6}, time_averaged_amp={:.6}, blowup_ratio={:.4}x",
             amp_10_res, amp_10_avg, wall_blowup_ratio);

    assert!(det_stab_err < 1.0e-12);
    assert!(tr_stab.abs() < 1.9);
    assert!(det_res_err < 1.0e-12);
    assert!(tr_res < -2.1, "1:2 Mathieu tongue must have tr < -2");
    assert!(floquet_exp > 0.11 && floquet_exp < 0.14);
    assert!((amp_10_avg - 1.0).abs() < 1.0e-10);
    assert!(wall_blowup_ratio > 30.0, "Parametric resonance must blow past time-averaged oscillator by >30x");
    println!("ALL FLOQUET-MATHIEU & AVERAGING WALL CHECKS PASSED");
}
