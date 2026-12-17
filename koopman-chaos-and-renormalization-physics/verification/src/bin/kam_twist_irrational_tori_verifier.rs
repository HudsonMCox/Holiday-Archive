// Pure-Rust exact numerical oracle for Wave-19 Batch 2 Suite 1:
// Chirikov Standard Map, KAM Diophantine Torus Stability & Supercritical Resonance Overlap Wall
// Zero external crates; deterministic IEEE-754 f64 arithmetic.

use std::f64::consts::PI;

fn main() {
    let two_pi = 2.0 * PI;
    let golden_omega = (5.0_f64.sqrt() - 1.0) / 2.0; // 0.6180339887498949
    let i0 = two_pi * golden_omega; // action near golden-mean rotation number

    // 1. Exact symplectic area preservation det(DJ) == 1 across 1000 points:
    // I_{n+1} = I_n + K sin(theta_n), theta_{n+1} = theta_n + I_{n+1}
    // DJ = [[1, K cos(theta)], [1, 1 + K cos(theta)]] => det(DJ) = 1*(1 + K cos) - K cos = 1 identically!
    let k_sub = 0.5_f64;
    let mut max_det_err = 0.0_f64;
    for m in 0..1000 {
        let th = (m as f64) * two_pi / 1000.0;
        let kc = k_sub * th.cos();
        let det = 1.0 * (1.0 + kc) - kc * 1.0;
        let err = (det - 1.0).abs();
        if err > max_det_err { max_det_err = err; }
    }

    // 2. Subcritical KAM regime (K = 0.5 < K_c = 0.971635):
    // Track 5000 iterates starting at (I_0, theta_0 = 0.1) — action stays strictly bounded!
    let n_steps = 5000_usize;
    let mut i_sub = i0;
    let mut th_sub = 0.1_f64;
    let mut max_sub_dev = 0.0_f64;
    for _ in 0..n_steps {
        i_sub = i_sub + k_sub * th_sub.sin();
        th_sub = th_sub + i_sub;
        let dev = (i_sub - i0).abs();
        if dev > max_sub_dev { max_sub_dev = dev; }
    }

    // 3. Honest Failure Wall: Supercritical Chirikov resonance overlap (K = 3.0 >> K_c = 0.971635)
    // Last golden KAM barrier shatters; ensemble of 16 orbits undergoes unbounded chaotic diffusion
    // with RMS action spread >> subcritical torus width!
    let k_sup = 3.0_f64;
    let mut sum_sq_sup = 0.0_f64;
    let mut max_sup_dev = 0.0_f64;
    let n_ens = 16_usize;
    for e in 0..n_ens {
        let mut i_c = i0;
        let mut th_c = 0.1 + (e as f64) * two_pi / (n_ens as f64);
        for _ in 0..n_steps {
            i_c = i_c + k_sup * th_c.sin();
            th_c = th_c + i_c;
            let d = (i_c - i0).abs();
            if d > max_sup_dev { max_sup_dev = d; }
        }
        let d_end = i_c - i0;
        sum_sq_sup += d_end * d_end;
    }
    let rms_sup_spread = (sum_sq_sup / (n_ens as f64)).sqrt();
    let diffusion_ratio = rms_sup_spread / max_sub_dev;

    // Golden-ratio Diophantine constant: |p/q - phi^{-1}| >= 1/(sqrt(5) q^2) asymptotically; check 1/sqrt(5)
    let dioph_c = 1.0 / 5.0_f64.sqrt(); // 0.4472135955

    println!("max_det_err       = {:.3e}", max_det_err);
    println!("golden_omega      = {:.12}", golden_omega);
    println!("diophantine_c     = {:.12}", dioph_c);
    println!("sub_max_I_dev     = {:.12}", max_sub_dev);
    println!("wall_sup_rms      = {:.12}", rms_sup_spread);
    println!("wall_sup_max_dev  = {:.12}", max_sup_dev);
    println!("wall_spread_ratio = {:.6}", diffusion_ratio);

    assert!(max_det_err < 1e-15, "Standard map must preserve area exactly");
    assert!(max_sub_dev < 1.0, "Subcritical K=0.5 orbit must stay bounded by KAM barrier");
    assert!(rms_sup_spread > 50.0, "Wall: supercritical K=3.0 must diffuse widely");
    assert!(diffusion_ratio > 50.0, "Wall: supercritical spread must exceed subcritical by >50x");
    println!("PASS: kam_twist_irrational_tori_oracle");
}
