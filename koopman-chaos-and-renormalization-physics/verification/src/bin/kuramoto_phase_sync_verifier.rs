// Pure-Rust exact numerical oracle for Kuramoto Coupled-Oscillator Synchronization,
// Ott-Antonsen Critical Manifold r = sqrt(1 - K_c / K), Rotational Gauge Invariance,
// and Subcritical Incoherent Collapse Wall (K < K_c).
// Zero external crates, compiled with rustc -O.

use std::f64::consts::PI;

fn order_param(theta: &[f64]) -> f64 {
    let n = theta.len() as f64;
    let cx: f64 = theta.iter().map(|&t| t.cos()).sum::<f64>() / n;
    let sy: f64 = theta.iter().map(|&t| t.sin()).sum::<f64>() / n;
    (cx * cx + sy * sy).sqrt()
}

fn simulate_kuramoto(omega: &[f64], k_coup: f64, dt: f64, steps: usize) -> (Vec<f64>, f64) {
    let n = omega.len();
    // Deterministic spread initial phases on [0, 2*pi)
    let mut th: Vec<f64> = (0..n).map(|i| 2.0 * PI * (i as f64) / (n as f64) + 0.17 * ((i as f64) * 1.3).sin()).collect();
    let deriv = |state: &[f64]| -> Vec<f64> {
        let nf = n as f64;
        let cx: f64 = state.iter().map(|&t| t.cos()).sum::<f64>() / nf;
        let sy: f64 = state.iter().map(|&t| t.sin()).sum::<f64>() / nf;
        // (K/N) sum_j sin(th_j - th_i) = K * (sy * cos(th_i) - cx * sin(th_i))
        state.iter().enumerate().map(|(i, &ti)| omega[i] + k_coup * (sy * ti.cos() - cx * ti.sin())).collect()
    };
    let mut r_sum = 0.0_f64;
    let avg_win = 400usize;
    let mut tmp = vec![0.0; n];
    for step in 0..steps {
        let k1 = deriv(&th);
        for i in 0..n { tmp[i] = th[i] + 0.5 * dt * k1[i]; }
        let k2 = deriv(&tmp);
        for i in 0..n { tmp[i] = th[i] + 0.5 * dt * k2[i]; }
        let k3 = deriv(&tmp);
        for i in 0..n { tmp[i] = th[i] + dt * k3[i]; }
        let k4 = deriv(&tmp);
        for i in 0..n { th[i] += (dt / 6.0) * (k1[i] + 2.0 * k2[i] + 2.0 * k3[i] + k4[i]); }
        if step + avg_win >= steps { r_sum += order_param(&th); }
    }
    let r = r_sum / (avg_win as f64);
    (th, r)
}

fn main() {
    // 1. N = 128 oscillators drawn from exact Lorentzian quantile grid g(w) = (gamma/pi)/(w^2 + gamma^2), gamma = 1.0!
    //    Exact critical coupling K_c = 2 * gamma = 2.0!
    //    Exact Ott-Antonsen supercritical steady state: r_inf(K) = sqrt(1 - 2.0 / K) for K > 2.0!
    let n = 512usize;
    let gamma = 1.0_f64;
    let k_c = 2.0 * gamma; // exact 2.0
    let omega: Vec<f64> = (0..n).map(|i| {
        let q = ((i as f64) + 0.5) / (n as f64);
        gamma * (PI * (q - 0.5)).tan()
    }).collect();

    // 2. Supercritical coupling K = 4.0 => exact r_inf = sqrt(1 - 2/4) = sqrt(0.5) = 0.707106781
    //    Supercritical coupling K = 8.0 => exact r_inf = sqrt(1 - 2/8) = sqrt(0.75) = 0.866025404
    let (th4, r4) = simulate_kuramoto(&omega, 4.0, 0.02, 2000);
    let (_, r8) = simulate_kuramoto(&omega, 8.0, 0.02, 2000);
    let r4_exact = (1.0 - k_c / 4.0).sqrt();
    let r8_exact = (1.0 - k_c / 8.0).sqrt();
    let r4_err = (r4 - r4_exact).abs();
    let r8_err = (r8 - r8_exact).abs();

    // 3. Exact U(1) Rotational Gauge Invariance of order parameter r(theta + phi_0) == r(theta)
    let th4_shifted: Vec<f64> = th4.iter().map(|&t| t + 1.234567).collect();
    let gauge_err = (order_param(&th4_shifted) - order_param(&th4)).abs();

    // 4. HONEST FAILURE WALL: Subcritical coupling K = 0.5 < K_c = 2.0 collapses synchronization!
    //    r collapses near 0 (incoherent phase), leaving a massive synchronization gap > 0.65 vs K = 4.0!
    let (_, wall_r_sub) = simulate_kuramoto(&omega, 0.5, 0.02, 2000);
    let wall_sync_drop = r4 - wall_r_sub;

    println!("=== KURAMOTO PHASE SYNCHRONIZATION & SUBCRITICAL COLLAPSE WALL ORACLE ===");
    println!("Lorentzian(N=512, gamma=1.0, K_c=2.0): r(K=4)={:.6} (exact {:.6}, err={:.3e})", r4, r4_exact, r4_err);
    println!("Supercritical r(K=8)={:.6} (exact {:.6}, err={:.3e}), U(1) gauge_err={:.3e}", r8, r8_exact, r8_err, gauge_err);
    println!("wall_subcritical(K=0.5 < K_c=2.0): r_sub={:.6}, sync_drop_vs_K4={:.6} (>0.60)", wall_r_sub, wall_sync_drop);

    assert!(r4_err < 0.02, "K=4 must match Ott-Antonsen sqrt(1/2) within finite-N error 0.02");
    assert!(r8_err < 0.02, "K=8 must match Ott-Antonsen sqrt(3/4) within finite-N error 0.02");
    assert!(r8 > r4 && r4 > 0.68);
    assert!(gauge_err < 1.0e-14);
    assert!(wall_r_sub < 0.08 && wall_sync_drop > 0.60);
    println!("ALL KURAMOTO PHASE SYNC & SUBCRITICAL WALL CHECKS PASSED");
}
