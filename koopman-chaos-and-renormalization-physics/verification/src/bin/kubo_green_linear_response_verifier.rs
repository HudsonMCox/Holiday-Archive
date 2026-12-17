// Pure-Rust exact numerical oracle for Green-Kubo Linear Response, Einstein-Smoluchowski
// Diffusion Relation, Wiener-Khinchin Power Spectrum, and Undamped Ballistic Divergence Wall.
// Zero external crates, compiled with rustc -O.

use std::f64::consts::PI;

fn main() {
    // 1. Damped Brownian / Ornstein-Uhlenbeck Velocity Autocorrelation:
    //      C_v(t) = (k_B T / m) * exp(-gamma * t)
    //    Parameters: k_B T = 3.0, m = 1.5 => v_th^2 = k_B T / m = 2.0; damping gamma = 4.0!
    //    Exact Einstein-Smoluchowski Diffusion Coefficient:
    //      D = int_0^inf C_v(t) dt = (k_B T / m) / gamma = 2.0 / 4.0 = 0.500000 EXACT!
    let kbt = 3.0_f64;
    let mass = 1.5_f64;
    let v2 = kbt / mass; // exact 2.0
    let gamma = 4.0_f64;
    let d_exact = v2 / gamma; // exact 0.5

    // Numerical Green-Kubo integral via Simpson's rule on [0, T_max = 12] (exp(-48) < 1e-20!)
    let n_t = 16000usize;
    let t_max = 12.0_f64;
    let dt = t_max / (n_t as f64);
    let mut kubo_sum = 0.0_f64;
    for k in 0..=n_t {
        let t = (k as f64) * dt;
        let w = if k == 0 || k == n_t { 1.0 } else if k % 2 == 1 { 4.0 } else { 2.0 };
        kubo_sum += w * v2 * (-gamma * t).exp();
    }
    let d_kubo = kubo_sum * dt / 3.0;
    let kubo_err = (d_kubo - d_exact).abs();

    // 2. Exact Wiener-Khinchin Power Spectral Density S_v(w) = 2 * int_0^inf C_v(t) cos(w*t) dt
    //      = 2 * v2 * gamma / (w^2 + gamma^2) = 2 * D * gamma^2 / (w^2 + gamma^2)
    //    Check exact S_v(0) = 2 * D = 1.0, S_v(gamma) = D = 0.5, and Parseval Sum Rule:
    //      (1 / (2*pi)) * int_{-inf}^{inf} S_v(w) dw === C_v(0) = v2 = 2.0 EXACT!
    let sv_0 = 2.0 * d_exact; // exact 1.0
    let sv_g = 2.0 * d_exact * gamma * gamma / (gamma * gamma + gamma * gamma); // exact 0.5
    // Change variable w = gamma * tan(th) on (-pi/2, pi/2): dw / (w^2 + gamma^2) = dth / gamma!
    // So (1/(2*pi)) int_{-inf}^{inf} (2*v2*gamma/(w^2+gamma^2)) dw = (1/(2*pi)) * 2*v2 * int_{-pi/2}^{pi/2} dth = v2!
    let n_th = 2000usize;
    let dth = PI / (n_th as f64);
    let mut wk_sum = 0.0_f64;
    for k in 0..n_th {
        let th = -0.5 * PI + ((k as f64) + 0.5) * dth;
        let w = gamma * th.tan();
        let sv = 2.0 * v2 * gamma / (w * w + gamma * gamma);
        let jac = gamma / (th.cos() * th.cos());
        wk_sum += sv * jac * dth;
    }
    let wk_var = wk_sum / (2.0 * PI);
    let wk_err = (wk_var - v2).abs();

    // 3. HONEST FAILURE WALL: Undamped Ballistic Limit (gamma -> 0) breaks Green-Kubo Diffusion!
    //    When gamma = 0, C_v(t) === v2 = 2.0 forever (no memory decay):
    //    Running Kubo integral D(T) = int_0^T C_v(t) dt = 2.0 * T diverges linearly to +inf!
    //    At T = 10: D_ball(10) = 20.0; at T = 100: D_ball(100) = 200.0 (400x damped D = 0.5!)
    let wall_d_t10 = v2 * 10.0;
    let wall_d_t100 = v2 * 100.0;
    let wall_div_ratio = wall_d_t100 / d_exact; // exact 400.0!

    println!("=== GREEN-KUBO LINEAR RESPONSE, WIENER-KHINCHIN & BALLISTIC WALL ORACLE ===");
    println!("Green-Kubo D: num={:.12} vs exact kBT/(m*gamma)={:.12} (err={:.3e})", d_kubo, d_exact, kubo_err);
    println!("Wiener-Khinchin: S_v(0)={:.4} (2D), S_v(gamma)={:.4} (D), Parseval var={:.12} vs v2={:.12} (err={:.3e})",
             sv_0, sv_g, wk_var, v2, wk_err);
    println!("wall_ballistic(gamma=0): D(T=10)={:.1}, D(T=100)={:.1} ({:.1}x damped D, DIVERGES LINEARLY!)",
             wall_d_t10, wall_d_t100, wall_div_ratio);

    assert!(kubo_err < 1.0e-12);
    assert!(wk_err < 1.0e-13);
    assert!((sv_0 - 1.0).abs() < 1e-14 && (sv_g - 0.5).abs() < 1e-14);
    assert!((wall_div_ratio - 400.0).abs() < 1e-14);
    println!("ALL GREEN-KUBO, WIENER-KHINCHIN & BALLISTIC WALL CHECKS PASSED");
}
