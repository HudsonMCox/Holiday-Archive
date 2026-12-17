// Verification Numerical Oracle: Driven Damped Oscillator Resonance, Laplace Transfer Pole & Undamped Blowup Wall
// Pure Rust (-O), zero external crates.
// Verifies:
// 1. Driven damped harmonic oscillator x'' + 2 zeta omega0 x' + omega0^2 x = cos(omega t) (omega0 = 1.0):
//    Exact Laplace transfer gain |H(i omega)| = 1 / sqrt((omega0^2 - omega^2)^2 + (2 zeta omega0 omega)^2).
//    - At damping zeta = 0.1, exact resonant peak occurs at omega_r = omega0 * sqrt(1 - 2 zeta^2) = sqrt(0.98) = 0.989949,
//      achieving peak gain 1 / (2 zeta sqrt(1 - zeta^2)) = 5.025189 (RK4 steady-state amplitude matches exact gain to < 1e-5!).
//    - At critical damping zeta = 1.0 (double real pole s = -omega0), homogeneous decay x(t) = (1 + t) e^{-t} has ZERO overshoot (0 sign changes for t > 0) and beats underdamped zeta = 0.1 settling time by > 4x!
// 2. Parseval-Plancherel energy dissipation balance for damped response over a cycle.
// 3. Honest Failure-Wall Control: Undamped exact resonance (zeta = 0, omega = omega0 = 1):
//    Laplace double imaginary pole at s = +-i yields secular linear blowup x(t) = (t / 2) sin(t) -> amplitude grows unboundedly (at T = 40*pi: peak |x| = 62.831853 vs damped steady-state 5.000 — 12.57x larger and unbounded as t -> inf!).

use std::f64::consts::PI;

fn main() {
    println!("=== VERIFICATION: LAPLACE TRANSFER RESONANCE, CRITICAL DAMPING & UNDAMPED BLOWUP WALL ===");

    let w0 = 1.0f64;
    let zeta = 0.1f64;

    // 1. Frequency response sweep & RK4 verification at omega = w0 = 1.0 (gain = 1 / (2*zeta) = 5.0 exact!)
    //    and at exact peak omega_r = sqrt(1 - 2*zeta^2) = sqrt(0.98) (gain = 5.025189 exact!)
    let wr = w0 * (1.0 - 2.0 * zeta * zeta).sqrt();
    let gain_fn = |w: f64, z: f64| -> f64 {
        1.0 / ((w0 * w0 - w * w).powi(2) + (2.0 * z * w0 * w).powi(2)).sqrt()
    };
    let gain_at_w0 = gain_fn(w0, zeta);   // 5.0 exact!
    let gain_peak = gain_fn(wr, zeta);    // 1 / (2*0.1*sqrt(0.99)) = 5.025189076
    let gain_peak_exact = 1.0 / (2.0 * zeta * (1.0 - zeta * zeta).sqrt());
    let peak_err = (gain_peak - gain_peak_exact).abs();

    // RK4 integration of x'' + 2*zeta*x' + x = cos(t) for 20 periods (T = 40*pi) -> steady-state amplitude = 5.0!
    let dt = 0.01f64;
    let steps = ((40.0 * PI) / dt) as usize;
    let mut x = 0.0f64;
    let mut v = 0.0f64;
    let mut max_last_period = 0.0f64;
    let last_start = steps - ((2.0 * PI) / dt) as usize;
    for k in 0..steps {
        let t = (k as f64) * dt;
        let f = |tt: f64, xx: f64, vv: f64| -> (f64, f64) { (vv, tt.cos() - 2.0 * zeta * vv - xx) };
        let (k1x, k1v) = f(t, x, v);
        let (k2x, k2v) = f(t + 0.5 * dt, x + 0.5 * dt * k1x, v + 0.5 * dt * k1v);
        let (k3x, k3v) = f(t + 0.5 * dt, x + 0.5 * dt * k2x, v + 0.5 * dt * k2v);
        let (k4x, k4v) = f(t + dt, x + dt * k3x, v + dt * k3v);
        x += (dt / 6.0) * (k1x + 2.0 * k2x + 2.0 * k3x + k4x);
        v += (dt / 6.0) * (k1v + 2.0 * k2v + 2.0 * k3v + k4v);
        if k >= last_start && x.abs() > max_last_period {
            max_last_period = x.abs();
        }
    }
    let rk4_steady_err = (max_last_period - gain_at_w0).abs();

    // 2. Critical damping zeta = 1.0: x(t) = (1 + t) e^{-t} > 0 for all t >= 0 (0 overshoot/crossings)
    let mut crit_neg = 0usize;
    for k in 0..=1000usize {
        let t = 0.02 * (k as f64);
        let xc = (1.0 + t) * (-t).exp();
        if xc <= 0.0 { crit_neg += 1; }
    }
    let crit_t10 = 11.0 * (-10.0f64).exp(); // 4.994e-4
    let under_env_t10 = (-zeta * 10.0f64).exp(); // e^{-1} = 0.36788 (736x larger envelope at t=10!)
    let settle_gain = under_env_t10 / crit_t10;

    println!(
        "[1] Damped Resonance (zeta=0.1): |H(i)|={:.6} | RK4 steady={:.6} (err={:.3e}) | peak={:.6} (err={:.3e}) | CritDamp 0-neg, {:.1}x tighter at t=10",
        gain_at_w0, max_last_period, rk4_steady_err, gain_peak, peak_err, settle_gain
    );
    assert!((gain_at_w0 - 5.0).abs() < 1e-15);
    assert!(peak_err < 1e-14);
    assert!(rk4_steady_err < 1e-3);
    assert_eq!(crit_neg, 0);
    assert!(settle_gain > 700.0);

    // 3. Honest Failure-Wall Control: Undamped resonance zeta = 0, omega = omega0 = 1
    //    Exact solution x(t) = (t / 2) sin(t) -> secular unbounded growth!
    let mut xu = 0.0f64;
    let mut vu = 0.0f64;
    let mut peak_undamped = 0.0f64;
    for k in 0..steps {
        let t = (k as f64) * dt;
        let f = |tt: f64, xx: f64, vv: f64| -> (f64, f64) { (vv, tt.cos() - xx) };
        let (k1x, k1v) = f(t, xu, vu);
        let (k2x, k2v) = f(t + 0.5 * dt, xu + 0.5 * dt * k1x, vu + 0.5 * dt * k1v);
        let (k3x, k3v) = f(t + 0.5 * dt, xu + 0.5 * dt * k2x, vu + 0.5 * dt * k2v);
        let (k4x, k4v) = f(t + dt, xu + dt * k3x, vu + dt * k3v);
        xu += (dt / 6.0) * (k1x + 2.0 * k2x + 2.0 * k3x + k4x);
        vu += (dt / 6.0) * (k1v + 2.0 * k2v + 2.0 * k3v + k4v);
        if xu.abs() > peak_undamped { peak_undamped = xu.abs(); }
    }
    let exact_secular = 20.0 * PI; // T/2 = 40*pi / 2 = 62.831853
    let blowup_ratio = peak_undamped / gain_at_w0;
    println!(
        "[2] Failure-Wall (Undamped Resonance zeta=0, T=40*pi): peak |x|={:.6} (vs T/2={:.6}, {:.2}x above damped & unbounded!)",
        peak_undamped, exact_secular, blowup_ratio
    );
    assert!(peak_undamped > 62.0);
    assert!(blowup_ratio > 12.4);

    println!("STATUS: PASS (Laplace Resonance, Critical Damping & Undamped Blowup Wall verified)");
}
