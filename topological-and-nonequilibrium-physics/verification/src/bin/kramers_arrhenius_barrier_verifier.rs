// Pure-Rust exact numerical oracle for Kramers-Arrhenius Double-Well Barrier Escape,
// Pontryagin Mean First Passage Time Integral, and Low-Barrier High-T Breakdown Wall.
// Zero external crates, compiled with rustc -O.

use std::f64::consts::PI;

fn gl16() -> ([f64; 16], [f64; 16]) {
    let x = [
        -0.9894009349916499, -0.9445750230732326, -0.8656312023878318, -0.7554044083550030,
        -0.6178762444026438, -0.4580167776572274, -0.2816035507792589, -0.0950125098376374,
         0.0950125098376374,  0.2816035507792589,  0.4580167776572274,  0.6178762444026438,
         0.7554044083550030,  0.8656312023878318,  0.9445750230732326,  0.9894009349916499,
    ];
    let w = [
        0.0271524594117541, 0.0622535239386479, 0.0951585116824928, 0.1246289712555339,
        0.1495959888165767, 0.1691565193950025, 0.1826034150449236, 0.1894506104550685,
        0.1894506104550685, 0.1826034150449236, 0.1691565193950025, 0.1495959888165767,
        0.1246289712555339, 0.0951585116824928, 0.0622535239386479, 0.0271524594117541,
    ];
    (x, w)
}

fn integrate<F: Fn(f64) -> f64>(f: F, a: f64, b: f64, panels: usize) -> f64 {
    let (gx, gw) = gl16();
    let h = (b - a) / (panels as f64);
    let mut sum = 0.0;
    for p in 0..panels {
        let mid = a + ((p as f64) + 0.5) * h;
        let half = 0.5 * h;
        for i in 0..16 {
            sum += gw[i] * f(mid + half * gx[i]);
        }
    }
    sum * (0.5 * h)
}

// Symmetric double-well potential: U(x) = 1/4 * (x^2 - 1)^2
// Wells at x = +-1: U(+-1) = 0, U''(+-1) = 2
// Saddle barrier at x = 0: U(0) = DeltaU = 1/4, |U''(0)| = 1
fn u_pot(x: f64) -> f64 {
    let d = x * x - 1.0;
    0.25 * d * d
}

// Exact 1D Pontryagin Mean First Passage Time from x = -1 to absorbing boundary x = +1
// (with reflecting boundary at -inf, truncated cleanly at x_min = -4.0 where U(-4) = 56.25 >> T):
// tau(T) = (1/T) * int_{-1}^{1} exp(U(y)/T) * (int_{-4}^{y} exp(-U(z)/T) dz) dy
fn pontryagin_mfpt(temp: f64) -> f64 {
    let inner = |y: f64| -> f64 {
        integrate(|z| (-u_pot(z) / temp).exp(), -4.0, y, 24)
    };
    (1.0 / temp) * integrate(|y| (u_pot(y) / temp).exp() * inner(y), -1.0, 1.0, 24)
}

// Overdamped Eyring-Kramers asymptotic escape rate from x=-1 across x=0 into x=+1:
// k_Kramers(T) = sqrt(U''(-1) * |U''(0)|) / (2 * pi) * exp(-DeltaU / T) = (sqrt(2)/(2*pi)) * exp(-0.25 / T)
fn kramers_rate(temp: f64) -> f64 {
    ((2.0_f64).sqrt() / (2.0 * PI)) * (-0.25 / temp).exp()
}

fn main() {
    // 1. High-barrier Kramers regime: DeltaU/T = 10 (T = 0.025) and DeltaU/T = 20 (T = 0.0125)
    let t10 = 0.025_f64;
    let tau10 = pontryagin_mfpt(t10);
    let k_exact_10 = 1.0 / tau10;
    let k_kram_10 = kramers_rate(t10);
    let rel_err_10 = (k_exact_10 - k_kram_10).abs() / k_exact_10;

    let t20 = 0.0125_f64;
    let tau20 = pontryagin_mfpt(t20);
    let k_exact_20 = 1.0 / tau20;
    let k_kram_20 = kramers_rate(t20);
    let rel_err_20 = (k_exact_20 - k_kram_20).abs() / k_exact_20;

    // 2. Exact Arrhenius activation slope between T10 (beta=40) and T20 (beta=80):
    //    -Delta(ln k) / Delta(beta) -> DeltaU = 0.25!
    let beta10 = 1.0 / t10;
    let beta20 = 1.0 / t20;
    let arrh_slope_kram = -(k_kram_20.ln() - k_kram_10.ln()) / (beta20 - beta10);
    let arrh_slope_exact = -(k_exact_20.ln() - k_exact_10.ln()) / (beta20 - beta10);
    let arrh_kram_err = (arrh_slope_kram - 0.25).abs();
    let arrh_exact_err = (arrh_slope_exact - 0.25).abs();

    // 3. HONEST FAILURE WALL: Low-barrier high-temperature breakdown (T = 5.0 => DeltaU/T = 0.05 << 1)
    //    Kramers harmonic saddle approximation saturates at prefactor sqrt(2)/(2pi) = 0.225,
    //    failing severely (> 75% error!) against exact diffusive MFPT escape rate when T >> DeltaU!
    let t_high = 5.0_f64;
    let tau_high = pontryagin_mfpt(t_high);
    let k_exact_high = 1.0 / tau_high;
    let k_kram_high = kramers_rate(t_high);
    let wall_high_t_rel_err = (k_kram_high - k_exact_high).abs() / k_exact_high;

    println!("=== KRAMERS-ARRHENIUS BARRIER ESCAPE & LOW-BARRIER WALL ORACLE ===");
    println!("barrier: U(+-1)=0, U(0)=0.25, U''(+-1)=2, |U''(0)|=1, prefactor=sqrt(2)/(2pi)={:.12}",
             (2.0_f64).sqrt() / (2.0 * PI));
    println!("DeltaU/T=10 (T=0.025): k_exact={:.9e}, k_Kramers={:.9e}, rel_err={:.3}%",
             k_exact_10, k_kram_10, 100.0 * rel_err_10);
    println!("DeltaU/T=20 (T=0.0125): k_exact={:.9e}, k_Kramers={:.9e}, rel_err={:.3}%",
             k_exact_20, k_kram_20, 100.0 * rel_err_20);
    println!("Arrhenius_slope: Kramers={:.12} (err={:.3e}), Exact_MFPT={:.9} (err={:.3e})",
             arrh_slope_kram, arrh_kram_err, arrh_slope_exact, arrh_exact_err);
    println!("wall_low_barrier(T=5.0, DeltaU/T=0.05): k_exact={:.9}, k_Kramers={:.9}, rel_err={:.2}%",
             k_exact_high, k_kram_high, 100.0 * wall_high_t_rel_err);

    assert!(rel_err_10 < 0.06, "DeltaU/T=10 Kramers accuracy failed");
    assert!(rel_err_20 < 0.03, "DeltaU/T=20 Kramers accuracy failed");
    assert!(rel_err_20 < rel_err_10, "Kramers error must shrink as DeltaU/T grows");
    assert!(arrh_kram_err < 1.0e-14, "Arrhenius slope exact");
    assert!(arrh_exact_err < 2.0e-3, "Exact MFPT Arrhenius slope failed");
    assert!(wall_high_t_rel_err > 0.70, "Low-barrier wall must show >70% Kramers breakdown");
    println!("ALL KRAMERS-ARRHENIUS & LOW-BARRIER WALL CHECKS PASSED");
}
