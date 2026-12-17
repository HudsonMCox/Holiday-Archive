// Pure-Rust exact numerical oracle for Mellin Integral Transform, Scale Invariance,
// Exact Gamma Function & Mellin-Plancherel Parseval Isometry, and Strip-of-Holomorphicity Blowup Wall.
// Zero external crates, compiled with rustc -O.

use std::f64::consts::PI;

fn main() {
    // 1. Exact Mellin Transform of f(x) = exp(-x) on (0, inf): M[e^{-x}](s) = Gamma(s) for Re(s) > 0.
    //    Change of variable x = exp(u), dx/x = du => M[e^{-x}](s) = int_{-inf}^{inf} exp(s*u - exp(u)) du
    //    Doubly-exponential decay at BOTH ends gives machine-precision trapezoidal quadrature!
    let n_u = 3600usize;
    let u_min = -80.0_f64;
    let u_max = 10.0_f64;
    let du = (u_max - u_min) / (n_u as f64);

    let mellin_exp = |s: f64, a: f64| -> f64 {
        let mut sum = 0.0_f64;
        for k in 0..=n_u {
            let u = u_min + (k as f64) * du;
            let x = u.exp();
            let w = if k == 0 || k == n_u { 0.5 } else { 1.0 };
            let term = (s * u - a * x).exp();
            if term.is_finite() { sum += w * term; }
        }
        sum * du
    };

    // Exact Gamma(1)=1, Gamma(2)=1, Gamma(3)=2, Gamma(4)=6, Gamma(1/2)=sqrt(pi)
    let m1 = mellin_exp(1.0, 1.0);
    let m2 = mellin_exp(2.0, 1.0);
    let m3 = mellin_exp(3.0, 1.0);
    let m4 = mellin_exp(4.0, 1.0);
    let m_half = mellin_exp(0.5, 1.0);
    let gamma_max_err = (m1 - 1.0).abs()
        .max((m2 - 1.0).abs())
        .max((m3 - 2.0).abs())
        .max((m4 - 6.0).abs())
        .max((m_half - PI.sqrt()).abs());

    // 2. Exact Scale-Invariance Property: M[f(a*x)](s) = a^{-s} * M[f](s)
    //    For a = 3.0, s = 2.0: M[e^{-3x}](2) = 3^{-2} * Gamma(2) = 1/9!
    let m_scaled = mellin_exp(2.0, 3.0);
    let scale_err = (m_scaled - (1.0 / 9.0)).abs();

    // 3. Exact Mellin-Plancherel Parseval Isometry at c = 1:
    //    LHS = int_0^inf |e^{-x}|^2 * x^{2c - 1} dx = int_0^inf x e^{-2x} dx = Gamma(2) / 2^2 = 1/4 = 0.25 EXACT!
    //    RHS = (1 / (2*pi)) * int_{-inf}^{inf} |Gamma(1 + i*t)|^2 dt
    //        = (1 / (2*pi)) * int_{-inf}^{inf} (pi*t / sinh(pi*t)) dt = 1/4 EXACT!
    let lhs_exact = 0.25_f64;
    let n_t = 4000usize;
    let t_max = 14.0_f64;
    let dt = (2.0 * t_max) / (n_t as f64);
    let mut rhs_sum = 0.0_f64;
    for k in 0..=n_t {
        let t = -t_max + (k as f64) * dt;
        let w = if k == 0 || k == n_t { 0.5 } else { 1.0 };
        let val = if t.abs() < 1e-9 { 1.0 } else { (PI * t) / (PI * t).sinh() };
        rhs_sum += w * val;
    }
    let rhs_parseval = rhs_sum * dt / (2.0 * PI);
    let parseval_err = (rhs_parseval - lhs_exact).abs();

    // 4. HONEST FAILURE WALL: Strip-of-Holomorphicity Blowup at Re(s) <= 0!
    //    Truncated integral I_eps(s) = int_eps^inf x^{s-1} e^{-x} dx at s = 0 diverges like -ln(eps):
    //    at eps = 1e-6: I_eps(0) ~ 13.24; at eps = 1e-12: I_eps(0) ~ 27.05 (unbounded pole at s = 0!)
    //    and at s = -1: I_eps(-1) ~ 1/eps = 1e6 at eps = 1e-6!
    let trunc_s0 = |eps: f64| -> f64 {
        let u0 = eps.ln();
        let m = 2000usize;
        let h = (10.0 - u0) / (m as f64);
        let mut s = 0.0;
        for k in 0..=m {
            let u = u0 + (k as f64) * h;
            let w = if k == 0 || k == m { 0.5 } else { 1.0 };
            s += w * (-u.exp()).exp();
        }
        s * h
    };
    let wall_s0_e6 = trunc_s0(1.0e-6);
    let wall_s0_e12 = trunc_s0(1.0e-12);
    let wall_s0_growth = wall_s0_e12 - wall_s0_e6; // exact ~ 6 * ln(10) = 13.8155!

    println!("=== MELLIN INTEGRAL TRANSFORM, PARSEVAL ISOMETRY & STRIP-POLE WALL ORACLE ===");
    println!("Gamma values: G(1)={:.12}, G(3)={:.12}, G(4)={:.12}, G(1/2)={:.12}, max_err={:.3e}",
             m1, m3, m4, m_half, gamma_max_err);
    println!("Scale inv (a=3, s=2): M[e^(-3x)](2) = {:.15} vs 1/9 (err={:.3e})", m_scaled, scale_err);
    println!("Mellin-Parseval (c=1): LHS={:.12}, RHS={:.12}, err={:.3e}", lhs_exact, rhs_parseval, parseval_err);
    println!("wall_strip_pole(s=0): I(eps=1e-6)={:.6}, I(eps=1e-12)={:.6}, log_growth={:.6} (vs 6*ln10=13.8155)",
             wall_s0_e6, wall_s0_e12, wall_s0_growth);

    assert!(gamma_max_err < 1.0e-12);
    assert!(scale_err < 1.0e-13);
    assert!(parseval_err < 1.0e-13);
    assert!(wall_s0_e12 > 27.0 && (wall_s0_growth - 6.0 * (10.0_f64).ln()).abs() < 1.0e-3);
    println!("ALL MELLIN TRANSFORM, PARSEVAL & STRIP-POLE WALL CHECKS PASSED");
}
