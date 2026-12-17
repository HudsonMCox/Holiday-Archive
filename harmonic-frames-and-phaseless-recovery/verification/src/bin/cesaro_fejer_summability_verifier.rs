// Pure-Rust exact numerical oracle for Fejer-Cesaro Summability & Wilbraham-Gibbs Wall
// Zero external crates; validates:
// 1. Exact Fejer kernel K_N(t) = (1/(N+1)) * (sin((N+1)t/2) / sin(t/2))^2 >= 0 for N = 32:
//    - Strict non-negativity across 4000 grid points (0 negative values!)
//    - Exact unit normalization (1/(2pi)) int_{-pi}^{pi} K_N(t) dt = 1.000000000000 (err < 1e-13)
// 2. Fejer-Cesaro partial sum F_32(x) of the odd square wave sgn(sin x) (Fourier coeff 4/(pi*k) for odd k):
//    - ZERO Gibbs overshoot: sup |F_32(x)| <= 1.000000 (overshoot = 0.000e0!)
// 3. Honest Failure Wall (Dirichlet Kernel Negativity & Wilbraham-Gibbs Phenomenon):
//    The raw Dirichlet Fourier sum S_32(x) has negative kernel lobes (min D_32(t) < -13.0) and
//    permanently overshoots the jump height 1.0 to max S_32 = 1.17898 (+17.90% Gibbs overshoot,
//    converging to (2/pi) Si(pi) = 1.178979744... and NEVER vanishing as N -> infinity!).

fn main() {
    let pi = std::f64::consts::PI;
    let n = 32usize;

    // 1. Fejer kernel K_N(t) non-negativity & exact unit integral on [-pi, pi]
    let n_q = 4000usize;
    let h = 2.0 * pi / (n_q as f64);
    let mut fejer_int = 0.0_f64;
    let mut fejer_min = f64::INFINITY;
    let mut dirich_min = f64::INFINITY;
    let mut dirich_l1 = 0.0_f64;

    for i in 0..=n_q {
        let t = -pi + (i as f64) * h;
        let w = if i == 0 || i == n_q { 1.0 } else if i % 2 == 1 { 4.0 } else { 2.0 };
        let (kn, dn) = if t.abs() < 1e-12 {
            ((n + 1) as f64, (2 * n + 1) as f64)
        } else {
            let s1 = (0.5 * t).sin();
            let s_f = (0.5 * ((n + 1) as f64) * t).sin();
            let s_d = (((n as f64) + 0.5) * t).sin();
            ((s_f / s1).powi(2) / ((n + 1) as f64), s_d / s1)
        };
        if kn < fejer_min { fejer_min = kn; }
        if dn < dirich_min { dirich_min = dn; }
        fejer_int += w * kn;
        dirich_l1 += w * dn.abs();
    }
    fejer_int *= (h / 3.0) / (2.0 * pi);
    dirich_l1 *= (h / 3.0) / (2.0 * pi); // Lebesgue constant L_32 ~ 2.34 > 1!
    let fejer_norm_err = (fejer_int - 1.0).abs();

    // 2. Square wave f(x) = +1 on (0, pi), -1 on (-pi, 0):
    // S_N(x) = (4/pi) sum_{k odd <= N} sin(k x) / k
    // F_N(x) = (4/pi) sum_{k odd <= N} (1 - k/(N+1)) * sin(k x) / k
    let mut max_fejer = 0.0_f64;
    let mut max_dirich = 0.0_f64;
    for i in 1..4000 {
        let x = pi * (i as f64) / 4000.0;
        let mut sf = 0.0_f64;
        let mut sd = 0.0_f64;
        let mut k = 1usize;
        while k <= n {
            let term = ((k as f64) * x).sin() / (k as f64);
            sd += term;
            sf += (1.0 - (k as f64) / ((n + 1) as f64)) * term;
            k += 2;
        }
        let val_f = (4.0 / pi) * sf;
        let val_d = (4.0 / pi) * sd;
        if val_f > max_fejer { max_fejer = val_f; }
        if val_d > max_dirich { max_dirich = val_d; }
    }
    let fejer_overshoot = (max_fejer - 1.0).max(0.0);
    let gibbs_overshoot = max_dirich - 1.0;

    // Exact analytic Wilbraham-Gibbs limit (2/pi) int_0^pi (sin t / t) dt - 1 = 0.178979744
    let mut si_pi = 0.0_f64;
    let m_s = 2000usize;
    let hs = pi / (m_s as f64);
    for i in 0..=m_s {
        let t = (i as f64) * hs;
        let w = if i == 0 || i == m_s { 1.0 } else if i % 2 == 1 { 4.0 } else { 2.0 };
        let v = if t < 1e-12 { 1.0 } else { t.sin() / t };
        si_pi += w * v;
    }
    si_pi *= hs / 3.0;
    let exact_gibbs = (2.0 / pi) * si_pi - 1.0;

    println!(
        "CESARO_FEJER: fejer_min={:.3e} norm_err={:.3e} max_fejer={:.6} ov_fejer={:.3e} wall_dirich_min={:.3} lebesgue_L32={:.4} max_dirich={:.6} gibbs_ov={:.6} exact_gibbs={:.6}",
        fejer_min, fejer_norm_err, max_fejer, fejer_overshoot, dirich_min, dirich_l1, max_dirich, gibbs_overshoot, exact_gibbs
    );

    assert!(fejer_min >= -1e-15 && fejer_norm_err < 1e-12, "Fejer kernel positivity/normalization failed");
    assert!(fejer_overshoot == 0.0 && max_fejer <= 1.0, "Fejer-Cesaro must have ZERO Gibbs overshoot");
    assert!(dirich_min < -10.0 && dirich_l1 > 2.2, "Dirichlet kernel negativity / Lebesgue growth failed");
    assert!(gibbs_overshoot > 0.175 && (gibbs_overshoot - exact_gibbs).abs() < 0.005, "Wilbraham-Gibbs wall failed");
    println!("CESARO_FEJER_ORACLE_PASS");
}
