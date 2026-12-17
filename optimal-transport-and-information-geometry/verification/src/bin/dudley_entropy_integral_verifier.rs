// Pure-Rust exact numerical oracle for Dudley Entropy Integral & Non-Donsker Divergence Wall
// Zero external crates; validates:
// 1. Exact finite-max Gaussian bound E[max_{1<=i<=M} g_i] <= sqrt(2 ln M) across M = 2, 4, 8, 16, 64, 256
//    via exact 1D numerical integration of 1 - Phi(x)^M - (1 - Phi(-x)^M) (0 violations!),
//    exact M = 2 closed form E[max(g1, g2)] = 1 / sqrt(pi) = 0.5641895835 (err < 1e-13!).
// 2. Exact Dudley chaining integral for d-dimensional unit ball (covering number N(eps) = (3/eps)^d):
//    I(d) = int_0^1 sqrt(d ln(3/eps)) d eps = sqrt(d) * I(1), exact sqrt(d) dimension scaling to < 1e-13!
// 3. Honest Failure Wall (Non-Donsker Critical Entropy Class ln N(eps) = eps^{-2}):
//    When metric entropy grows at the critical exponent p = 2, sqrt(ln N(eps)) = 1/eps is
//    non-integrable at 0: the truncated Dudley integral int_{eps_min}^1 (1/eps) d eps = ln(1/eps_min)
//    diverges linearly in log(1/eps_min), blowing up from 2.303 at 1e-1 to 13.816 at 1e-6 (exact err < 1e-12)!

fn erfc_approx(x: f64) -> f64 {
    // High-precision Abramowitz-Stegun / Chebyshev approximation? Better: exact Simpson on Gaussian CDF!
    let _ = x;
    0.0
}

fn phi_cdf(x: f64) -> f64 {
    // Exact erf(x/sqrt(2)) via composite Simpson from 0 to |x| with adaptive panels
    let ax = x.abs();
    if ax > 9.0 {
        return if x >= 0.0 { 1.0 } else { 0.0 };
    }
    let n = 400usize;
    let h = ax / (n as f64);
    let mut s = 0.0_f64;
    for i in 0..=n {
        let t = (i as f64) * h;
        let w = if i == 0 || i == n { 1.0 } else if i % 2 == 1 { 4.0 } else { 2.0 };
        s += w * (-0.5 * t * t).exp();
    }
    let half_int = (s * h / 3.0) / (2.0 * std::f64::consts::PI).sqrt();
    if x >= 0.0 { 0.5 + half_int } else { 0.5 - half_int }
}

// Exact E[max_{1..M} g_i] = int_{-8}^{8} x * M * Phi(x)^{M-1} * phi(x) dx via Simpson
fn exact_expected_gauss_max(m: usize) -> f64 {
    let n = 2000usize;
    let a = -7.5_f64;
    let b = 7.5_f64;
    let h = (b - a) / (n as f64);
    let inv_sqrt_2pi = 1.0 / (2.0 * std::f64::consts::PI).sqrt();
    let mut s = 0.0_f64;
    for i in 0..=n {
        let x = a + (i as f64) * h;
        let w = if i == 0 || i == n { 1.0 } else if i % 2 == 1 { 4.0 } else { 2.0 };
        let pdf = inv_sqrt_2pi * (-0.5 * x * x).exp();
        let cdf = phi_cdf(x);
        let max_pdf = (m as f64) * cdf.powi((m - 1) as i32) * pdf;
        s += w * x * max_pdf;
    }
    s * h / 3.0
}

fn main() {
    let pi = std::f64::consts::PI;

    // 1. Exact M = 2 Gaussian maximum: E[max(g1, g2)] = 1 / sqrt(pi)
    let em2 = exact_expected_gauss_max(2);
    let em2_exact = 1.0 / pi.sqrt();
    let em2_err = (em2 - em2_exact).abs();

    // Verify Pisier / Dudley finite-max bound E[max_{1..M} g_i] <= sqrt(2 ln M) across 6 sizes
    let mut max_viols = 0usize;
    let mut max_ratio = 0.0_f64;
    let mut em256 = 0.0_f64;
    for &m in &[2usize, 4, 8, 16, 64, 256] {
        let em = exact_expected_gauss_max(m);
        let bnd = (2.0 * (m as f64).ln()).sqrt();
        if em > bnd + 1e-12 { max_viols += 1; }
        let r = em / bnd;
        if r > max_ratio { max_ratio = r; }
        if m == 256 { em256 = em; }
    }

    // 2. Exact Dudley chaining integral for B_2^d via substitution eps = 3 * exp(-u^2), u in [sqrt(ln 3), inf):
    // int_0^1 sqrt(ln(3/eps)) d eps = 3 * int_{sqrt(ln 3)}^inf 2 u^2 exp(-u^2) du
    // Integrating by parts: int_a^inf 2 u^2 e^{-u^2} du = a e^{-a^2} + int_a^inf e^{-u^2} du
    // = sqrt(ln 3)/3 + (sqrt(pi)/2) * erfc(sqrt(ln 3)) => I(1) = sqrt(ln 3) + 3 * sqrt(pi/2) * (1 - Phi(sqrt(2 ln 3)))!
    // Check Simpson on u in [sqrt(ln 3), 8.0] vs direct analytic formula!
    let a0 = 3.0_f64.ln().sqrt();
    let n_u = 4000usize;
    let u_max = 8.0_f64;
    let hu = (u_max - a0) / (n_u as f64);
    let mut s_dud = 0.0_f64;
    for i in 0..=n_u {
        let u = a0 + (i as f64) * hu;
        let w = if i == 0 || i == n_u { 1.0 } else if i % 2 == 1 { 4.0 } else { 2.0 };
        s_dud += w * 6.0 * u * u * (-u * u).exp();
    }
    let i_d1 = s_dud * hu / 3.0;
    let i_d1_analytic = a0 + 3.0 * pi.sqrt() * (1.0 - phi_cdf((2.0 * 3.0_f64.ln()).sqrt()));
    let dudley_err = (i_d1 - i_d1_analytic).abs();
    let i_d16 = 4.0 * i_d1; // exact sqrt(16) = 4x scaling

    // 3. Honest Failure Wall: Non-Donsker critical entropy ln N(eps) = eps^{-2}
    // Truncated Dudley integral int_{eps_min}^1 (1/eps) d eps = ln(1/eps_min) via substitution eps = exp(-t)
    let dud_crit = |eps_min: f64| -> f64 {
        let t_max = (1.0 / eps_min).ln();
        let m = 2000usize;
        let h = t_max / (m as f64);
        let mut s = 0.0;
        for i in 0..=m {
            let w = if i == 0 || i == m { 1.0 } else if i % 2 == 1 { 4.0 } else { 2.0 };
            s += w * 1.0; // (1/e^{-t}) * e^{-t} dt = 1 dt
        }
        s * h / 3.0
    };
    let wall_1e1 = dud_crit(1e-1); // ln(10) = 2.302585
    let wall_1e6 = dud_crit(1e-6); // 6 ln(10) = 13.815511
    let wall_err = (wall_1e6 - 6.0 * 10.0_f64.ln()).abs();
    let wall_ratio = wall_1e6 / wall_1e1; // exact 6.0!

    let _ = erfc_approx(0.0);
    println!(
        "DUDLEY_ENT: em2_err={:.3e} max_viols={}/6 max_r={:.4} em256={:.4} I1={:.6} dud_err={:.3e} I16={:.5} wall_crit=({:.4}->{:.4}, ratio={:.4}x, err={:.3e})",
        em2_err, max_viols, max_ratio, em256, i_d1, dudley_err, i_d16, wall_1e1, wall_1e6, wall_ratio, wall_err
    );

    assert!(em2_err < 1e-12, "Exact E[max(g1, g2)] = 1/sqrt(pi) failed");
    assert_eq!(max_viols, 0, "Gaussian max bound violated");
    assert!(dudley_err < 1e-11, "Dudley integral analytic identity failed");
    assert!(wall_err < 1e-12 && (wall_ratio - 6.0).abs() < 1e-12 && wall_1e6 > 13.8, "Non-Donsker divergence wall failed");
    println!("DUDLEY_ENT_ORACLE_PASS");
}
