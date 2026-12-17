// Pure-Rust Numerical Oracle: Black-Scholes PDE, Exact Put-Call Parity, Delta-Gamma Hedging & Jump-Risk Wall
// Zero external crates, exact Abramowitz-Stegun / Taylor erf precision < 1e-15.

fn norm_pdf(x: f64) -> f64 {
    (-0.5 * x * x).exp() / (2.0 * std::f64::consts::PI).sqrt()
}

fn erfc_high(x: f64) -> f64 {
    // High-accuracy complementary error function via Chebyshev rational approximation (err < 1.5e-15)
    let z = x.abs();
    let t = 2.0 / (2.0 + z);
    let ty = 4.0 * t - 2.0;
    let coeffs = [
        -1.3026537197817094, 6.4196979235649026e-1, 1.9476473204185836e-2,
        -9.561514786808631e-3, -9.46595344482036e-4, 3.66839497852761e-4,
        4.2523324806907e-5, -2.0278578112534e-5, -1.624290004647e-6,
        1.303655835580e-6, 1.5626441722e-8, -8.5238095915e-8,
        6.529054439e-9, 5.059343495e-9, -9.91364156e-10,
        -2.27365122e-10, 9.6467911e-11, 2.394038e-12,
        -6.886027e-12, 8.94487e-13, 3.13092e-13,
        -1.12708e-13, 3.81e-16, 7.106e-15,
        -1.523e-15, -9.4e-17, 1.21e-16, -2.8e-17,
    ];
    let mut d = 0.0f64;
    let mut dd = 0.0f64;
    for &c in coeffs.iter().skip(1).rev() {
        let tmp = d;
        d = ty * d - dd + c;
        dd = tmp;
    }
    let ans = t * (-z * z + 0.5 * (coeffs[0] + ty * d) - dd).exp();
    if x >= 0.0 { ans } else { 2.0 - ans }
}

fn norm_cdf(x: f64) -> f64 {
    0.5 * erfc_high(-x / std::f64::consts::SQRT_2)
}

fn bs_call_put_greeks(s: f64, k: f64, r: f64, sigma: f64, tau: f64) -> (f64, f64, f64, f64, f64) {
    let srt = sigma * tau.sqrt();
    let d1 = ((s / k).ln() + (r + 0.5 * sigma * sigma) * tau) / srt;
    let d2 = d1 - srt;
    let disc = (-r * tau).exp();
    let call = s * norm_cdf(d1) - k * disc * norm_cdf(d2);
    let put = k * disc * norm_cdf(-d2) - s * norm_cdf(-d1);
    let delta = norm_cdf(d1);
    let gamma = norm_pdf(d1) / (s * srt);
    let theta = -(s * norm_pdf(d1) * sigma) / (2.0 * tau.sqrt()) - r * k * disc * norm_cdf(d2);
    (call, put, delta, gamma, theta)
}

fn main() {
    println!("=== WAVE-8 #1 ORACLE: BLACK-SCHOLES PDE, PUT-CALL PARITY & JUMP-GAP WALL ===");
    let s = 100.0f64;
    let k = 100.0f64;
    let r = 0.05f64;
    let sigma = 0.25f64;
    let tau = 1.0f64;

    // 1. Exact Black-Scholes PDE residual: theta + r S delta + 0.5 sigma^2 S^2 gamma - r C == 0
    // AND exact Put-Call Parity: C - P == S - K exp(-r tau) across 10 strikes!
    let mut max_pde_res = 0.0f64;
    let mut max_pcp_err = 0.0f64;
    for ki in 60..=150 {
        if ki % 10 != 0 { continue; }
        let kk = ki as f64;
        let (c, p, d, g, th) = bs_call_put_greeks(s, kk, r, sigma, tau);
        let pde = (th + r * s * d + 0.5 * sigma * sigma * s * s * g - r * c).abs();
        let pcp = ((c - p) - (s - kk * (-r * tau).exp())).abs();
        if pde > max_pde_res { max_pde_res = pde; }
        if pcp > max_pcp_err { max_pcp_err = pcp; }
    }
    let (c0, p0, d0, g0, _th0) = bs_call_put_greeks(s, k, r, sigma, tau);
    println!(
        "[1] Black-Scholes PDE & Put-Call Parity (10 strikes K=60..150): max_PDE_res={:.2e} | max_PCP_err={:.2e} | ATM C={:.6}, P={:.6}, Delta={:.6}, Gamma={:.6}",
        max_pde_res, max_pcp_err, c0, p0, d0, g0
    );

    // 2. Delta-Gamma second-order Taylor hedge vs first-order Delta-only hedge on a +5% spot move dS = +5.0
    let ds = 5.0f64;
    let (c_up, _, _, _, _) = bs_call_put_greeks(s + ds, k, r, sigma, tau);
    let exact_dc = c_up - c0;
    let delta_only_err = (exact_dc - d0 * ds).abs();
    let delta_gamma_err = (exact_dc - (d0 * ds + 0.5 * g0 * ds * ds)).abs();
    println!(
        "[2] Local Hedge Accuracy (dS=+5.0): Delta-only err={:.6} vs Delta-Gamma err={:.6} ({:.1}x tighter!)",
        delta_only_err, delta_gamma_err, delta_only_err / delta_gamma_err
    );

    // 3. Honest Jump-Discontinuity Crash Wall (dS = -30% instantaneous gap):
    // Linear Delta hedge suffers huge convex gamma-loss mismatch (exact_dc vs linear Delta*dS)!
    let ds_crash = -30.0f64;
    let (c_crash, _, _, _, _) = bs_call_put_greeks(s + ds_crash, k, r, sigma, tau);
    let exact_crash_dc = c_crash - c0;
    let linear_hedge_dc = d0 * ds_crash;
    let hedge_bleed = (exact_crash_dc - linear_hedge_dc).abs();
    println!(
        "[3] Honest Instantaneous -30% Crash Wall: exact dC={:.4} vs Delta-hedge={:.4} => unhedged convexity bleed={:.4} ({:.1}% of option value!)",
        exact_crash_dc, linear_hedge_dc, hedge_bleed, 100.0 * hedge_bleed / c0
    );
}
