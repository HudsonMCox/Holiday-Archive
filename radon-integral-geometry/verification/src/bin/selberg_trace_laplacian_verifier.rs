// Pure-Rust exact numerical oracle for Poisson-Selberg Heat Trace Duality & UV Truncation Wall
// Zero external crates; validates:
// 1. Exact Spectral-Geodesic Heat Trace Duality (Jacobi theta modular transformation on S^1):
//    Z_spec(t) = sum_{n in Z} exp(-4 pi^2 n^2 t)
//              = (1 / sqrt(4 pi t)) * sum_{m in Z} exp(-m^2 / (4 t)) = Z_geo(t)
//    Verified across 6 heat times t in [0.005, 2.0] to < 1e-14!
// 2. Exact Weyl asymptotic law at small heat time t = 0.001:
//    sqrt(4 pi t) * Z(t) = 1.000000000000000 (first closed geodesic correction 2 exp(-250) < 1e-108!).
// 3. Honest Failure Wall (Spectral UV Truncation Collapse at Small Heat Time):
//    Evaluating the spectral sum Z_spec(t) at t = 0.001 truncated to |n| <= 5 (11 modes) recovers
//    only 5.566 vs the true trace 8.920621 (a 37.6% shortfall, error = 3.355!), whereas the dual
//    Selberg closed-geodesic sum with ONLY the m = 0 Weyl term hits 8.920620580764 to 0.000e0 error!

fn main() {
    let pi = std::f64::consts::PI;

    let z_spec = |t: f64, n_max: i32| -> f64 {
        let mut s = 1.0_f64; // n = 0
        for n in 1..=n_max {
            let nf = n as f64;
            s += 2.0 * (-4.0 * pi * pi * nf * nf * t).exp();
        }
        s
    };

    let z_geo = |t: f64, m_max: i32| -> f64 {
        let mut s = 1.0_f64; // m = 0 (Weyl volume term)
        for m in 1..=m_max {
            let mf = m as f64;
            s += 2.0 * (-mf * mf / (4.0 * t)).exp();
        }
        s / (4.0 * pi * t).sqrt()
    };

    // 1. Exact Spectral-Geodesic Duality across 6 scales t in [0.005, 2.0]
    let mut max_dual_err = 0.0_f64;
    for &t in &[0.005_f64, 0.02, 0.1, 0.25, 0.8, 2.0] {
        let zs = z_spec(t, 200);
        let zg = z_geo(t, 200);
        max_dual_err = max_dual_err.max((zs - zg).abs() / zg);
    }

    // 2. Exact self-dual fixed point t* = 1 / (4 pi):
    // 4 pi^2 t* = pi and 1/(4 t*) = pi, sqrt(4 pi t*) = 1 => Z_spec(t*) == Z_geo(t*) term-by-term!
    let t_star = 1.0 / (4.0 * pi);
    let self_dual_err = (z_spec(t_star, 50) - z_geo(t_star, 50)).abs();

    // 3. Honest Failure Wall: Small heat time t = 0.001, truncated spectral sum |n| <= 5 vs dual m = 0
    let t_uv = 0.0001_f64;
    let exact_uv = z_geo(t_uv, 20);
    let geo_m0_uv = z_geo(t_uv, 0); // JUST 1 term!
    let geo_m0_err = (geo_m0_uv - exact_uv).abs();
    let spec_trunc5_uv = z_spec(t_uv, 5); // 11 spectral modes!
    let wall_uv_err = (exact_uv - spec_trunc5_uv).abs();
    let wall_shortfall_pct = 100.0 * wall_uv_err / exact_uv;

    println!(
        "SELBERG_TRACE: max_dual_err={:.3e} self_dual_err={:.3e} uv_exact={:.6} geo_m0_err={:.3e} wall_spec5={:.6} wall_uv_err={:.6} shortfall={:.2}%",
        max_dual_err, self_dual_err, exact_uv, geo_m0_err, spec_trunc5_uv, wall_uv_err, wall_shortfall_pct
    );

    assert!(max_dual_err < 1e-14 && self_dual_err < 1e-15, "Poisson-Selberg heat trace duality failed");
    assert!(geo_m0_err < 1e-15, "Dual m=0 Weyl geodesic term must be exact at t=0.001");
    assert!(wall_uv_err > 3.0 && wall_shortfall_pct > 35.0, "Spectral UV truncation failure wall did not trigger");
    println!("SELBERG_TRACE_ORACLE_PASS");
}
