// Pure-Rust exact numerical oracle for Wave-15 Batch 1 (Suite 165):
// Special Relativity Lorentz Boost SO+(1,1), Rapidity Additivity & Galilean Superluminal Wall
// Zero external crates; compiles with `rustc -O`.

fn lorentz_boost(v: f64, t: f64, x: f64) -> (f64, f64) {
    let gamma = 1.0 / (1.0 - v * v).sqrt();
    (gamma * (t - v * x), gamma * (x - v * t))
}

fn main() {
    // 1. Exact Minkowski interval invariance s^2 = t^2 - x^2 (c = 1) across 20 boosts v in (-0.95, 0.95)
    let events = [(2.5_f64, 1.2), (1.0, 1.0), (0.8, 1.7), (5.0, -3.1)];
    let mut max_interval_err = 0.0_f64;
    let mut max_det_err = 0.0_f64;
    for k in -9..=9 {
        let v = (k as f64) * 0.1;
        let g = 1.0 / (1.0 - v * v).sqrt();
        // det([[g, -gv], [-gv, g]]) = g^2 (1 - v^2) == 1
        let det = g * g - (g * v) * (g * v);
        max_det_err = max_det_err.max((det - 1.0).abs());
        for &(t, x) in &events {
            let s2 = t * t - x * x;
            let (tp, xp) = lorentz_boost(v, t, x);
            let s2p = tp * tp - xp * xp;
            max_interval_err = max_interval_err.max((s2p - s2).abs());
        }
    }

    // 2. Exact relativistic velocity composition & rapidity additivity:
    // v1 = 0.8c, v2 = 0.8c => v_rel = (0.8 + 0.8) / (1 + 0.64) = 1.6 / 1.64 = 40/41 = 0.975609756... < 1!
    // eta1 = atanh(0.8), eta2 = atanh(0.8) => tanh(eta1 + eta2) == v_rel exact!
    let v1 = 0.8_f64;
    let v2 = 0.8_f64;
    let v_rel = (v1 + v2) / (1.0 + v1 * v2);
    let v_rel_exact = 40.0 / 41.0;
    let v_rap = (v1.atanh() + v2.atanh()).tanh();
    let rapidity_err = (v_rel - v_rap).abs();
    let rational_err = (v_rel - v_rel_exact).abs();

    // Group closure: boost(v2) o boost(v1) == boost(v_rel)
    let (t1, x1) = lorentz_boost(v1, 3.0, 1.4);
    let (t2, x2) = lorentz_boost(v2, t1, x1);
    let (tc, xc) = lorentz_boost(v_rel, 3.0, 1.4);
    let group_err = (t2 - tc).hypot(x2 - xc);

    // 3. Relativistic energy-momentum dispersion E^2 - p^2 = m^2 for m = 1, v = 0.6 (gamma = 5/4, p = 3/4)
    let v_pyth = 0.6_f64;
    let g_pyth = 1.0 / (1.0 - v_pyth * v_pyth).sqrt(); // 1.25
    let p_pyth = g_pyth * v_pyth; // 0.75
    let mass_sq_err = (g_pyth * g_pyth - p_pyth * p_pyth - 1.0).abs();

    // 4. Honest Failure Wall: Galilean velocity addition breaks causality & destroys light cone!
    // v_gal = 0.8 + 0.8 = 1.6c > c (violates c-barrier by +60%!), and Galilean boost of light ray (t=1, x=1)
    // gives (t'=1, x'=1 - 0.8 = 0.2) => s'^2 = 1 - 0.04 = 0.96 != 0 (destroys null light cone!)
    let v_gal = v1 + v2; // 1.6
    let gal_superluminal_excess = v_gal - 1.0; // 0.6
    let gal_lightcone_err = (1.0_f64 * 1.0 - (1.0 - 0.8) * (1.0 - 0.8)).abs(); // 0.96

    assert!(max_det_err < 1e-14, "max_det_err={}", max_det_err);
    assert!(max_interval_err < 1e-12, "max_interval_err={}", max_interval_err);
    assert!(rapidity_err < 1e-15, "rapidity_err={}", rapidity_err);
    assert!(rational_err < 1e-15, "rational_err={}", rational_err);
    assert!(group_err < 1e-13, "group_err={}", group_err);
    assert!(mass_sq_err < 1e-15, "mass_sq_err={}", mass_sq_err);
    assert!(v_rel < 1.0 && v_gal > 1.5);
    assert!((gal_lightcone_err - 0.96).abs() < 1e-15);

    println!(
        "LORENTZ_MINKOWSKI_BOOST_ORACLE PASS | max_det_err={:.3e} max_interval_err={:.3e} v_rel={:.8} rapidity_err={:.3e} group_err={:.3e} mass_sq_err={:.3e} | WALL_GALILEAN_SUPERLUMINAL v_gal={:.4} excess={:.4} gal_lightcone_err={:.4}",
        max_det_err, max_interval_err, v_rel, rapidity_err, group_err, mass_sq_err,
        v_gal, gal_superluminal_excess, gal_lightcone_err
    );
}
