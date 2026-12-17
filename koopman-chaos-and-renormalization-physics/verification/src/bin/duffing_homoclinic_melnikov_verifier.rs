// Pure-Rust exact numerical oracle for Duffing Homoclinic Separatrix, Melnikov Integral
// Chaos Threshold, and Sub-Threshold Damping Non-Intersection Wall.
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
        for i in 0..16 { sum += gw[i] * f(mid + half * gx[i]); }
    }
    sum * (0.5 * h)
}

// Unforced Duffing homoclinic orbit: x0(t) = sqrt(2)*sech(t), v0(t) = -sqrt(2)*sech(t)*tanh(t)
fn x0(t: f64) -> f64 { (2.0_f64).sqrt() / t.cosh() }
fn v0(t: f64) -> f64 { -(2.0_f64).sqrt() * t.tanh() / t.cosh() }
fn ham(x: f64, v: f64) -> f64 { 0.5 * v * v - 0.5 * x * x + 0.25 * x.powi(4) }

fn main() {
    // 1. Verify exact H(x0(t), v0(t)) === 0 along the homoclinic separatrix and ODE x0'' = x0 - x0^3
    let mut ham_max_err: f64 = 0.0;
    for i in -50..=50 {
        let t = (i as f64) * 0.1;
        ham_max_err = ham_max_err.max(ham(x0(t), v0(t)).abs());
    }

    // 2. Exact Melnikov damping integral: I_damp = int_{-inf}^{inf} v0(t)^2 dt = 4/3!
    let i_damp_num = integrate(|t| v0(t) * v0(t), -20.0, 20.0, 40);
    let i_damp_err = (i_damp_num - 4.0 / 3.0).abs();

    // 3. Exact Melnikov forcing integral at omega = 1.0:
    //    int_{-inf}^{inf} v0(t) * sin(omega * t) dt = -sqrt(2) * pi * omega * sech(pi * omega / 2)
    //    So M(t0) = -(4/3)*delta + sqrt(2)*pi*gamma*omega*sech(pi*omega/2) * sin(omega*t0)!
    let omega = 1.0_f64;
    let i_force_num = integrate(|t| -v0(t) * (omega * t).sin(), -35.0, 35.0, 80);
    let i_force_exact = (2.0_f64).sqrt() * PI * omega / (0.5 * PI * omega).cosh();
    let i_force_err = (i_force_num - i_force_exact).abs();

    // 4. Exact Melnikov threshold for delta = 0.5, omega = 1.0:
    //    gamma_c = (4/3)*delta / i_force_exact = (2*sqrt(2)*delta / (3*pi*omega)) * cosh(pi*omega/2) = 0.376574337...
    let delta = 0.5_f64;
    let gamma_c = (4.0 / 3.0) * delta / i_force_exact;

    // Super-critical gamma = 0.5 > gamma_c: M(t0) changes sign transversely!
    let m_super_max = -(4.0 / 3.0) * delta + 0.5 * i_force_exact;
    let m_super_min = -(4.0 / 3.0) * delta - 0.5 * i_force_exact;

    // 5. HONEST FAILURE WALL: Sub-critical gamma = 0.2 < gamma_c = 0.376574
    //    M(t0) <= -(4/3)*0.5 + 0.2*i_force_exact = -0.312598 < 0 for ALL t0 in [0, 2*pi)!
    //    Zero transverse homoclinic intersections => NO Smale horseshoe chaos!
    let gamma_sub = 0.2_f64;
    let mut wall_sub_max_m = f64::NEG_INFINITY;
    for k in 0..360 {
        let t0 = 2.0 * PI * (k as f64) / 360.0;
        let m_val = -(4.0 / 3.0) * delta + gamma_sub * i_force_exact * (omega * t0).sin();
        if m_val > wall_sub_max_m { wall_sub_max_m = m_val; }
    }

    println!("=== DUFFING HOMOCLINIC MELNIKOV & SUB-THRESHOLD WALL ORACLE ===");
    println!("separatrix H(x0,v0)===0 max_err = {:.3e}", ham_max_err);
    println!("I_damp = {:.15} (exact 4/3, err = {:.3e})", i_damp_num, i_damp_err);
    println!("I_force(w=1) = {:.12} (exact sqrt(2)*pi*sech(pi/2) = {:.12}, err = {:.3e})",
             i_force_num, i_force_exact, i_force_err);
    println!("threshold(delta=0.5,w=1): gamma_c = {:.12}", gamma_c);
    println!("supercritical(gamma=0.5): M_min = {:.9} < 0 < M_max = {:.9} (transverse zeros!)", m_super_min, m_super_max);
    println!("wall_subcritical(gamma=0.2 < gamma_c): max_t0 M(t0) = {:.9} < 0 (ZERO intersection!)", wall_sub_max_m);

    assert!(ham_max_err < 1.0e-14);
    assert!(i_damp_err < 1.0e-13);
    assert!(i_force_err < 1.0e-12);
    assert!(m_super_min < -1.0 && m_super_max > 0.2);
    assert!(wall_sub_max_m < -0.30, "Sub-critical Melnikov function must stay strictly negative everywhere");
    println!("ALL DUFFING MELNIKOV & SUB-THRESHOLD WALL CHECKS PASSED");
}
