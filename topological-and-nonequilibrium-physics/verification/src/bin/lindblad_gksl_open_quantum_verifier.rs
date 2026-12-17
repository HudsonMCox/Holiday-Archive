// Pure-Rust exact numerical oracle for GKSL / Lindblad Markovian Qubit Master Equation,
// Exact CPTP Trace & Positivity Preservation, T2 <= 2*T1 Law, and Non-CPTP Negative-Rate Wall.
// Zero external crates, compiled with rustc -O.

fn main() {
    // 1. Exact GKSL Master Equation for a 2-level qubit with amplitude damping rate gamma = 0.5
    //    and pure dephasing rate gamma_phi = 0.25:
    //      drho/dt = gamma (sigma_- rho sigma_+ - 1/2 {sigma_+ sigma_-, rho}) + (gamma_phi/2) (sigma_z rho sigma_z - rho)
    //    Exact Bloch-vector evolution from pure equatorial state r(0) = (1, 0, 0) (or excited (0, 0, 1)):
    //      x(t) = x0 * exp(-(gamma/2 + gamma_phi) * t) = x0 * exp(-t / T2)
    //      y(t) = y0 * exp(-(gamma/2 + gamma_phi) * t)
    //      z(t) = -1 + (z0 + 1) * exp(-gamma * t)   (relaxes to ground state |1>, z = -1 with T1 = 1/gamma!)
    //    Exact rates: T1 = 1 / 0.5 = 2.0, 1/T2 = 0.25 + 0.25 = 0.5 => T2 = 2.0 <= 2*T1 = 4.0!
    let gamma = 0.5_f64;
    let g_phi = 0.25_f64;
    let t1 = 1.0 / gamma; // 2.0
    let t2 = 1.0 / (0.5 * gamma + g_phi); // 2.0

    // RK4 integration of 2x2 density matrix (real-symmetric slice rho = [[p0, c], [c, p1]])
    // Starting from pure tilted state |psi> = cos(pi/6)|0> + sin(pi/6)|1>:
    //   p0(0) = 0.75, p1(0) = 0.25, c(0) = sqrt(3)/4 = 0.433012701892 (det = 0, Tr = 1, purity = 1!)
    let mut p0 = 0.75_f64;
    let mut p1 = 0.25_f64;
    let mut c = (3.0_f64).sqrt() / 4.0;
    let dt = 0.005_f64;
    let steps = 400usize; // t_final = 2.0 = T1 = T2
    let mut max_tr_err = 0.0_f64;
    let mut min_eig_valid = f64::INFINITY;

    let rhs = |p0: f64, _p1: f64, c: f64, gp: f64| -> (f64, f64, f64) {
        // dp0/dt = -gamma * p0, dp1/dt = +gamma * p0, dc/dt = -(gamma/2 + gp) * c
        (-gamma * p0, gamma * p0, -(0.5 * gamma + gp) * c)
    };

    for _ in 0..steps {
        let k1 = rhs(p0, p1, c, g_phi);
        let k2 = rhs(p0 + 0.5 * dt * k1.0, p1 + 0.5 * dt * k1.1, c + 0.5 * dt * k1.2, g_phi);
        let k3 = rhs(p0 + 0.5 * dt * k2.0, p1 + 0.5 * dt * k2.1, c + 0.5 * dt * k2.2, g_phi);
        let k4 = rhs(p0 + dt * k3.0, p1 + dt * k3.1, c + dt * k3.2, g_phi);
        p0 += (dt / 6.0) * (k1.0 + 2.0 * k2.0 + 2.0 * k3.0 + k4.0);
        p1 += (dt / 6.0) * (k1.1 + 2.0 * k2.1 + 2.0 * k3.1 + k4.1);
        c  += (dt / 6.0) * (k1.2 + 2.0 * k2.2 + 2.0 * k3.2 + k4.2);

        let tr = p0 + p1;
        max_tr_err = max_tr_err.max((tr - 1.0).abs());
        let disc = ((p0 - p1).powi(2) + 4.0 * c * c).sqrt();
        let lam_min = 0.5 * (tr - disc);
        if lam_min < min_eig_valid { min_eig_valid = lam_min; }
    }

    let t_fin = (steps as f64) * dt; // 2.0
    let p0_exact = 0.75 * (-gamma * t_fin).exp();
    let c_exact = ((3.0_f64).sqrt() / 4.0) * (-(0.5 * gamma + g_phi) * t_fin).exp();
    let rk4_err = (p0 - p0_exact).abs().max((c - c_exact).abs());
    let purity_fin = p0 * p0 + p1 * p1 + 2.0 * c * c;

    // 2. HONEST FAILURE WALL: Non-CPTP negative dephasing rate gamma_phi = -0.5 < 0 (violates T2 <= 2*T1)!
    //    Starting from pure |+> state (p0 = 0.5, p1 = 0.5, c = 0.5, purity = 1.0):
    //    With gamma = 0.5, gamma_phi = -0.5 => effective coherence rate = -(0.25 - 0.5) = +0.25 > 0!
    //    Coherence GROWS above 0.5, purity exceeds 1.0, and min eigenvalue drops strictly NEGATIVE (unphysical density matrix!)
    let (mut wp0, mut wp1, mut wc) = (0.5_f64, 0.5_f64, 0.5_f64);
    let g_phi_bad = -0.5_f64;
    for _ in 0..steps {
        let k1 = rhs(wp0, wp1, wc, g_phi_bad);
        let k2 = rhs(wp0 + 0.5 * dt * k1.0, wp1 + 0.5 * dt * k1.1, wc + 0.5 * dt * k1.2, g_phi_bad);
        let k3 = rhs(wp0 + 0.5 * dt * k2.0, wp1 + 0.5 * dt * k2.1, wc + 0.5 * dt * k2.2, g_phi_bad);
        let k4 = rhs(wp0 + dt * k3.0, wp1 + dt * k3.1, wc + dt * k3.2, g_phi_bad);
        wp0 += (dt / 6.0) * (k1.0 + 2.0 * k2.0 + 2.0 * k3.0 + k4.0);
        wp1 += (dt / 6.0) * (k1.1 + 2.0 * k2.1 + 2.0 * k3.1 + k4.1);
        wc  += (dt / 6.0) * (k1.2 + 2.0 * k2.2 + 2.0 * k3.2 + k4.2);
    }
    let wall_purity = wp0 * wp0 + wp1 * wp1 + 2.0 * wc * wc;
    let wall_lam_min = 0.5 * ((wp0 + wp1) - ((wp0 - wp1).powi(2) + 4.0 * wc * wc).sqrt());

    println!("=== GKSL LINDBLAD QUBIT CPTP EVOLUTION & NON-CPTP NEGATIVE-RATE WALL ORACLE ===");
    println!("Valid GKSL(T1={:.1}, T2={:.1} <= 2*T1={:.1}): max_tr_err={:.3e}, rk4_err={:.3e}, min_eig={:.6} >= 0, purity={:.6} <= 1",
             t1, t2, 2.0 * t1, max_tr_err, rk4_err, min_eig_valid, purity_fin);
    println!("wall_non_cptp(gamma_phi=-0.5): purity={:.6} (>1.0!), min_eig={:.6} (<0 UNPHYSICAL!)",
             wall_purity, wall_lam_min);

    assert!(t2 <= 2.0 * t1 + 1e-14);
    assert!(max_tr_err < 1.0e-14);
    assert!(rk4_err < 1.0e-11);
    assert!(min_eig_valid >= -1.0e-14 && purity_fin <= 1.0 + 1e-14);
    assert!(wall_purity > 1.5 && wall_lam_min < -0.35);
    println!("ALL GKSL LINDBLAD CPTP & NON-CPTP WALL CHECKS PASSED");
}
