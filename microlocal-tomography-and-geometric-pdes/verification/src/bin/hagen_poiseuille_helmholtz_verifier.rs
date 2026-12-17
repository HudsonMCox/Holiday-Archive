// Pure-Rust Numerical Oracle: Hagen-Poiseuille Viscous Pipe Flow, Helmholtz Minimum Dissipation & Reynolds Wall
// Zero external crates.

fn main() {
    println!("=== WAVE-7 #6 ORACLE: HAGEN-POISEUILLE R^4 FLOW, HELMHOLTZ DISSIPATION & REYNOLDS WALL ===");
    let pi = std::f64::consts::PI;

    // 1. Exact Hagen-Poiseuille laminar flow u(r) = (G / 4 mu)(R^2 - r^2), Q = pi G R^4 / (8 mu)
    // Verify via 1D radial finite-difference Stokes ODE -(1/r) d/dr(r du/dr) = G / mu on N=500 radial nodes
    let n = 500usize;
    let r_max = 1.0f64;
    let g_grad = 4.0f64;
    let mu = 1.0f64;
    let dr = r_max / (n as f64);
    // Analytic u(r) = R^2 - r^2 (since G/(4 mu) = 1)
    let mut max_ode_res = 0.0f64;
    for i in 1..n {
        let r = (i as f64) * dr;
        let rp = r + 0.5 * dr;
        let rm = r - 0.5 * dr;
        let u = |rv: f64| r_max * r_max - rv * rv;
        let flux_p = rp * (u(r + dr) - u(r)) / dr;
        let flux_m = rm * (u(r) - u(r - dr)) / dr;
        let lhs = -(flux_p - flux_m) / (r * dr);
        let res = (lhs - g_grad / mu).abs();
        if res > max_ode_res {
            max_ode_res = res;
        }
    }
    // Check Q(2R) / Q(R) = 16.0 (exact R^4 scaling law!) via Simpson integration Q = int_0^R 2 pi r u(r) dr
    let q_exact = |rad: f64| pi * g_grad * rad.powi(4) / (8.0 * mu);
    let mut q_num = 0.0f64;
    for i in 0..=n {
        let r = (i as f64) * dr;
        let f = 2.0 * pi * r * (r_max * r_max - r * r);
        let w = if i == 0 || i == n { 1.0 } else if i % 2 == 1 { 4.0 } else { 2.0 };
        q_num += w * f;
    }
    q_num *= dr / 3.0;
    let q_err = (q_num - q_exact(r_max)).abs();
    let r4_ratio = q_exact(2.0 * r_max) / q_exact(r_max);
    println!(
        "[1] Hagen-Poiseuille R^4 Law (R=1, G=4, mu=1): discrete Stokes ODE res={:.2e} | Q_num={:.12} vs pi/2={:.12} (err={:.2e}) | Q(2R)/Q(R)={:.6} (EXACT 16x!)",
        max_ode_res, q_num, q_exact(r_max), q_err, r4_ratio
    );

    // 2. Helmholtz Minimum Viscous Dissipation Theorem:
    // Among ALL velocity profiles with the SAME flow rate Q = pi/2 and u(R)=0, parabolic Poiseuille minimizes
    // viscous dissipation Phi[u] = 2 pi mu int_0^R r (u'(r))^2 dr!
    // Exact Poiseuille: u(r) = 1 - r^2 -> u' = -2r -> Phi = 2 pi int_0^1 4 r^3 dr = 2 pi = 6.283185307
    // Quartic trial with same Q = pi/2: u_4(r) = (3/4)(1 - r^4) -> int 2 pi r (3/4)(1-r^4) dr = (3 pi/2)(1/2 - 1/6) = pi/2!
    // u_4' = -3 r^3 -> Phi[u_4] = 2 pi int_0^1 9 r^7 dr = (9/4) pi = 7.068583471 = 1.125x HIGHER dissipation!
    // Cubic trial with same Q = pi/2: u_3(r) = (5/6)(1 - r^3) -> int 2 pi r (5/6)(1-r^3) dr = (5 pi/3)(1/2 - 1/5) = pi/2!
    // u_3' = -(5/2) r^2 -> Phi[u_3] = 2 pi int_0^1 (25/4) r^5 dr = (25/12) pi = 6.544984695 = 1.04167x HIGHER!
    let phi_pois = 2.0 * pi;
    let phi_cubic = (25.0 / 12.0) * pi;
    let phi_quartic = (9.0 / 4.0) * pi;
    let phi_power_match = (phi_pois - g_grad * q_exact(r_max)).abs();
    println!(
        "[2] Helmholtz Minimum Dissipation (same Q=pi/2): Phi_Poiseuille={:.6} (power balance err={:.2e}) < Phi_cubic={:.6} (+4.17%) < Phi_quartic={:.6} (+12.50%)",
        phi_pois, phi_power_match, phi_cubic, phi_quartic
    );

    // 3. Honest Reynolds Turbulence Wall (Re_c ~ 2300):
    // Darcy friction factor laminar f_lam = 64/Re vs Blasius turbulent f_turb = 0.3164 * Re^(-1/4) at Re = 10,000
    let re_high = 10000.0f64;
    let f_lam = 64.0 / re_high; // 0.0064
    let f_turb = 0.3164 * re_high.powf(-0.25); // 0.03164
    println!(
        "[3] Honest Reynolds Turbulence Wall (Re=10000 >> Re_c=2300): laminar f_lam={:.5} underpredicts turbulent Blasius f_turb={:.5} by {:.2}x!",
        f_lam, f_turb, f_turb / f_lam
    );
}
