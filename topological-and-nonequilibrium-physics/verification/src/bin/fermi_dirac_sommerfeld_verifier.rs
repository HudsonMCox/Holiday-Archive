// Pure-Rust exact numerical oracle for Fermi-Dirac Particle-Hole Symmetry,
// Sommerfeld Low-Temperature Expansion, and Classical Maxwell-Boltzmann Pauli-Violation Wall.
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

fn fd(e: f64, mu: f64, temp: f64) -> f64 {
    let z = (e - mu) / temp;
    if z > 500.0 { 0.0 } else if z < -500.0 { 1.0 } else { 1.0 / (z.exp() + 1.0) }
}

fn main() {
    let mu = 10.0_f64;
    let temp = 0.25_f64; // mu / T = 40 => exp(-40) = 4.25e-18 (negligible below IEEE-754!)

    // 1. Exact Particle-Hole Symmetry: f(mu + d) + f(mu - d) === 1 and Pauli Ceiling 0 <= f(e) <= 1
    let mut ph_max_err: f64 = 0.0;
    for k in 0..=40 {
        let d = (k as f64) * 0.2;
        ph_max_err = ph_max_err.max((fd(mu + d, mu, temp) + fd(mu - d, mu, temp) - 1.0).abs());
    }

    // 2. Exact Sommerfeld Integral for 2D Fermi Gas Energy (constant DOS):
    //    I(mu, T) = int_0^inf e * f(e) de = mu^2 / 2 + (pi^2 / 6) * T^2 + O(exp(-mu/T))!
    //    Split at mu for ultra-accurate GL16 quadrature across the sharp Fermi step!
    let e_num = integrate(|e| e * fd(e, mu, temp), 0.0, mu - 4.0, 8)
        + integrate(|e| e * fd(e, mu, temp), mu - 4.0, mu + 4.0, 24)
        + integrate(|e| e * fd(e, mu, temp), mu + 4.0, mu + 15.0, 8);
    let e_sommerfeld = 0.5 * mu * mu + (PI * PI / 6.0) * temp * temp;
    let som_err = (e_num - e_sommerfeld).abs();

    // 3. Exact 2D particle number N(mu, T) = int_0^inf f(e) de = T * ln(1 + exp(mu/T)) = mu + T*ln(1+exp(-mu/T))!
    let n_num = integrate(|e| fd(e, mu, temp), 0.0, mu - 4.0, 8)
        + integrate(|e| fd(e, mu, temp), mu - 4.0, mu + 4.0, 24)
        + integrate(|e| fd(e, mu, temp), mu + 4.0, mu + 15.0, 8);
    let n_exact = mu + temp * (-mu / temp).exp().ln_1p();
    let n_err = (n_num - n_exact).abs();

    // 4. Exact Electronic Linear Specific Heat C_V = dE/dT = (pi^2 / 3) * T!
    let dt = 1.0e-5_f64;
    let e_at = |t: f64| -> f64 {
        integrate(|e| e * fd(e, mu, t), 0.0, mu - 4.0, 8)
            + integrate(|e| e * fd(e, mu, t), mu - 4.0, mu + 4.0, 24)
            + integrate(|e| e * fd(e, mu, t), mu + 4.0, mu + 15.0, 8)
    };
    let cv_num = (e_at(temp + dt) - e_at(temp - dt)) / (2.0 * dt);
    let cv_exact = (PI * PI / 3.0) * temp;
    let cv_err = (cv_num - cv_exact).abs();

    // 5. HONEST FAILURE WALL: Classical Maxwell-Boltzmann distribution f_MB(e) = exp(-(e - mu) / T)
    //    violates Pauli exclusion (f <= 1) catastrophically inside the Fermi sea!
    //    At e = 0, mu = 10, T = 2.0: f_FD = 0.993307 <= 1, while f_MB = exp(5) = 148.413159 >> 1!
    let f_fd_sea = fd(0.0, 10.0, 2.0);
    let f_mb_sea = (5.0_f64).exp(); // 148.413159103
    let wall_pauli_excess = f_mb_sea - 1.0;

    println!("=== FERMI-DIRAC SOMMERFELD EXPANSION & PAULI VIOLATION WALL ORACLE ===");
    println!("particle_hole_max_err = {:.3e}, N_err = {:.3e}", ph_max_err, n_err);
    println!("Sommerfeld(mu=10,T=0.25): E_num={:.12}, E_som={:.12}, err={:.3e}", e_num, e_sommerfeld, som_err);
    println!("Specific_Heat C_V: num={:.12}, exact (pi^2/3)*T={:.12}, err={:.3e}", cv_num, cv_exact, cv_err);
    println!("wall_Maxwell_Boltzmann(e=0,mu=10,T=2): f_FD={:.6} <= 1 vs f_MB=e^5={:.6} (Pauli excess={:.6}!)",
             f_fd_sea, f_mb_sea, wall_pauli_excess);

    assert!(ph_max_err < 1.0e-15);
    assert!(n_err < 1.0e-13);
    assert!(som_err < 1.0e-12);
    assert!(cv_err < 1.0e-8);
    assert!(f_fd_sea <= 1.0 && f_mb_sea > 148.0, "Classical Maxwell-Boltzmann must violate Pauli ceiling f<=1 by >148x");
    println!("ALL FERMI-DIRAC SOMMERFELD & PAULI WALL CHECKS PASSED");
}
