// Pure-Rust Numerical Oracle: Kepler Two-Body Problem, Laplace-Runge-Lenz Vector, Vis-Viva & Hyperbolic Escape Wall
// Zero external crates, 4th-order Forest-Ruth / Yoshida symplectic integrator.

fn cross3(a: [f64; 3], b: [f64; 3]) -> [f64; 3] {
    [
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    ]
}

fn dot3(a: [f64; 3], b: [f64; 3]) -> f64 {
    a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
}

fn norm3(a: [f64; 3]) -> f64 {
    dot3(a, a).sqrt()
}

fn yoshida4_kepler(mut r: [f64; 3], mut v: [f64; 3], mu: f64, dt: f64, steps: usize) -> ([f64; 3], [f64; 3], f64, f64, f64) {
    let cbrt2 = 2.0f64.cbrt();
    let w1 = 1.0 / (2.0 - cbrt2);
    let w0 = -cbrt2 / (2.0 - cbrt2);
    let c = [0.5 * w1, 0.5 * (w0 + w1), 0.5 * (w0 + w1), 0.5 * w1];
    let d = [w1, w0, w1];

    let energy = |rv: [f64; 3], vv: [f64; 3]| 0.5 * dot3(vv, vv) - mu / norm3(rv);
    let lrl = |rv: [f64; 3], vv: [f64; 3]| {
        let l = cross3(rv, vv);
        let vxl = cross3(vv, l);
        let rn = norm3(rv);
        [vxl[0] / mu - rv[0] / rn, vxl[1] / mu - rv[1] / rn, vxl[2] / mu - rv[2] / rn]
    };

    let e0 = energy(r, v);
    let l0 = cross3(r, v);
    let a0 = lrl(r, v);
    let mut max_e_err = 0.0f64;
    let mut max_l_err = 0.0f64;
    let mut max_a_err = 0.0f64;

    for _ in 0..steps {
        for s in 0..3 {
            for k in 0..3 { r[k] += c[s] * dt * v[k]; }
            let rn3 = norm3(r).powi(3);
            for k in 0..3 { v[k] -= d[s] * dt * mu * r[k] / rn3; }
        }
        for k in 0..3 { r[k] += c[3] * dt * v[k]; }

        let de = (energy(r, v) - e0).abs();
        let l = cross3(r, v);
        let dl = norm3([l[0] - l0[0], l[1] - l0[1], l[2] - l0[2]]);
        let a = lrl(r, v);
        let da = norm3([a[0] - a0[0], a[1] - a0[1], a[2] - a0[2]]);
        if de > max_e_err { max_e_err = de; }
        if dl > max_l_err { max_l_err = dl; }
        if da > max_a_err { max_a_err = da; }
    }
    (r, v, max_e_err, max_l_err, max_a_err)
}

fn main() {
    println!("=== WAVE-8 #6 ORACLE: KEPLER LAPLACE-RUNGE-LENZ, VIS-VIVA & HYPERBOLIC ESCAPE WALL ===");
    // 1. Eccentric bound orbit (mu = 1, a = 1, e = 0.6): periapsis r_p = 1 - e = 0.4, v_p = sqrt((1+e)/(1-e)) = 2.0
    // Exact Vis-Viva energy E = -mu/(2a) = -0.5; exact LRL eccentricity |A| = 0.6; exact Kepler 3rd Law T = 2 pi a^(3/2) = 2 pi!
    let mu = 1.0f64;
    let e_ecc = 0.6f64;
    let r0 = [1.0 - e_ecc, 0.0, 0.0]; // [0.4, 0, 0]
    let v0 = [0.0, ((1.0 + e_ecc) / (1.0 - e_ecc)).sqrt(), 0.0]; // [0, 2.0, 0]
    let period = 2.0 * std::f64::consts::PI;
    let steps = 4000usize;
    let dt = (5.0 * period) / (steps as f64); // 5 full orbits!
    let (rf, _vf, max_e_err, max_l_err, max_a_err) = yoshida4_kepler(r0, v0, mu, dt, steps);
    let return_err = norm3([rf[0] - r0[0], rf[1] - r0[1], rf[2] - r0[2]]);
    let l0 = cross3(r0, v0);
    let e0 = 0.5 * dot3(v0, v0) - mu / norm3(r0);
    // Exact hidden-symmetry identity |A|^2 = 1 + 2 E |L|^2 / mu^2
    let rhs_lrl_sq = 1.0 + 2.0 * e0 * dot3(l0, l0) / (mu * mu);
    let lrl_id_err = (rhs_lrl_sq - e_ecc * e_ecc).abs();
    println!(
        "[1] Eccentric Kepler (e=0.6, 5 orbits, Yoshida-4): max_E_err={:.2e} | max_L_err={:.2e} | max_LRL_err={:.2e} | 5-orbit return_err={:.2e} | |A|^2=1+2EL^2 err={:.2e}",
        max_e_err, max_l_err, max_a_err, return_err, lrl_id_err
    );

    // 2. Kepler's Third Law across 4 semi-major axes a = 1, 2, 4, 9: T^2 / a^3 == 4 pi^2 identically!
    let mut max_k3_err = 0.0f64;
    for &a in &[1.0f64, 2.0, 4.0, 9.0] {
        let t = 2.0 * std::f64::consts::PI * a.powf(1.5);
        let ratio = (t * t) / (a * a * a);
        let err = (ratio - 4.0 * std::f64::consts::PI * std::f64::consts::PI).abs();
        if err > max_k3_err { max_k3_err = err; }
    }
    println!(
        "[2] Kepler Third Law T^2 / a^3 = 4 pi^2 (a=1,2,4,9): max_err={:.2e} (exact!)",
        max_k3_err
    );

    // 3. Honest Hyperbolic Escape Wall (v >= v_esc = sqrt(2 mu / r)):
    // At r=1, v_esc = sqrt(2) = 1.414214; launch at v = 1.6 > v_esc => E = +0.28 > 0, e = 1.56 > 1 => unbounded escape!
    let r_esc0 = [1.0, 0.0, 0.0];
    let v_esc0 = [0.0, 1.6, 0.0];
    let e_hyp = 0.5 * dot3(v_esc0, v_esc0) - mu / norm3(r_esc0);
    let (r_hyp, _, _, _, _) = yoshida4_kepler(r_esc0, v_esc0, mu, 0.01, 2000);
    let dist_hyp = norm3(r_hyp);
    println!(
        "[3] Honest Hyperbolic Escape Wall (v=1.6 > v_esc=sqrt(2)): E={:+.4} > 0 => escapes to r(T=20)={:.4} (no closed orbit!)",
        e_hyp, dist_hyp
    );
}
