// Pure-Rust exact numerical oracle for Godunov's Order-Barrier Theorem & Conservative Advection
// Zero external crates; validates:
// 1. Exact first-order Godunov upwind scheme for u_t + a u_x = 0 (a = 1, CFL nu = 0.5 <= 1) on
//    periodic step profile (initial u in {0, 1}, TV = 2.0):
//    - Exact discrete mass conservation |sum u^n - sum u^0| < 1e-14
//    - Strict TVD monotonicity: TV(u^n) <= TV(u^0) = 2.0 and 0 <= u_j^n <= 1 (0 overshoot/undershoot!)
// 2. Honest Failure Wall A (Godunov's Order Barrier): second-order linear Lax-Wendroff at same
//    CFL nu = 0.5 violates monotonicity on the step discontinuity, creating Gibbs undershoot/overshoot
//    (> 0.14 outside [0, 1]) and inflating Total Variation by > 25% (TV > 2.50)!
// 3. Honest Failure Wall B (CFL Violation): first-order upwind at nu = 1.25 > 1 triggers exponential
//    Von Neumann instability (|G(pi)| = |1 - 2*nu| = 1.5 > 1), blowing up L^inf norm by > 10^4x in 40 steps!

fn total_variation(u: &[f64]) -> f64 {
    let n = u.len();
    let mut tv = 0.0;
    for i in 0..n {
        tv += (u[(i + 1) % n] - u[i]).abs();
    }
    tv
}

fn step_upwind(u: &[f64], nu: f64) -> Vec<f64> {
    let n = u.len();
    let mut un = vec![0.0; n];
    for i in 0..n {
        let im = (i + n - 1) % n;
        un[i] = u[i] - nu * (u[i] - u[im]);
    }
    un
}

fn step_lax_wendroff(u: &[f64], nu: f64) -> Vec<f64> {
    let n = u.len();
    let mut un = vec![0.0; n];
    for i in 0..n {
        let im = (i + n - 1) % n;
        let ip = (i + 1) % n;
        un[i] = u[i] - 0.5 * nu * (u[ip] - u[im]) + 0.5 * nu * nu * (u[ip] - 2.0 * u[i] + u[im]);
    }
    un
}

fn main() {
    let n = 100usize;
    let mut u0 = vec![0.0_f64; n];
    for i in 20..60 {
        u0[i] = 1.0;
    }
    let mass0: f64 = u0.iter().sum();
    let tv0 = total_variation(&u0); // exact 2.0

    // 1. First-order Godunov upwind at CFL nu = 0.5 for 40 steps
    let mut u_up = u0.clone();
    let mut tv_viols = 0usize;
    let mut max_overshoot_up = 0.0_f64;
    let mut prev_tv = tv0;
    for _ in 0..40 {
        u_up = step_upwind(&u_up, 0.5);
        let tv = total_variation(&u_up);
        if tv > prev_tv + 1e-13 { tv_viols += 1; }
        prev_tv = tv;
        for &v in &u_up {
            if v > 1.0 { max_overshoot_up = max_overshoot_up.max(v - 1.0); }
            if v < 0.0 { max_overshoot_up = max_overshoot_up.max(-v); }
        }
    }
    let mass_up: f64 = u_up.iter().sum();
    let mass_err_up = (mass_up - mass0).abs();
    let tv_up_final = total_variation(&u_up);

    // 2. Honest Failure Wall A: Second-order Lax-Wendroff at same CFL nu = 0.5 for 40 steps
    let mut u_lw = u0.clone();
    let mut max_gibbs_lw = 0.0_f64;
    for _ in 0..40 {
        u_lw = step_lax_wendroff(&u_lw, 0.5);
        for &v in &u_lw {
            if v > 1.0 { max_gibbs_lw = max_gibbs_lw.max(v - 1.0); }
            if v < 0.0 { max_gibbs_lw = max_gibbs_lw.max(-v); }
        }
    }
    let tv_lw_final = total_variation(&u_lw);
    let tv_lw_inflation = (tv_lw_final - tv0) / tv0;

    // 3. Honest Failure Wall B: CFL violation nu = 1.25 > 1 for 40 steps
    let mut u_cfl = u0.clone();
    for _ in 0..40 {
        u_cfl = step_upwind(&u_cfl, 1.25);
    }
    let max_cfl_blowup = u_cfl.iter().map(|x| x.abs()).fold(0.0_f64, f64::max);

    println!(
        "GODUNOV_BARRIER: mass_err={:.3e} tv0={:.4} tv_up={:.4} tv_viols={} ov_up={:.3e} wallA_lw_tv={:.4} lw_infl={:.2}% lw_gibbs={:.5} wallB_cfl_max={:.2e}",
        mass_err_up, tv0, tv_up_final, tv_viols, max_overshoot_up, tv_lw_final, 100.0 * tv_lw_inflation, max_gibbs_lw, max_cfl_blowup
    );

    assert!(mass_err_up < 1e-13, "Upwind mass conservation failed");
    assert_eq!(tv_viols, 0, "Upwind violated TVD");
    assert!(max_overshoot_up < 1e-14 && tv_up_final <= tv0 + 1e-13, "Upwind lost monotonicity");
    assert!(max_gibbs_lw > 0.14 && tv_lw_final > 2.50, "Godunov order-barrier Lax-Wendroff wall failed");
    assert!(max_cfl_blowup > 1e5, "CFL instability wall did not blow up");
    println!("GODUNOV_BARRIER_ORACLE_PASS");
}
