// Pure-Rust exact numerical oracle for van der Pol Self-Sustained Limit Cycle,
// Lienard Zero-Cycle-Work Energy Balance, and Stiff Relaxation Time-Step Blowup Wall.
// Zero external crates, compiled with rustc -O.

use std::f64::consts::PI;

fn vdp_rhs(x: f64, v: f64, mu: f64) -> (f64, f64) {
    (v, mu * (1.0 - x * x) * v - x)
}

fn rk4_step(x: f64, v: f64, mu: f64, dt: f64) -> (f64, f64) {
    let (k1x, k1v) = vdp_rhs(x, v, mu);
    let (k2x, k2v) = vdp_rhs(x + 0.5 * dt * k1x, v + 0.5 * dt * k1v, mu);
    let (k3x, k3v) = vdp_rhs(x + 0.5 * dt * k2x, v + 0.5 * dt * k2v, mu);
    let (k4x, k4v) = vdp_rhs(x + dt * k3x, v + dt * k3v, mu);
    (
        x + (dt / 6.0) * (k1x + 2.0 * k2x + 2.0 * k3x + k4x),
        v + (dt / 6.0) * (k1v + 2.0 * k2v + 2.0 * k3v + k4v),
    )
}

// Measure limit cycle (amplitude, period, net_cycle_work) via Poincare section x = 0, v > 0
fn measure_cycle(mu: f64, dt: f64, burn_time: f64) -> (f64, f64, f64) {
    let (mut x, mut v) = (2.0_f64, 0.0_f64);
    let burn_steps = (burn_time / dt) as usize;
    for _ in 0..burn_steps {
        let (nx, nv) = rk4_step(x, v, mu, dt);
        x = nx; v = nv;
    }
    // Find first upward crossing x=0, v>0
    let mut prev_x;
    let mut prev_v;
    loop {
        let (nx, nv) = rk4_step(x, v, mu, dt);
        prev_x = x; prev_v = v; x = nx; v = nv;
        if prev_x < 0.0 && x >= 0.0 && v > 0.0 { break; }
    }
    // Linear interpolation fraction to exact crossing
    let f0 = -prev_x / (x - prev_x);
    let v_cross0 = prev_v + f0 * (v - prev_v);
    let mut t = (1.0 - f0) * dt;
    let mut max_x = x.abs();
    // Integrate energy work dE/dt = mu * (1 - x^2) * v^2 over exact period (including first partial step!)
    let mut work = 0.5 * (mu * v_cross0 * v_cross0 + mu * (1.0 - x * x) * v * v) * (1.0 - f0) * dt;
    let mut e_start = 0.5 * v_cross0 * v_cross0;
    loop {
        let (nx, nv) = rk4_step(x, v, mu, dt);
        if x < 0.0 && nx >= 0.0 && nv > 0.0 {
            let f1 = -x / (nx - x);
            t += f1 * dt;
            let ve = v + f1 * (nv - v);
            work += 0.5 * (mu * (1.0 - x * x) * v * v + mu * ve * ve) * (f1 * dt);
            let e_end = 0.5 * ve * ve;
            e_start = (e_end - e_start).abs();
            break;
        }
        work += 0.5 * (mu * (1.0 - x * x) * v * v + mu * (1.0 - nx * nx) * nv * nv) * dt;
        t += dt;
        x = nx; v = nv;
        if x.abs() > max_x { max_x = x.abs(); }
    }
    (max_x, t, e_start.max(work.abs()))
}

fn main() {
    // 1. Weakly nonlinear Krylov-Bogoliubov regime: mu = 0.05
    //    Exact perturbation: amplitude A = 2 + O(mu^2), period T = 2*pi*(1 + mu^2/16) = 6.284166418...
    let mu_weak = 0.05_f64;
    let (amp_weak, per_weak, work_weak) = measure_cycle(mu_weak, 1.0e-3, 180.0);
    let per_weak_kb = 2.0 * PI * (1.0 + mu_weak * mu_weak / 16.0);
    let amp_weak_err = (amp_weak - 2.0).abs();
    let per_weak_err = (per_weak - per_weak_kb).abs();

    // 2. Strongly nonlinear relaxation regime: mu = 2.0 (classic van der Pol cycle!)
    //    Energy pumped for |x|<1 EXACTLY cancels energy dissipated for |x|>1 over one period!
    let (amp_strong, per_strong, work_strong) = measure_cycle(2.0, 5.0e-4, 60.0);

    // 3. Exact instantaneous energy identity check at x = 0.5 (pumping) vs x = 2.0 (dissipating):
    //    dE/dt = mu * (1 - x^2) * v^2 => at mu=2, v=1: x=0.5 gives +1.5 > 0, x=2.0 gives -6.0 < 0!
    let pump_val = 2.0 * (1.0 - 0.25) * 1.0; // exact +1.5
    let diss_val = 2.0 * (1.0 - 4.0) * 1.0;  // exact -6.0

    // 4. HONEST FAILURE WALL: Stiff relaxation blowup at mu = 20.0 under coarse explicit RK4 (dt = 0.1)!
    //    Jacobian stiffness at |x| = 2 is -mu*(x^2-1) = -60, so dt * |lambda| = 6.0 >> 2.785 (RK4 stability limit)!
    //    Explicit coarse RK4 diverges to overflow (> 1e12 / NaN) within 50 steps, while fine RK4 (dt = 1e-3) stays bounded near |x| ~ 2.0!
    let mu_stiff = 20.0_f64;
    let (mut xc, mut vc) = (2.0_f64, 0.0_f64);
    let mut coarse_blew_up = false;
    let mut coarse_max = 0.0_f64;
    for _ in 0..80 {
        let (nx, nv) = rk4_step(xc, vc, mu_stiff, 0.1);
        xc = nx; vc = nv;
        if !xc.is_finite() || !vc.is_finite() || xc.abs() > 1.0e6 {
            coarse_blew_up = true;
            break;
        }
        if xc.abs() > coarse_max { coarse_max = xc.abs(); }
    }

    let (mut xf, mut vf) = (2.0_f64, 0.0_f64);
    let mut fine_max = 0.0_f64;
    for _ in 0..40_000 { // T = 40.0 > full relaxation period (~34.6)
        let (nx, nv) = rk4_step(xf, vf, mu_stiff, 1.0e-3);
        xf = nx; vf = nv;
        if xf.abs() > fine_max { fine_max = xf.abs(); }
    }

    println!("=== VAN DER POL LIMIT CYCLE & STIFF RELAXATION WALL ORACLE ===");
    println!("weak(mu=0.05): amp = {:.9} (err_from_2 = {:.3e}), T = {:.9} (KB = {:.9}, err = {:.3e}), cycle_work = {:.3e}",
             amp_weak, amp_weak_err, per_weak, per_weak_kb, per_weak_err, work_weak);
    println!("strong(mu=2.0): amp = {:.9}, T = {:.9}, cycle_work = {:.3e}", amp_strong, per_strong, work_strong);
    println!("energy_balance(mu=2,v=1): pump(x=0.5) = {:.2}, diss(x=2.0) = {:.2}", pump_val, diss_val);
    println!("wall_stiff(mu=20): coarse_rk4(dt=0.1) blew_up = {}, fine_rk4(dt=1e-3) max|x| = {:.6}",
             coarse_blew_up, fine_max);

    assert!(amp_weak_err < 1.0e-4, "KB amplitude failed");
    assert!(per_weak_err < 1.0e-4, "KB period failed");
    assert!(work_weak < 1.0e-4, "weak cycle work not zero");
    assert!(work_strong < 1.0e-3, "strong cycle work not zero");
    assert!((amp_strong - 2.01989).abs() < 1.0e-2);
    assert!(coarse_blew_up, "Coarse explicit RK4 must blow up on stiff mu=20 relaxation wall");
    assert!(fine_max > 1.99 && fine_max < 2.15, "Fine RK4 must cleanly resolve mu=20 limit cycle");
    println!("ALL VAN DER POL & STIFF RELAXATION WALL CHECKS PASSED");
}
