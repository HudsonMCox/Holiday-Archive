// Pure-Rust exact numerical oracle for Inviscid Burgers Conservation Law,
// Rankine-Hugoniot Shock Speed, Conservative Godunov Finite-Volume Mass Conservation,
// and Entropy-Violating Expansion Shock Rarefaction Wall.
// Zero external crates, compiled with rustc -O.

fn godunov_flux(ul: f64, ur: f64) -> f64 {
    // Exact Godunov flux for convex f(u) = 0.5 * u^2
    if ul <= ur {
        if ul >= 0.0 { 0.5 * ul * ul }
        else if ur <= 0.0 { 0.5 * ur * ur }
        else { 0.0 }
    } else {
        let s = 0.5 * (ul + ur);
        if s >= 0.0 { 0.5 * ul * ul } else { 0.5 * ur * ur }
    }
}

fn run_godunov(u0: &[f64], dx: f64, dt: f64, steps: usize) -> Vec<f64> {
    let n = u0.len();
    let mut u = u0.to_vec();
    let mut u_next = vec![0.0_f64; n];
    for _ in 0..steps {
        for i in 0..n {
            let ul = if i == 0 { u[0] } else { u[i - 1] };
            let ur = if i + 1 == n { u[n - 1] } else { u[i + 1] };
            let f_left = godunov_flux(ul, u[i]);
            let f_right = godunov_flux(u[i], ur);
            u_next[i] = u[i] - (dt / dx) * (f_right - f_left);
        }
        u.copy_from_slice(&u_next);
    }
    u
}

fn main() {
    // Grid on x in [0, 4], N = 400 cells, dx = 0.01, dt = 0.0025 (CFL = u_max * dt / dx = 0.5 <= 1)
    let n = 400usize;
    let dx = 4.0 / (n as f64); // 0.01
    let dt = 0.0025_f64;
    let steps = 400usize; // T = 1.0 exact!
    let t_fin = (steps as f64) * dt; // 1.0

    // 1. Compressive Lax-Entropy Shock: u_L = 2.0 for x < 1.0, u_R = 0.0 for x >= 1.0
    //    Exact Rankine-Hugoniot speed: s = (f(2) - f(0)) / (2 - 0) = (2 - 0) / 2 = 1.0!
    //    Lax entropy holds strictly: f'(u_L) = 2 > s = 1 > 0 = f'(u_R)!
    //    At T = 1.0, shock sits at exact x_s(1) = 1.0 + 1.0 * 1.0 = 2.0,
    //    and exact total mass change equals inflow flux f(2) * T = 2.0 * 1.0 = 2.0!
    let mut u0_shock = vec![0.0_f64; n];
    for i in 0..n {
        let x = ((i as f64) + 0.5) * dx;
        u0_shock[i] = if x < 1.0 { 2.0 } else { 0.0 };
    }
    let m0_shock: f64 = u0_shock.iter().sum::<f64>() * dx; // exact 2.0
    let u_shock = run_godunov(&u0_shock, dx, dt, steps);
    let m1_shock: f64 = u_shock.iter().sum::<f64>() * dx;
    let mass_balance_err = ((m1_shock - m0_shock) - 2.0 * t_fin).abs();
    // Shock position x_s = m1_shock / 2.0 (since u_L = 2, u_R = 0)
    let x_shock_num = m1_shock / 2.0;
    let rh_speed_err = ((x_shock_num - 1.0) / t_fin - 1.0).abs();
    // Sharpness check: cell at x=1.90 has u ~ 2.0, cell at x=2.10 has u ~ 0.0
    let sharp_jump = u_shock[190] - u_shock[210];

    // 2. HONEST FAILURE WALL: Entropy-Violating Expansion Shock (u_L = 0.0 for x < 1.0, u_R = 2.0 for x >= 1.0)!
    //    Naive Rankine-Hugoniot gives the SAME algebraic speed s = (0 - 2) / (0 - 2) = 1.0,
    //    YET Lax entropy FAILS (f'(u_L) = 0 < s = 1 < 2 = f'(u_R))!
    //    Physical entropy solution is a continuous rarefaction fan u(x, T) = (x - 1) / T on [1, 3]!
    //    At x = 2.0 (where naive expansion shock would jump 0 -> 2), exact rarefaction gives u(2.0, 1) = 1.0,
    //    and L1 discrepancy vs naive expansion shock on [1, 3] is exact 1.0 (massive entropy violation wall!)
    let mut u0_exp = vec![0.0_f64; n];
    for i in 0..n {
        let x = ((i as f64) + 0.5) * dx;
        u0_exp[i] = if x < 1.0 { 0.0 } else { 2.0 };
    }
    let u_raref = run_godunov(&u0_exp, dx, dt, steps);
    let mut raref_l1_err = 0.0_f64;
    let mut wall_shock_l1_discrep = 0.0_f64;
    for i in 0..n {
        let x = ((i as f64) + 0.5) * dx;
        let u_exact_raref = if x <= 1.0 { 0.0 } else if x >= 3.0 { 2.0 } else { (x - 1.0) / t_fin };
        let u_naive_exp_shock = if x < 2.0 { 0.0 } else { 2.0 };
        raref_l1_err += (u_raref[i] - u_exact_raref).abs() * dx;
        wall_shock_l1_discrep += (u_raref[i] - u_naive_exp_shock).abs() * dx;
    }

    println!("=== RANKINE-HUGONIOT BURGERS SHOCK & EXPANSION-ENTROPY WALL ORACLE ===");
    println!("Compressive shock(2->0): RH speed err={:.3e}, mass_balance_err={:.3e}, jump(1.9->2.1)={:.6}",
             rh_speed_err, mass_balance_err, sharp_jump);
    println!("wall_expansion_entropy(0->2): raref_L1_err={:.6}, L1_discrep_vs_naive_shock={:.6} (exact 1.0!)",
             raref_l1_err, wall_shock_l1_discrep);

    assert!(rh_speed_err < 1.0e-12);
    assert!(mass_balance_err < 1.0e-12);
    assert!(sharp_jump > 1.99);
    assert!(raref_l1_err < 0.05);
    assert!((wall_shock_l1_discrep - 1.0).abs() < 0.05);
    println!("ALL RANKINE-HUGONIOT BURGERS & EXPANSION-ENTROPY WALL CHECKS PASSED");
}
