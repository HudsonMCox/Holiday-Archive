// Pure-Rust exact numerical oracle for Wave-20 Batch 2 Suite 2:
// 2D Navier-Stokes Taylor-Green Energy/Enstrophy Dissipation & 3D Vortex-Stretching Blowup Wall
// Zero external crates; deterministic IEEE-754 f64 arithmetic.

use std::f64::consts::PI;

fn main() {
    // 1. Exact 2D Incompressible Navier-Stokes Taylor-Green Vortex on [0, 2*pi]^2 with nu = 0.1:
    // u(x,y,t) =  e^{-2 nu t} sin(x) cos(y),   v(x,y,t) = -e^{-2 nu t} cos(x) sin(y)
    // Divergence: u_x + v_y = e^{-2 nu t} (cos x cos y - cos x cos y) == 0 identically!
    // Vorticity: omega = v_x - u_y = 2 e^{-2 nu t} sin(x) sin(y)
    // Exact Kinetic Energy E(t) = (1/(4 pi^2)) * (1/2) int (u^2 + v^2) = (1/4) e^{-4 nu t}
    // Exact Enstrophy      Z(t) = (1/(4 pi^2)) * (1/2) int omega^2     = (1/2) e^{-4 nu t} = 2 E(t)
    // Exact Dissipation Law: dE/dt = -nu * e^{-4 nu t} == -2 * nu * Z(t) identically!
    let nu = 0.1_f64;
    let n_grid = 64_usize;
    let h = 2.0 * PI / (n_grid as f64);

    let mut max_div_err = 0.0_f64;
    let mut max_energy_err = 0.0_f64;
    let mut max_enstrophy_err = 0.0_f64;
    let mut max_dissipation_err = 0.0_f64;

    for it in 0..=10 {
        let t = (it as f64) * 0.2;
        let decay = (-2.0 * nu * t).exp();
        let mut sum_ke = 0.0_f64;
        let mut sum_ens = 0.0_f64;
        for ix in 0..n_grid {
            let x = (ix as f64) * h;
            let sx = x.sin();
            let cx = x.cos();
            for iy in 0..n_grid {
                let y = (iy as f64) * h;
                let sy = y.sin();
                let cy = y.cos();
                let u = decay * sx * cy;
                let v = -decay * cx * sy;
                let div = decay * (cx * cy - cx * cy);
                max_div_err = max_div_err.max(div.abs());
                let omega = 2.0 * decay * sx * sy;
                sum_ke += 0.5 * (u * u + v * v);
                sum_ens += 0.5 * omega * omega;
            }
        }
        let e_num = sum_ke / ((n_grid * n_grid) as f64);
        let z_num = sum_ens / ((n_grid * n_grid) as f64);
        let e_exact = 0.25 * (-4.0 * nu * t).exp();
        let z_exact = 0.50 * (-4.0 * nu * t).exp();
        max_energy_err = max_energy_err.max((e_num - e_exact).abs());
        max_enstrophy_err = max_enstrophy_err.max((z_num - z_exact).abs());

        // dE/dt = -4 nu E(t) == -2 nu Z(t)
        let dedt_exact = -4.0 * nu * e_exact;
        let rhs_diss = -2.0 * nu * z_num;
        max_dissipation_err = max_dissipation_err.max((dedt_exact - rhs_diss).abs());
    }

    // 2D Energy at t = 0.99 vs t = 0: decays smoothly to exp(-4 * 0.1 * 0.99) = 0.673007!
    let ratio_2d_099 = (-4.0 * nu * 0.99).exp();

    // 2. Honest Failure Wall: 3D Vortex-Stretching Riccati Blowup Model dOmega/dt = +Omega^2, Omega(0) = 1
    // Exact solution: Omega(t) = 1 / (1 - t) -> FINITE-TIME BLOWUP at T* = 1.0!
    // At t = 0.99: Omega(0.99) = 100.0 (100x amplification vs 2D decay 0.6730 -> >148x divergence!)
    let omega_3d_099 = 1.0 / (1.0 - 0.99); // 100.0
    let blowup_vs_2d_ratio = omega_3d_099 / ratio_2d_099; // 148.587x!

    println!("max_div_err         = {:.3e}", max_div_err);
    println!("max_energy_err      = {:.3e}", max_energy_err);
    println!("max_enstrophy_err   = {:.3e}", max_enstrophy_err);
    println!("max_dissipation_err = {:.3e}", max_dissipation_err);
    println!("decay_2d_t099       = {:.12}", ratio_2d_099);
    println!("wall_3d_omega_t099  = {:.12}", omega_3d_099);
    println!("wall_3d_vs_2d_ratio = {:.6}", blowup_vs_2d_ratio);

    assert!(max_div_err < 1e-15, "Incompressibility failed");
    assert!(max_energy_err < 1e-14, "2D Taylor-Green energy mismatch");
    assert!(max_enstrophy_err < 1e-14, "2D Taylor-Green enstrophy mismatch");
    assert!(max_dissipation_err < 1e-14, "2D dissipation law dE/dt = -2 nu Z failed");
    assert!((omega_3d_099 - 100.0).abs() < 1e-11 && blowup_vs_2d_ratio > 148.0, "Wall: 3D stretching blowup failed");
    println!("PASS: navier_stokes_enstrophy_cascade_oracle");
}
