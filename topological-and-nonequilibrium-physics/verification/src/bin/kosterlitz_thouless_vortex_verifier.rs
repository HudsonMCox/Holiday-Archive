// Pure-Rust exact numerical oracle for Berezinskii-Kosterlitz-Thouless (BKT) 2D XY Vortex
// Unbinding Transition, Quantized Plaquette Winding Number, Universal Jump 2/pi, and T > T_BKT Wall.
// Zero external crates, compiled with rustc -O.

use std::f64::consts::PI;

fn wrap_pi(mut a: f64) -> f64 {
    while a > PI { a -= 2.0 * PI; }
    while a <= -PI { a += 2.0 * PI; }
    a
}

fn plaquette_winding(th: [f64; 4]) -> f64 {
    let s = wrap_pi(th[1] - th[0]) + wrap_pi(th[2] - th[1]) + wrap_pi(th[3] - th[2]) + wrap_pi(th[0] - th[3]);
    s / (2.0 * PI)
}

fn main() {
    // 1. Exact Discrete Plaquette Winding Number on 2D XY Lattice:
    //    Vortex center at (0.5, 0.5) inside unit square (0,0)->(1,0)->(1,1)->(0,1):
    //      theta(x, y) = atan2(y - 0.5, x - 0.5) => exact winding w = +1.0!
    //    Antivortex theta = -atan2(...) => exact winding w = -1.0!
    //    Smooth spin-wave field (vortex-free, center outside at (5.0, 5.0)) => exact winding w = 0.0!
    let corners: [(f64, f64); 4] = [(0.0, 0.0), (1.0, 0.0), (1.0, 1.0), (0.0, 1.0)];
    let mut th_v = [0.0_f64; 4];
    let mut th_av = [0.0_f64; 4];
    let mut th_sw = [0.0_f64; 4];
    for i in 0..4 {
        let (x, y) = corners[i];
        th_v[i] = (y - 0.5).atan2(x - 0.5);
        th_av[i] = -(y - 0.5).atan2(x - 0.5);
        th_sw[i] = (y - 5.0).atan2(x - 5.0);
    }
    let w_vortex = plaquette_winding(th_v);
    let w_antivortex = plaquette_winding(th_av);
    let w_spinwave = plaquette_winding(th_sw);
    let winding_err = (w_vortex - 1.0).abs().max((w_antivortex + 1.0).abs()).max(w_spinwave.abs());

    // 2. Exact BKT Vortex Free Energy F(T, L) = (pi*J - 2*T) * ln(L/a) with J = 1.0, k_B = 1.0:
    //    Exact critical temperature T_BKT = pi * J / 2 = 1.570796326795!
    //    Universal Nelson-Kosterlitz stiffness-to-temperature jump: J / T_BKT === 2 / pi = 0.636619772368!
    //    Subcritical bound phase (T = 0.5 * T_BKT): F(L = 10^4) = +(pi/2) * ln(10^4) = +14.467554 > 0 (vortices CONFINED!)
    let j_coup = 1.0_f64;
    let t_bkt = 0.5 * PI * j_coup;
    let nk_jump = j_coup / t_bkt;
    let nk_err = (nk_jump - 2.0 / PI).abs();
    let f_sub = (PI * j_coup - 2.0 * (0.5 * t_bkt)) * (1.0e4_f64).ln(); // exact (pi/2)*4*ln(10) > 0!
    let f_crit = (PI * j_coup - 2.0 * t_bkt) * (1.0e4_f64).ln();        // exact 0.0!

    // 3. HONEST FAILURE WALL: Supercritical Vortex Unbinding (T = 2.0 * T_BKT > T_BKT)!
    //    Free energy turns strictly NEGATIVE and diverges to -infinity as L -> inf:
    //    At L = 10^4: F_super = -pi * ln(10^4) = -28.935108 < 0 (spontaneous vortex proliferation destroys quasi-LRO!)
    let wall_f_super = (PI * j_coup - 2.0 * (2.0 * t_bkt)) * (1.0e4_f64).ln();
    let wall_ratio = wall_f_super / f_sub; // exact -2.0!

    println!("=== BKT 2D XY VORTEX UNBINDING, WINDING QUANTIZATION & SUPERCRITICAL WALL ORACLE ===");
    println!("Plaquette winding: vortex={:.1}, antivortex={:.1}, spin-wave={:.1}, err={:.3e}",
             w_vortex, w_antivortex, w_spinwave, winding_err);
    println!("BKT(J=1): T_BKT={:.9}, NK_jump={:.9} (2/pi err={:.3e}), F_sub(L=1e4)=+{:.6}, F_crit={:.3e}",
             t_bkt, nk_jump, nk_err, f_sub, f_crit);
    println!("wall_vortex_unbinding(T=2*T_BKT, L=1e4): F_super={:.6} (<0, ratio={:.4} vs F_sub, UNBOUND!)",
             wall_f_super, wall_ratio);

    assert!(winding_err < 1.0e-15);
    assert!(nk_err < 1.0e-15 && f_crit.abs() < 1.0e-14);
    assert!(f_sub > 14.4);
    assert!(wall_f_super < -28.9 && (wall_ratio + 2.0).abs() < 1.0e-14);
    println!("ALL BKT VORTEX QUANTIZATION & UNBINDING WALL CHECKS PASSED");
}
