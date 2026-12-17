// Pure-Rust exact numerical oracle for 2D Torus Heat-Kernel Trace, Weyl Short-Time
// Minakshisundaram-Pleijel Asymptotics, and Long-Time Zero-Mode Topological Floor Wall.
// Zero external crates, compiled with rustc -O.

use std::f64::consts::PI;

// Exact spectral heat-kernel trace on flat 2-torus T^2 = [0, 2*pi)^2 (Area = 4*pi^2):
// Theta(t) = sum_{m, n in Z} exp(-(m^2 + n^2) * t) = (theta_3(e^-t))^2
fn theta_t2(t: f64) -> f64 {
    let mut s = 1.0_f64;
    let mut m = 1i64;
    loop {
        let term = 2.0 * (-((m * m) as f64) * t).exp();
        s += term;
        if term < 1.0e-16 { break; }
        m += 1;
    }
    s * s
}

fn main() {
    // 1. Short-time Minakshisundaram-Pleijel / Weyl expansion:
    //    4*pi*t * Theta(t) = Area(T^2) * (1 + 4*exp(-pi^2 / t) + ...) = 4*pi^2 + O(exp(-pi^2 / t))!
    //    At t = 0.1: pi/t = 31.415926535898, exp(-pi^2/0.1) = 1.4e-43 => 4*pi*t*Theta(t) == 4*pi^2 to 1e-14!
    let area_t2 = 4.0 * PI * PI;
    let th_01 = theta_t2(0.1);
    let th_005 = theta_t2(0.05);
    let mp_err_01 = (4.0 * PI * 0.1 * th_01 - area_t2).abs();
    let mp_err_005 = (4.0 * PI * 0.05 * th_005 - area_t2).abs();

    // 2. Exact Poisson-Jacobi modular duality at t = 1.0:
    //    Theta(t) == (pi / t) * Theta(pi^2 / t)!
    let lhs_mod = theta_t2(1.0);
    let rhs_mod = PI * theta_t2(PI * PI);
    let modular_err = (lhs_mod - rhs_mod).abs();

    // 3. Exact Weyl eigenvalue counting function N(L) = #{(m,n) in Z^2 : m^2 + n^2 <= L} ~ pi * L!
    let count_lattice = |lam: i64| -> i64 {
        let r = (lam as f64).sqrt().floor() as i64;
        let mut cnt = 0i64;
        for m in -r..=r {
            for n in -r..=r {
                if m * m + n * n <= lam { cnt += 1; }
            }
        }
        cnt
    };
    let n_100 = count_lattice(100);      // 317 vs 100*pi = 314.159
    let n_1000 = count_lattice(1000);    // 3149 vs 1000*pi = 3141.59
    let n_10000 = count_lattice(10000);  // 31417 vs 10000*pi = 31415.93
    let weyl_rel_10000 = ((n_10000 as f64) - 10000.0 * PI).abs() / (10000.0 * PI);

    // 4. HONEST FAILURE WALL: Long-time t = 10.0 breaks short-time Weyl asymptotics!
    //    Short-time Weyl predicts Area/(4*pi*t) = pi/10 = 0.314159,
    //    while true spectral trace Theta(10) = 1.000181600 >= b_0(T^2) = 1 (harmonic zero-mode floor!)
    //    Relative error = 68.59% — short-time heat asymptotics completely fail at large diffusion time!
    let th_10 = theta_t2(10.0);
    let weyl_10 = area_t2 / (4.0 * PI * 10.0); // pi / 10
    let wall_long_t_rel_err = (th_10 - weyl_10).abs() / th_10;

    println!("=== 2D TORUS HEAT-KERNEL WEYL ASYMPTOTICS & ZERO-MODE FLOOR ORACLE ===");
    println!("Minakshisundaram-Pleijel(t=0.1,0.05): err_01={:.3e}, err_005={:.3e} (Area=4*pi^2)",
             mp_err_01, mp_err_005);
    println!("Modular duality(t=1): Theta(1)={:.12}, pi*Theta(pi^2)={:.12}, err={:.3e}",
             lhs_mod, rhs_mod, modular_err);
    println!("Weyl counting: N(100)={}, N(1000)={}, N(10000)={} (rel_err={:.4}%)",
             n_100, n_1000, n_10000, 100.0 * weyl_rel_10000);
    println!("wall_long_time(t=10): true_Theta={:.9} >= b0=1 vs Weyl_pi/10={:.9} (rel_err={:.2}%!)",
             th_10, weyl_10, 100.0 * wall_long_t_rel_err);

    assert!(mp_err_01 < 1.0e-13);
    assert!(mp_err_005 < 1.0e-13);
    assert!(modular_err < 1.0e-14);
    assert_eq!((n_100, n_1000, n_10000), (317, 3149, 31417));
    assert!(weyl_rel_10000 < 1.0e-4);
    assert!(th_10 >= 1.0 && wall_long_t_rel_err > 0.68, "Long-time Weyl asymptotics must fail by >68%");
    println!("ALL HEAT-KERNEL WEYL & ZERO-MODE FLOOR CHECKS PASSED");
}
