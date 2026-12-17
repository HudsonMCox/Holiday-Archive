// Pure-Rust exact numerical oracle for Poincare-Bendixson Trapping Annulus,
// Stuart-Landau Limit Cycle Contraction, and 3D Lorenz Chaos Failure Wall.
// Zero external crates, compiled with rustc -O.

use std::f64::consts::PI;

fn stuart_landau_rhs(x: f64, y: f64, mu: f64, omega: f64) -> (f64, f64) {
    let r2 = x * x + y * y;
    let dx = x * (mu - r2) - omega * y;
    let dy = y * (mu - r2) + omega * x;
    (dx, dy)
}

fn rk4_sl(mut x: f64, mut y: f64, mu: f64, omega: f64, dt: f64, steps: usize) -> (f64, f64) {
    for _ in 0..steps {
        let (k1x, k1y) = stuart_landau_rhs(x, y, mu, omega);
        let (k2x, k2y) = stuart_landau_rhs(x + 0.5 * dt * k1x, y + 0.5 * dt * k1y, mu, omega);
        let (k3x, k3y) = stuart_landau_rhs(x + 0.5 * dt * k2x, y + 0.5 * dt * k2y, mu, omega);
        let (k4x, k4y) = stuart_landau_rhs(x + dt * k3x, y + dt * k3y, mu, omega);
        x += (dt / 6.0) * (k1x + 2.0 * k2x + 2.0 * k3x + k4x);
        y += (dt / 6.0) * (k1y + 2.0 * k2y + 2.0 * k3y + k4y);
    }
    (x, y)
}

fn lorenz_rhs(s: [f64; 3]) -> [f64; 3] {
    let sigma = 10.0;
    let rho = 28.0;
    let beta = 8.0 / 3.0;
    [
        sigma * (s[1] - s[0]),
        s[0] * (rho - s[2]) - s[1],
        s[0] * s[1] - beta * s[2],
    ]
}

fn rk4_lorenz(mut s: [f64; 3], dt: f64, steps: usize) -> [f64; 3] {
    for _ in 0..steps {
        let k1 = lorenz_rhs(s);
        let s2 = [s[0] + 0.5 * dt * k1[0], s[1] + 0.5 * dt * k1[1], s[2] + 0.5 * dt * k1[2]];
        let k2 = lorenz_rhs(s2);
        let s3 = [s[0] + 0.5 * dt * k2[0], s[1] + 0.5 * dt * k2[1], s[2] + 0.5 * dt * k2[2]];
        let k3 = lorenz_rhs(s3);
        let s4 = [s[0] + dt * k3[0], s[1] + dt * k3[1], s[2] + dt * k3[2]];
        let k4 = lorenz_rhs(s4);
        for i in 0..3 {
            s[i] += (dt / 6.0) * (k1[i] + 2.0 * k2[i] + 2.0 * k3[i] + k4[i]);
        }
    }
    s
}

fn main() {
    let mu = 4.0_f64;      // exact limit cycle radius r* = sqrt(4) = 2
    let omega = 2.0 * PI;  // exact period T = 1.0

    // 1. Exact trapping annulus A = {1 <= r <= 3}:
    //    inner boundary r=1: r_dot = 1*(4 - 1) = +3 > 0 (strictly inward)
    //    outer boundary r=3: r_dot = 3*(4 - 9) = -15 < 0 (strictly inward)
    //    zero equilibria inside A since r_dot = 0 only at r = 0, 2 and theta_dot = 2*pi != 0 everywhere in A!
    let r_dot_inner = 1.0 * (mu - 1.0);
    let r_dot_outer = 3.0 * (mu - 9.0);

    // 2. Exact closed-form radial evolution:
    //    r(t) = sqrt(mu) / sqrt(1 + (mu / r0^2 - 1) * exp(-2 * mu * t))
    //    Verify both from inside (r0 = 1.0) and outside (r0 = 3.0) over t = 0.5 (half turn) and t = 1.0 (full Poincare return)
    let exact_r = |r0: f64, t: f64| -> f64 {
        mu.sqrt() / (1.0 + (mu / (r0 * r0) - 1.0) * (-2.0 * mu * t).exp()).sqrt()
    };

    let dt = 1.0e-4_f64;
    let (x_in, y_in) = rk4_sl(1.0, 0.0, mu, omega, dt, 10_000);   // t = 1.0
    let (x_out, y_out) = rk4_sl(3.0, 0.0, mu, omega, dt, 10_000); // t = 1.0
    let r_in_num = (x_in * x_in + y_in * y_in).sqrt();
    let r_out_num = (x_out * x_out + y_out * y_out).sqrt();
    let r_in_exact = exact_r(1.0, 1.0);
    let r_out_exact = exact_r(3.0, 1.0);
    let rk4_in_err = (r_in_num - r_in_exact).abs();
    let rk4_out_err = (r_out_num - r_out_exact).abs();

    // 3. Exact Poincare return map Floquet multiplier:
    //    P(r) = sqrt(mu / (1 + (mu/r^2 - 1)*exp(-2*mu*T))), P'(r*) = exp(-2*mu*T) = exp(-8)
    let eps = 1.0e-6_f64;
    let r_star = 2.0_f64;
    let (xp, yp) = rk4_sl(r_star + eps, 0.0, mu, omega, dt, 10_000);
    let (xm, ym) = rk4_sl(r_star - eps, 0.0, mu, omega, dt, 10_000);
    let poincare_deriv_num = ((xp * xp + yp * yp).sqrt() - (xm * xm + ym * ym).sqrt()) / (2.0 * eps);
    let poincare_deriv_exact = (-2.0 * mu * 1.0).exp(); // e^{-8}
    let poincare_err = (poincare_deriv_num - poincare_deriv_exact).abs();

    // 4. Radial Lyapunov function V(r) = 1/2 (r^2 - mu)^2 strictly decreases: V_dot = -2 r^2 (r^2 - mu)^2
    let v_init_in = 0.5 * (1.0_f64 - mu).powi(2); // 4.5
    let v_final_in = 0.5 * (r_in_num * r_in_num - mu).powi(2);
    let lyap_ratio = v_final_in / v_init_in;

    // 5. HONEST FAILURE WALL: 3D Lorenz system has a compact trapping region with negative divergence
    //    div(F) = -(sigma + 1 + beta) = -41/3 < 0, yet escapes Poincare-Bendixson into a strange attractor
    //    with positive maximal Lyapunov exponent lambda_1 ~ 0.9056!
    let lorenz_div = -(10.0 + 1.0 + 8.0 / 3.0);
    let dt_l = 1.0e-3_f64;
    // Burn-in onto the attractor
    let mut s1 = rk4_lorenz([1.0, 1.0, 1.0], dt_l, 10_000);
    let delta0 = 1.0e-7_f64;
    let mut s2 = [s1[0] + delta0, s1[1], s1[2]];
    let mut sum_log = 0.0_f64;
    let renorm_steps = 100usize; // 0.1s per interval
    let n_intervals = 200usize;  // total T = 20.0s
    let mut max_radius = 0.0_f64;
    for _ in 0..n_intervals {
        s1 = rk4_lorenz(s1, dt_l, renorm_steps);
        s2 = rk4_lorenz(s2, dt_l, renorm_steps);
        let rad = (s1[0] * s1[0] + s1[1] * s1[1] + s1[2] * s1[2]).sqrt();
        if rad > max_radius { max_radius = rad; }
        let dx = s2[0] - s1[0];
        let dy = s2[1] - s1[1];
        let dz = s2[2] - s1[2];
        let dist = (dx * dx + dy * dy + dz * dz).sqrt();
        sum_log += (dist / delta0).ln();
        let scale = delta0 / dist;
        s2 = [s1[0] + dx * scale, s1[1] + dy * scale, s1[2] + dz * scale];
    }
    let lambda_max_lorenz = sum_log / ((n_intervals * renorm_steps) as f64 * dt_l);

    println!("=== POINCARE-BENDIXSON LIMIT CYCLE & 3D LORENZ ESCAPE ORACLE ===");
    println!("trapping_annulus: r_dot(1) = {:.1}, r_dot(3) = {:.1}", r_dot_inner, r_dot_outer);
    println!("r_in_num = {:.12}, r_in_exact = {:.12}, rk4_in_err = {:.3e}", r_in_num, r_in_exact, rk4_in_err);
    println!("r_out_num = {:.12}, r_out_exact = {:.12}, rk4_out_err = {:.3e}", r_out_num, r_out_exact, rk4_out_err);
    println!("poincare_deriv_num = {:.12}, exact_e^-8 = {:.12}, err = {:.3e}", poincare_deriv_num, poincare_deriv_exact, poincare_err);
    println!("lyap_v_init = {:.4}, lyap_v_final = {:.3e}, ratio = {:.3e}", v_init_in, v_final_in, lyap_ratio);
    println!("wall_lorenz_div = {:.6}, wall_max_radius = {:.3}, wall_lambda_max = {:.6}", lorenz_div, max_radius, lambda_max_lorenz);

    assert!((r_dot_inner - 3.0).abs() < 1.0e-12);
    assert!((r_dot_outer + 15.0).abs() < 1.0e-12);
    assert!(rk4_in_err < 1.0e-10, "rk4_in_err too large");
    assert!(rk4_out_err < 1.0e-10, "rk4_out_err too large");
    assert!(poincare_err < 1.0e-8, "poincare_err too large");
    assert!(lyap_ratio < 1.0e-5, "Lyapunov contraction failed");
    assert!(lorenz_div < -13.0 && max_radius < 60.0, "Lorenz must stay in compact dissipative trap");
    assert!(lambda_max_lorenz > 0.75, "Lorenz must exhibit positive chaotic Lyapunov exponent");
    println!("ALL POINCARE-BENDIXSON & 3D LORENZ WALL CHECKS PASSED");
}
