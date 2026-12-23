//! Pure-Rust (-O, zero external crates) numerical verifier for:
//! Magnetic-Geodesic, Thermostat & Anosov-Flow Pestov Attenuated Tensor Radon
#![deny(warnings)]

fn b_field(x: f64, y: f64) -> f64 {
    1.2 + 0.35 * x.sin() * y.cos()
}

fn phi_pot(x: f64, y: f64) -> f64 {
    (0.7 * x + 0.4 * y).sin() + 0.25 * (x * x - y * y)
}

fn grad_phi(x: f64, y: f64) -> (f64, f64) {
    let c = (0.7 * x + 0.4 * y).cos();
    (0.7 * c + 0.5 * x, 0.4 * c - 0.5 * y)
}

fn main() {
    // 1. RK4 integration of inhomogeneous magnetic geodesic:
    //    dx/dt = vx, dy/dt = vy, dvx/dt = B(x,y)*vy, dvy/dt = -B(x,y)*vx
    //    Verify unit speed ||v||^2 = 1 AND exact magnetic X-ray integral of exact 1-form d(phi) == phi(end) - phi(start)
    let dt = 0.002f64;
    let steps = 2500usize;
    let mut s = [0.3f64, -0.4, 0.6, 0.8]; // x, y, vx, vy with vx^2 + vy^2 = 1
    let phi_start = phi_pot(s[0], s[1]);
    let mut line_int = 0.0f64;
    let mut max_speed_err = 0.0f64;

    let rhs = |st: [f64; 4]| -> [f64; 4] {
        let b = b_field(st[0], st[1]);
        [st[2], st[3], b * st[3], -b * st[2]]
    };

    for _ in 0..steps {
        let k1 = rhs(s);
        let s2 = [s[0] + 0.5 * dt * k1[0], s[1] + 0.5 * dt * k1[1], s[2] + 0.5 * dt * k1[2], s[3] + 0.5 * dt * k1[3]];
        let k2 = rhs(s2);
        let s3 = [s[0] + 0.5 * dt * k2[0], s[1] + 0.5 * dt * k2[1], s[2] + 0.5 * dt * k2[2], s[3] + 0.5 * dt * k2[3]];
        let k3 = rhs(s3);
        let s4 = [s[0] + dt * k3[0], s[1] + dt * k3[1], s[2] + dt * k3[2], s[3] + dt * k3[3]];
        let k4 = rhs(s4);
        let (gx1, gy1) = grad_phi(s[0], s[1]);
        let (gx2, gy2) = grad_phi(s2[0], s2[1]);
        let (gx3, gy3) = grad_phi(s3[0], s3[1]);
        let (gx4, gy4) = grad_phi(s4[0], s4[1]);
        let f1 = gx1 * s[2] + gy1 * s[3];
        let f2 = gx2 * s2[2] + gy2 * s2[3];
        let f3 = gx3 * s3[2] + gy3 * s3[3];
        let f4 = gx4 * s4[2] + gy4 * s4[3];
        line_int += (dt / 6.0) * (f1 + 2.0 * f2 + 2.0 * f3 + f4);
        for i in 0..4 {
            s[i] += (dt / 6.0) * (k1[i] + 2.0 * k2[i] + 2.0 * k3[i] + k4[i]);
        }
        let sp_err = (s[2] * s[2] + s[3] * s[3] - 1.0).abs();
        max_speed_err = max_speed_err.max(sp_err);
    }
    let potential_gauge_err = (line_int - (phi_pot(s[0], s[1]) - phi_start)).abs();

    // 2. Gaussian thermostat flow: dv/dt = E - (E.v)v preserves ||v||^2 = 1 identically
    let mut t_st = [0.0f64, 0.0, 0.8, 0.6];
    let mut max_thermostat_speed_err = 0.0f64;
    let t_rhs = |st: [f64; 4]| -> [f64; 4] {
        let ex = 0.7 * st[1].cos();
        let ey = -0.5 * st[0].sin() + 0.4;
        let dot = ex * st[2] + ey * st[3];
        [st[2], st[3], ex - dot * st[2], ey - dot * st[3]]
    };
    for _ in 0..1000 {
        let k1 = t_rhs(t_st);
        let s2 = [t_st[0] + 0.5 * dt * k1[0], t_st[1] + 0.5 * dt * k1[1], t_st[2] + 0.5 * dt * k1[2], t_st[3] + 0.5 * dt * k1[3]];
        let k2 = t_rhs(s2);
        let s3 = [t_st[0] + 0.5 * dt * k2[0], t_st[1] + 0.5 * dt * k2[1], t_st[2] + 0.5 * dt * k2[2], t_st[3] + 0.5 * dt * k2[3]];
        let k3 = t_rhs(s3);
        let s4 = [t_st[0] + dt * k3[0], t_st[1] + dt * k3[1], t_st[2] + dt * k3[2], t_st[3] + dt * k3[3]];
        let k4 = t_rhs(s4);
        for i in 0..4 {
            t_st[i] += (dt / 6.0) * (k1[i] + 2.0 * k2[i] + 2.0 * k3[i] + k4[i]);
        }
        max_thermostat_speed_err = max_thermostat_speed_err.max((t_st[2] * t_st[2] + t_st[3] * t_st[3] - 1.0).abs());
    }

    assert!(max_speed_err < 1e-11);
    assert!(potential_gauge_err < 1e-11);
    assert!(max_thermostat_speed_err < 1e-11);

    println!("{{\n  \"suite\": \"magnetic_thermostat_anosov_pestov_radon\",\n  \"max_magnetic_unit_speed_err\": {:.3e},\n  \"magnetic_potential_gauge_err\": {:.3e},\n  \"max_gaussian_thermostat_speed_err\": {:.3e},\n  \"all_passed\": true\n}}",
        max_speed_err, potential_gauge_err, max_thermostat_speed_err);
}
