use std::f64::consts::PI;

#[derive(Clone, Copy)]
struct C { re: f64, im: f64 }
impl C {
    fn new(re: f64, im: f64) -> Self { Self { re, im } }
    fn add(self, o: Self) -> Self { Self::new(self.re + o.re, self.im + o.im) }
    fn mul(self, o: Self) -> Self { Self::new(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re) }
    fn conj(self) -> Self { Self::new(self.re, -self.im) }
    fn arg(self) -> f64 { self.im.atan2(self.re) }
    fn abs2(self) -> f64 { self.re * self.re + self.im * self.im }
    fn exp_i(t: f64) -> Self { Self::new(t.cos(), t.sin()) }
}

fn spin_down(theta: f64, phi: f64) -> [C; 2] {
    // Ground state of H = n . sigma = [[cos t, sin t e^{-i phi}], [sin t e^{i phi}, -cos t]]
    // Eigenvalue -1: |psi_-(theta, phi)> = [-sin(theta/2) e^{-i phi}, cos(theta/2)]
    let s = (0.5 * theta).sin();
    let c = (0.5 * theta).cos();
    let em = C::exp_i(-phi);
    [C::new(-s * em.re, -s * em.im), C::new(c, 0.0)]
}

fn inner(a: [C; 2], b: [C; 2]) -> C {
    a[0].conj().mul(b[0]).add(a[1].conj().mul(b[1]))
}

fn pancharatnam_phase(theta: f64, n_steps: usize, gauge_twist: bool) -> f64 {
    let mut prod = C::new(1.0, 0.0);
    for k in 0..n_steps {
        let phi0 = 2.0 * PI * (k as f64) / (n_steps as f64);
        let phi1 = 2.0 * PI * ((k + 1) as f64) / (n_steps as f64);
        let mut s0 = spin_down(theta, phi0);
        let mut s1 = spin_down(theta, phi1);
        if gauge_twist {
            let g0 = C::exp_i(0.7 * (phi0 * 3.0).sin() + 0.4 * phi0.cos());
            let g1 = C::exp_i(0.7 * (phi1 * 3.0).sin() + 0.4 * phi1.cos());
            s0 = [s0[0].mul(g0), s0[1].mul(g0)];
            s1 = [s1[0].mul(g1), s1[1].mul(g1)];
        }
        prod = prod.mul(inner(s0, s1));
    }
    // Berry phase gamma = -arg(prod) mod 2*pi in [0, 2*pi)
    let mut g = -prod.arg();
    if g < 0.0 { g += 2.0 * PI; }
    g
}

fn lz_survival(delta: f64, v: f64) -> f64 {
    // Exact RK4 evolution of i d/dt psi = H(t) psi, H(t) = [[v*t, delta], [delta, -v*t]]
    // from t = -T to t = +T starting in instantaneous ground state at -T.
    let t_max = 12.0 / v.sqrt();
    let n_steps = 40000usize;
    let dt = (2.0 * t_max) / (n_steps as f64);

    let inst_ground = |t: f64| -> [C; 2] {
        let z = v * t;
        let r = z.hypot(delta);
        if r == 0.0 { return [C::new(0.0, 0.0), C::new(1.0, 0.0)]; }
        let ct = (z / r).clamp(-1.0, 1.0);
        let th = ct.acos();
        [C::new(-(0.5 * th).sin(), 0.0), C::new((0.5 * th).cos(), 0.0)]
    };

    let rhs = |t: f64, y: [C; 2]| -> [C; 2] {
        let z = v * t;
        // -i H y = -i [z y0 + delta y1, delta y0 - z y1]
        let h0 = C::new(z * y[0].re + delta * y[1].re, z * y[0].im + delta * y[1].im);
        let h1 = C::new(delta * y[0].re - z * y[1].re, delta * y[0].im - z * y[1].im);
        [C::new(h0.im, -h0.re), C::new(h1.im, -h1.re)]
    };

    let mut y = inst_ground(-t_max);
    for k in 0..n_steps {
        let t = -t_max + (k as f64) * dt;
        let k1 = rhs(t, y);
        let y2 = [C::new(y[0].re + 0.5 * dt * k1[0].re, y[0].im + 0.5 * dt * k1[0].im),
                  C::new(y[1].re + 0.5 * dt * k1[1].re, y[1].im + 0.5 * dt * k1[1].im)];
        let k2 = rhs(t + 0.5 * dt, y2);
        let y3 = [C::new(y[0].re + 0.5 * dt * k2[0].re, y[0].im + 0.5 * dt * k2[0].im),
                  C::new(y[1].re + 0.5 * dt * k2[1].re, y[1].im + 0.5 * dt * k2[1].im)];
        let k3 = rhs(t + 0.5 * dt, y3);
        let y4 = [C::new(y[0].re + dt * k3[0].re, y[0].im + dt * k3[0].im),
                  C::new(y[1].re + dt * k3[1].re, y[1].im + dt * k3[1].im)];
        let k4 = rhs(t + dt, y4);
        for i in 0..2 {
            y[i].re += (dt / 6.0) * (k1[i].re + 2.0 * k2[i].re + 2.0 * k3[i].re + k4[i].re);
            y[i].im += (dt / 6.0) * (k1[i].im + 2.0 * k2[i].im + 2.0 * k3[i].im + k4[i].im);
        }
    }
    let g_end = inst_ground(t_max);
    inner(g_end, y).abs2()
}

fn main() {
    // 1. Exact Berry phase gamma(theta) = pi * (1 - cos theta) = Omega / 2 for theta = pi/3, pi/2, 2pi/3
    let thetas = [PI / 3.0, PI / 2.0, 2.0 * PI / 3.0];
    let mut max_berry_err = 0.0_f64;
    let mut max_gauge_err = 0.0_f64;
    for &th in &thetas {
        let target = PI * (1.0 - th.cos());
        let g_plain = pancharatnam_phase(th, 4096, false);
        let g_twist = pancharatnam_phase(th, 4096, true);
        max_berry_err = max_berry_err.max((g_plain - target).abs());
        max_gauge_err = max_gauge_err.max((g_plain - g_twist).abs());
    }

    // 2. Adiabatic survival vs Conical Level-Crossing Diabatic Wall (delta = 0)
    let p_adiabatic = lz_survival(1.5, 0.25); // LZ prob = 1 - exp(-pi * 2.25 / 0.25) ~ 1.0
    let p_wall_crossing = lz_survival(0.0, 0.25); // exact conical degeneracy at B=0 => survival = 0.0!

    println!(
        "BERRY_PHASE_ORACLE: max_berry_err={:.3e} max_gauge_err={:.3e} p_adiab={:.8} wall_p_cross={:.3e}",
        max_berry_err, max_gauge_err, p_adiabatic, p_wall_crossing
    );

    assert!(max_berry_err < 1e-6);
    assert!(max_gauge_err < 1e-12);
    assert!(p_adiabatic > 0.999);
    assert!(p_wall_crossing < 1e-12);
    println!("BERRY_PHASE_GEOMETRIC_HOLONOMY_ORACLE_PASS");
}
