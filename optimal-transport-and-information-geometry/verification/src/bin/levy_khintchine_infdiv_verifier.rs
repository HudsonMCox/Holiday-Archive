use std::f64::consts::PI;

#[derive(Clone, Copy)]
struct C { re: f64, im: f64 }
impl C {
    fn new(re: f64, im: f64) -> Self { Self { re, im } }
    fn mul(self, o: Self) -> Self { Self::new(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re) }
    fn powu(self, mut n: usize) -> Self {
        let mut acc = C::new(1.0, 0.0);
        let mut base = self;
        while n > 0 {
            if n & 1 == 1 { acc = acc.mul(base); }
            base = base.mul(base);
            n >>= 1;
        }
        acc
    }
    fn exp(self) -> Self {
        let er = self.re.exp();
        Self::new(er * self.im.cos(), er * self.im.sin())
    }
    fn dist(self, o: Self) -> f64 { (self.re - o.re).hypot(self.im - o.im) }
}

fn main() {
    // 1. Exact infinite divisibility phi_n(t)^n = phi(t) for Gaussian, Poisson, Cauchy (alpha=1 stable)
    let ts = [0.25_f64, 0.75, 1.5, 2.4];
    let ns = [2usize, 4, 8];
    let mut max_id_err = 0.0_f64;
    for &t in &ts {
        // Gaussian (sigma^2 = 2): psi(t) = -t^2
        let phi_g = C::new(-t * t, 0.0).exp();
        // Poisson (lambda = 3): psi(t) = 3*(e^{it} - 1)
        let psi_p = C::new(3.0 * (t.cos() - 1.0), 3.0 * t.sin());
        let phi_p = psi_p.exp();
        // Cauchy (gamma = 1.5): psi(t) = -1.5 * |t|
        let phi_c = C::new(-1.5 * t.abs(), 0.0).exp();
        for &n in &ns {
            let fn_f = n as f64;
            let pg_n = C::new(-t * t / fn_f, 0.0).exp().powu(n);
            let pp_n = C::new(psi_p.re / fn_f, psi_p.im / fn_f).exp().powu(n);
            let pc_n = C::new(-1.5 * t.abs() / fn_f, 0.0).exp().powu(n);
            max_id_err = max_id_err.max(pg_n.dist(phi_g)).max(pp_n.dist(phi_p)).max(pc_n.dist(phi_c));
        }
    }

    // 2. Exact Levy-Khintchine integral for Gamma(k=2, theta=1):
    // psi(t) = int_0^inf (e^{itx} - 1) * (2 e^{-x} / x) dx = -2 ln(1 - i t)
    // Integrate with change of variable x = u^2 (removes 1/x removable singularity cleanly!)
    // dx / x = 2 du / u, and (e^{i t u^2} - 1)/u -> 0 smoothly as u -> 0!
    let t0 = 1.2_f64;
    let m = 20000usize;
    let u_max = 8.0_f64; // x_max = 64 => e^{-64} ~ 1e-28
    let du = u_max / (m as f64);
    let mut lk_re = 0.0_f64;
    let mut lk_im = 0.0_f64;
    for j in 1..=m {
        let u = (j as f64) * du;
        let x = u * u;
        let w = if j == m { 1.0 } else if j % 2 == 1 { 4.0 } else { 2.0 };
        let k_fac = 4.0 * (-x).exp() / u;
        lk_re += w * (du / 3.0) * ((t0 * x).cos() - 1.0) * k_fac;
        lk_im += w * (du / 3.0) * (t0 * x).sin() * k_fac;
    }
    // Analytic -2 ln(1 - i t0) = -ln(1 + t0^2) + 2 i atan(t0)
    let exact_re = -(1.0 + t0 * t0).ln();
    let exact_im = 2.0 * t0.atan();
    let lk_gamma_err = (lk_re - exact_re).hypot(lk_im - exact_im);

    // 3. Honest Failure Wall: Bounded-support Rademacher X in {-1, +1} cannot be infinitely divisible!
    // phi_X(t) = cos(t) vanishes at pi/2 and hits -1 at t = pi (a characteristic function of an
    // infinitely divisible law NEVER vanishes anywhere on R, and cannot equal a square of a real cf!).
    let phi_rad_half_pi = (0.5 * PI).cos().abs();
    let phi_rad_pi = PI.cos(); // -1.0 < 0!
    let wall_min_sq_gap = 0.0 - phi_rad_pi; // any real phi_2^2 >= 0 has gap >= 1.0 from -1.0!

    println!(
        "LEVY_KHINTCHINE_ORACLE: max_id_err={:.3e} lk_gamma_err={:.3e} wall_rad_pi2={:.3e} wall_rad_pi={:.6} wall_gap={:.6}",
        max_id_err, lk_gamma_err, phi_rad_half_pi, phi_rad_pi, wall_min_sq_gap
    );

    assert!(max_id_err < 1e-14);
    assert!(lk_gamma_err < 1e-8);
    assert!(phi_rad_half_pi < 1e-15);
    assert!((phi_rad_pi - (-1.0)).abs() < 1e-15);
    assert!((wall_min_sq_gap - 1.0).abs() < 1e-15);
    println!("LEVY_KHINTCHINE_INFDIV_ORACLE_PASS");
}
