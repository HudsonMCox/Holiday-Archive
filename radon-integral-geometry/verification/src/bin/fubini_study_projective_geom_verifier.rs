use std::f64::consts::PI;

#[derive(Clone, Copy)]
struct C {
    re: f64,
    im: f64,
}

impl C {
    fn new(re: f64, im: f64) -> Self { Self { re, im } }
    fn add(self, o: Self) -> Self { Self::new(self.re + o.re, self.im + o.im) }
    fn mul(self, o: Self) -> Self {
        Self::new(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)
    }
    fn conj(self) -> Self { Self::new(self.re, -self.im) }
    fn abs(self) -> f64 { self.re.hypot(self.im) }
    fn arg(self) -> f64 { self.im.atan2(self.re) }
    fn exp_i(theta: f64) -> Self { Self::new(theta.cos(), theta.sin()) }
}

fn inner(a: [C; 2], b: [C; 2]) -> C {
    a[0].conj().mul(b[0]).add(a[1].conj().mul(b[1]))
}

fn norm(a: [C; 2]) -> f64 {
    inner(a, a).re.max(0.0).sqrt()
}

fn normalize(a: [C; 2]) -> [C; 2] {
    let n = norm(a);
    [C::new(a[0].re / n, a[0].im / n), C::new(a[1].re / n, a[1].im / n)]
}

fn d_fs(a: [C; 2], b: [C; 2]) -> f64 {
    let ov = inner(a, b).abs().clamp(0.0, 1.0);
    ov.acos()
}

fn bloch(a: [C; 2]) -> [f64; 3] {
    let ab = a[0].conj().mul(a[1]);
    let x = 2.0 * ab.re;
    let y = 2.0 * ab.im;
    let z = a[0].abs().powi(2) - a[1].abs().powi(2);
    [x, y, z]
}

fn main() {
    // 1. Projective gauge & U(2) isometry invariance of Fubini-Study distance
    let psi = normalize([C::new(0.6, 0.2), C::new(-0.3, 0.7)]);
    let phi = normalize([C::new(0.1, -0.8), C::new(0.5, 0.25)]);
    let d0 = d_fs(psi, phi);

    // Phase gauge rotation: e^{i alpha} psi, e^{i beta} phi
    let p_a = C::exp_i(1.234567);
    let p_b = C::exp_i(-2.718281);
    let psi_g = [psi[0].mul(p_a), psi[1].mul(p_a)];
    let phi_g = [phi[0].mul(p_b), phi[1].mul(p_b)];
    let gauge_err = (d_fs(psi_g, phi_g) - d0).abs();

    // Arbitrary SU(2) unitary U = [[u00, u01], [-u01*, u00*]]
    let th = 0.73_f64;
    let u00 = C::exp_i(0.41).mul(C::new(th.cos(), 0.0));
    let u01 = C::exp_i(-1.17).mul(C::new(th.sin(), 0.0));
    let u10 = C::new(-u01.re, u01.im);
    let u11 = u00.conj();
    let apply_u = |v: [C; 2]| -> [C; 2] {
        [u00.mul(v[0]).add(u01.mul(v[1])), u10.mul(v[0]).add(u11.mul(v[1]))]
    };
    let u_err = (d_fs(apply_u(psi), apply_u(phi)) - d0).abs();

    // 2. Hopf fibration isometry CP^1 -> S^2(1/2): d_FS = 1/2 arccos(r_psi . r_phi)
    let r1 = bloch(psi);
    let r2 = bloch(phi);
    let dot = (r1[0] * r2[0] + r1[1] * r2[1] + r1[2] * r2[2]).clamp(-1.0, 1.0);
    let hopf_err = (d0 - 0.5 * dot.acos()).abs();

    // 3. Bargmann 3-point geometric phase invariant on right-angled octant triangle
    // |0>, |+x> = (|0>+|1>)/sqrt(2), |+y> = (|0>+i|1>)/sqrt(2)
    // Solid angle Omega = pi/2 => arg(Delta_3) = -Omega/2 = -pi/4
    let inv_s2 = 1.0 / 2.0_f64.sqrt();
    let e0 = [C::new(1.0, 0.0), C::new(0.0, 0.0)];
    let px = [C::new(inv_s2, 0.0), C::new(inv_s2, 0.0)];
    let py = [C::new(inv_s2, 0.0), C::new(0.0, inv_s2)];
    let delta3 = inner(e0, px).mul(inner(px, py)).mul(inner(py, e0));
    let bargmann_phase_err = (delta3.arg() - (PI / 4.0)).abs();
    let bargmann_mod_err = (delta3.abs() - (d_fs(e0, px).cos() * d_fs(px, py).cos() * d_fs(py, e0).cos())).abs();

    // 4. Wirtinger volume of CP^1: int_0^{pi/2} 2*pi * sin(r)*cos(r) dr = pi
    // Simpson quadrature on [0, pi/2]
    let m = 2000usize;
    let h = (PI / 2.0) / (m as f64);
    let mut vol = 0.0;
    for k in 0..=m {
        let r = (k as f64) * h;
        let w = if k == 0 || k == m { 1.0 } else if k % 2 == 1 { 4.0 } else { 2.0 };
        vol += w * (2.0 * PI * r.sin() * r.cos());
    }
    vol *= h / 3.0;
    let vol_err = (vol - PI).abs();

    // 5. Honest Failure Walls:
    // (a) Non-projective Hilbert chordal distance fails phase gauge invariance: ||psi - (-psi)|| = 2 while d_FS = 0
    let neg_psi = [C::new(-psi[0].re, -psi[0].im), C::new(-psi[1].re, -psi[1].im)];
    let wall_fs_same_ray = d_fs(psi, neg_psi);
    let diff = [
        C::new(psi[0].re - neg_psi[0].re, psi[0].im - neg_psi[0].im),
        C::new(psi[1].re - neg_psi[1].re, psi[1].im - neg_psi[1].im),
    ];
    let wall_chordal_gauge_viol = norm(diff);

    // (b) Non-unitary SL(2,C) boost D = diag(e^eta, e^{-eta}) at eta = 1.5 breaks Fubini-Study isometry
    let eta = 1.5_f64;
    let boost = |v: [C; 2]| -> [C; 2] {
        let ep = eta.exp();
        let em = (-eta).exp();
        normalize([C::new(v[0].re * ep, v[0].im * ep), C::new(v[1].re * em, v[1].im * em)])
    };
    let d_orth = d_fs(e0, px); // pi/4 = 0.785398
    let d_boost = d_fs(boost(e0), boost(px));
    let wall_sl2c_distort = (d_boost - d_orth).abs();

    println!(
        "FUBINI_STUDY_ORACLE: d0={:.10} gauge_err={:.3e} u_err={:.3e} hopf_err={:.3e} barg_ph_err={:.3e} barg_mod_err={:.3e} vol_err={:.3e} wall_fs_ray={:.3e} wall_chord={:.6} wall_sl2c={:.6}",
        d0, gauge_err, u_err, hopf_err, bargmann_phase_err, bargmann_mod_err, vol_err, wall_fs_same_ray, wall_chordal_gauge_viol, wall_sl2c_distort
    );

    assert!(gauge_err < 1e-14);
    assert!(u_err < 1e-14);
    assert!(hopf_err < 1e-14);
    assert!(bargmann_phase_err < 1e-14);
    assert!(bargmann_mod_err < 1e-14);
    assert!(vol_err < 1e-12);
    assert!(wall_fs_same_ray < 1e-7);
    assert!((wall_chordal_gauge_viol - 2.0).abs() < 1e-14);
    assert!(wall_sl2c_distort > 0.70);
    println!("FUBINI_STUDY_PROJECTIVE_GEOM_ORACLE_PASS");
}
