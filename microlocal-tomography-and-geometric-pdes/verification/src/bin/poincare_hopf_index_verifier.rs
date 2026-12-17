use std::f64::consts::PI;

fn winding_index<F>(cx: f64, cy: f64, r: f64, f: F) -> i32
where
    F: Fn(f64, f64) -> (f64, f64),
{
    let m = 2048usize;
    let mut total_dtheta = 0.0_f64;
    let (mut px, mut py) = f(cx + r, cy);
    let mut prev_ang = py.atan2(px);
    for k in 1..=m {
        let t = 2.0 * PI * (k as f64) / (m as f64);
        let (vx, vy) = f(cx + r * t.cos(), cy + r * t.sin());
        let ang = vy.atan2(vx);
        let mut d = ang - prev_ang;
        while d > PI { d -= 2.0 * PI; }
        while d < -PI { d += 2.0 * PI; }
        total_dtheta += d;
        prev_ang = ang;
        px = vx;
        py = vy;
    }
    let _ = (px, py);
    (total_dtheta / (2.0 * PI)).round() as i32
}

fn main() {
    // 1. Poincare-Hopf on S^2 (chi = 2):
    // (a) Dipole height gradient: South Pole source (x, y) -> ind = +1; North Pole sink (-x, -y) -> ind = +1
    let ind_source = winding_index(0.0, 0.0, 0.1, |x, y| (x, y));
    let ind_sink = winding_index(0.0, 0.0, 0.1, |x, y| (-x, -y));
    let chi_s2_dipole = ind_source + ind_sink;

    // (b) Quadrupole field on S^2: 2 sources (+1), 2 sinks (+1), 2 saddles (-1)
    let ind_saddle = winding_index(0.0, 0.0, 0.1, |x, y| (x, -y));
    let chi_s2_quad = 2 * ind_source + 2 * ind_sink + 2 * ind_saddle;

    // (c) Degenerate dipole vortex (z -> z^2 in stereographic chart: single zero of index +2!)
    let ind_double = winding_index(0.0, 0.0, 0.1, |x, y| (x * x - y * y, 2.0 * x * y));

    // 2. Poincare-Hopf on T^2 (chi = 0): 1 min (+1), 2 saddles (-1), 1 max (+1)
    let chi_t2 = ind_source + 2 * ind_saddle + ind_sink;

    // 3. Honest Failure Wall (Hairy Ball Obstruction on S^2):
    // Continuous tangential projection V(x) = e_z - (e_z . x) x on unit sphere S^2:
    // ||V(theta, phi)|| = sin(theta) vanishes identically at North (theta=0) & South (theta=pi) poles!
    let mut min_pole_norm = f64::INFINITY;
    let mut max_eq_norm = 0.0_f64;
    for k in 0..=100 {
        let th = PI * (k as f64) / 100.0;
        let x = th.sin();
        let z = th.cos();
        // V = (0,0,1) - z * (x, 0, z) = (-x*z, 0, 1 - z^2)
        let vn = (-x * z).hypot(1.0 - z * z);
        if vn < min_pole_norm { min_pole_norm = vn; }
        if vn > max_eq_norm { max_eq_norm = vn; }
    }

    println!(
        "POINCARE_HOPF_ORACLE: src={} sink={} sad={} dbl={} chi_s2_dip={} chi_s2_quad={} chi_t2={} wall_pole_norm={:.3e} eq_norm={:.4}",
        ind_source, ind_sink, ind_saddle, ind_double, chi_s2_dipole, chi_s2_quad, chi_t2, min_pole_norm, max_eq_norm
    );

    assert_eq!(ind_source, 1);
    assert_eq!(ind_sink, 1);
    assert_eq!(ind_saddle, -1);
    assert_eq!(ind_double, 2);
    assert_eq!(chi_s2_dipole, 2);
    assert_eq!(chi_s2_quad, 2);
    assert_eq!(chi_t2, 0);
    assert!(min_pole_norm < 1e-15);
    assert!((max_eq_norm - 1.0).abs() < 1e-15);
    println!("POINCARE_HOPF_INDEX_ORACLE_PASS");
}
