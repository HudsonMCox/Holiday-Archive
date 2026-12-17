// Pure-Rust exact numerical oracle for Fisher-Rao Riemannian Geodesic Distance,
// Sphere Isometry & Hellinger Identity, and Straight-Line Mixture Excess Length Wall.
// Zero external crates, compiled with rustc -O.

fn main() {
    // 1. Exact Fisher-Rao geodesic on the 3-simplex Delta_3:
    //    p = (9/16, 4/16, 3/16), q = (1/16, 4/16, 11/16) -> Wait pick clean exact rational sqrt!
    //    p = (0.64, 0.36, 0.00) -> use strictly positive interior distributions:
    //    p = (0.64, 0.25, 0.11), q = (0.09, 0.25, 0.66) -> even cleaner exact squares:
    //    p = (16/25, 9/25) = (0.64, 0.36), q = (9/25, 16/25) = (0.36, 0.64) on Delta_2!
    //    Then sqrt(p) = (4/5, 3/5), sqrt(q) = (3/5, 4/5)!
    //    Exact Bhattacharyya coefficient BC(p, q) = (4/5)*(3/5) + (3/5)*(4/5) = 24/25 = 0.96!
    //    Exact Hellinger distance H(p, q) = sqrt(1 - 24/25) = sqrt(1/25) = 1/5 = 0.20 EXACT!
    //    Exact Fisher-Rao distance d_FR(p, q) = 2 * arccos(24/25) = 4 * arcsin(1/5)!
    let p = [0.64_f64, 0.36];
    let q = [0.36_f64, 0.64];
    let bc = p[0].sqrt() * q[0].sqrt() + p[1].sqrt() * q[1].sqrt();
    let hellinger = (0.5 * ((p[0].sqrt() - q[0].sqrt()).powi(2) + (p[1].sqrt() - q[1].sqrt()).powi(2))).sqrt();
    let d_fr_exact = 2.0 * bc.acos();
    let hell_id_err = (hellinger - (2.0_f64).sqrt() * (0.25 * d_fr_exact).sin()).abs();
    let bc_err = (bc - 0.96).abs();
    let hell_exact_err = (hellinger - 0.2).abs();

    // 2. Verify exact constant-speed spherical geodesic curve on Delta_2:
    //    theta = arccos(BC), u(t) = (sin((1-t)*theta)*sqrt(p) + sin(t*theta)*sqrt(q)) / sin(theta), gamma(t) = u(t)^2.
    //    Integrate Fisher-Rao Riemannian arc length L = int_0^1 sqrt(sum_i (gamma_i'(t))^2 / gamma_i(t)) dt!
    let theta = bc.acos();
    let n_seg = 2000usize;
    let dt = 1.0 / (n_seg as f64);
    let mut geo_len = 0.0_f64;
    let mut speed_max_dev: f64 = 0.0;
    let gamma_geod = |t: f64| -> [f64; 2] {
        let c1 = ((1.0 - t) * theta).sin() / theta.sin();
        let c2 = (t * theta).sin() / theta.sin();
        let u0 = c1 * p[0].sqrt() + c2 * q[0].sqrt();
        let u1 = c1 * p[1].sqrt() + c2 * q[1].sqrt();
        [u0 * u0, u1 * u1]
    };
    for i in 0..n_seg {
        let tm = ((i as f64) + 0.5) * dt;
        let h = 1.0e-7_f64;
        let gm = gamma_geod(tm);
        let gp = gamma_geod(tm + h);
        let gn = gamma_geod(tm - h);
        let d0 = (gp[0] - gn[0]) / (2.0 * h);
        let d1 = (gp[1] - gn[1]) / (2.0 * h);
        let speed = (d0 * d0 / gm[0] + d1 * d1 / gm[1]).sqrt();
        geo_len += speed * dt;
        speed_max_dev = speed_max_dev.max((speed - d_fr_exact).abs());
    }
    let geo_len_err = (geo_len - d_fr_exact).abs();

    // 3. HONEST FAILURE WALL: Straight-line Euclidean mixture path on 3-simplex Delta_3
    //    is strictly LONGER than the true Fisher-Rao Riemannian geodesic!
    //    Take p3 = (0.98, 0.01, 0.01), q3 = (0.01, 0.98, 0.01) in Delta_3:
    //    Exact BC(p3, q3) = 2*sqrt(0.0098) + 0.01 = 0.207989899, d_FR = 2*arccos(BC) = 2.722455
    //    Linear mixture m(t) = (1-t)*p3 + t*q3 has Fisher-Rao arc length strictly GREATER than d_FR!
    let p3 = [0.60_f64, 0.39, 0.01];
    let q3 = [0.01_f64, 0.39, 0.60];
    let bc3 = p3[0].sqrt() * q3[0].sqrt() + p3[1].sqrt() * q3[1].sqrt() + p3[2].sqrt() * q3[2].sqrt();
    let d_fr_3 = 2.0 * bc3.acos();
    let mut mix_len = 0.0_f64;
    let d_vec = [q3[0] - p3[0], q3[1] - p3[1], q3[2] - p3[2]];
    for i in 0..n_seg {
        let tm = ((i as f64) + 0.5) * dt;
        let m = [p3[0] + tm * d_vec[0], p3[1] + tm * d_vec[1], p3[2] + tm * d_vec[2]];
        let speed = (d_vec[0] * d_vec[0] / m[0] + d_vec[1] * d_vec[1] / m[1] + d_vec[2] * d_vec[2] / m[2]).sqrt();
        mix_len += speed * dt;
    }
    let wall_mixture_excess = mix_len - d_fr_3;
    let wall_euclid_dist = (d_vec[0] * d_vec[0] + d_vec[1] * d_vec[1] + d_vec[2] * d_vec[2]).sqrt();
    let wall_euclid_gap = (d_fr_3 - wall_euclid_dist).abs();

    println!("=== FISHER-RAO GEODESIC, HELLINGER ISOMETRY & MIXTURE EXCESS WALL ORACLE ===");
    println!("Delta_2 (16/25,9/25)<->(9/25,16/25): BC={:.12} (err={:.3e}), H={:.12} (err={:.3e}), H=sqrt(2)*sin(d/4) err={:.3e}",
             bc, bc_err, hellinger, hell_exact_err, hell_id_err);
    println!("geodesic_arc_len={:.12} vs exact_d_FR={:.12} (err={:.3e}), speed_const_dev={:.3e}",
             geo_len, d_fr_exact, geo_len_err, speed_max_dev);
    println!("wall_Delta_3: true_d_FR={:.9}, linear_mixture_len={:.9}, excess={:.9}, naive_Euclid={:.9} (gap={:.9})",
             d_fr_3, mix_len, wall_mixture_excess, wall_euclid_dist, wall_euclid_gap);

    assert!(bc_err < 1.0e-14);
    assert!(hell_exact_err < 1.0e-14);
    assert!(hell_id_err < 1.0e-14);
    assert!(geo_len_err < 1.0e-9);
    assert!(speed_max_dev < 1.0e-8);
    assert!(wall_mixture_excess > 0.04, "Linear mixture in Delta_3 must be strictly longer than Fisher-Rao geodesic");
    assert!(wall_euclid_gap > 0.9, "Naive Euclidean distance must miss Fisher-Rao metric by >0.9");
    println!("ALL FISHER-RAO GEODESIC & MIXTURE EXCESS WALL CHECKS PASSED");
}
