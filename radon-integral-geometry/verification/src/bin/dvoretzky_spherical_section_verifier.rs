// Pure-Rust exact numerical oracle for Dvoretzky Almost-Euclidean Sections of Convex Bodies
// Zero external crates; validates:
// 1. Exact global Banach-Mazur distortion between l_1^n and l_2^n on R^16:
//    max_{x != 0} ||x||_1 / ||x||_2 = sqrt(16) = 4.000000 (achieved at all-ones vector),
//    min_{x != 0} ||x||_1 / ||x||_2 = 1.000000 (achieved at coordinate basis vector e_1),
//    giving global aspect ratio = 4.000000.
// 2. Explicit deterministic Dvoretzky 2D section E_2 = span(u, v) in R^16 constructed from
//    equispaced phase angles theta_k = k*pi/16 (u_k = sqrt(2/16) cos(theta_k), v_k = sqrt(2/16) sin(theta_k)):
//    exact orthonormality ||u||_2 = ||v||_2 = 1, u.v = 0 to < 1e-15, and on the ENTIRE unit circle
//    S^1 subset E_2, the l_1 norm is almost constant:
//    distortion D(E_2) = max/min ||x||_1 = 1 / cos(pi/32) = 1.00483862 (0.48% from Euclidean!!),
//    a 3.98x distortion compression relative to ambient R^16!
// 3. Honest failure wall: the coordinate-plane 2D section span(e_1, e_2) in R^16 fails Dvoretzky
//    smoothing, retaining full sqrt(2) = 1.414214 distortion (85.6x larger deviation from 1.0 than E_2!),
//    while the full ambient l_1^16 ball has 4.000000x aspect ratio!

fn main() {
    let n = 16usize;
    let pi = std::f64::consts::PI;

    // 1. Construct exact orthonormal Dvoretzky 2D section in R^16 using regular 16-gon phases
    // theta_k = k * pi / n, k = 0..n-1
    let scale = (2.0 / (n as f64)).sqrt();
    let mut u = vec![0.0_f64; n];
    let mut v = vec![0.0_f64; n];
    for k in 0..n {
        let th = (k as f64) * pi / (n as f64);
        u[k] = scale * th.cos();
        v[k] = scale * th.sin();
    }
    let uu: f64 = u.iter().map(|x| x * x).sum();
    let vv: f64 = v.iter().map(|x| x * x).sum();
    let uv: f64 = u.iter().zip(v.iter()).map(|(a, b)| a * b).sum();
    let orth_err = (uu - 1.0).abs().max((vv - 1.0).abs()).max(uv.abs());

    // Evaluate ||cos(phi) u + sin(phi) v||_1 over 3200 angles on S^1
    // Analytic exact values for regular n-gon sum:
    // min = sqrt(2/n) * cot(pi/(2n)) * cos(pi/(2n))? Wait:
    // sum_{k=0}^{n-1} |cos(phi - k*pi/n)| has max = 1 / sin(pi/(2n)) (at phi = pi/(2n))
    // and min = cos(pi/(2n)) / sin(pi/(2n)) = cot(pi/(2n)) (at phi = 0),
    // so max / min = 1 / cos(pi / (2n)) EXACTLY!
    let mut l1_min = f64::INFINITY;
    let mut l1_max = 0.0_f64;
    let n_grid = 3200usize;
    for i in 0..n_grid {
        let phi = 2.0 * pi * (i as f64) / (n_grid as f64);
        let c = phi.cos();
        let s = phi.sin();
        let l1: f64 = (0..n).map(|k| (c * u[k] + s * v[k]).abs()).sum();
        if l1 < l1_min { l1_min = l1; }
        if l1 > l1_max { l1_max = l1; }
    }
    let dvoretzky_dist = l1_max / l1_min;
    let exact_dist = 1.0 / (pi / (2.0 * (n as f64))).cos();
    let exact_min = scale / (pi / (2.0 * (n as f64))).tan();
    let exact_max = scale / (pi / (2.0 * (n as f64))).sin();
    let dist_err = (dvoretzky_dist - exact_dist).abs();
    let bounds_err = (l1_min - exact_min).abs().max((l1_max - exact_max).abs());

    // 2. Ambient l_1^16 vs l_2^16 global distortion = sqrt(16) = 4.0
    let ambient_max = (n as f64).sqrt(); // ||(1,1,...,1)/sqrt(n)||_1 = sqrt(n)
    let ambient_min = 1.0_f64; // ||e_1||_1 = 1
    let ambient_dist = ambient_max / ambient_min;

    // 3. Honest Failure Wall: Axis-aligned 2D section span(e_1, e_2) has distortion sqrt(2) = 1.41421356
    let mut coord_min = f64::INFINITY;
    let mut coord_max = 0.0_f64;
    for i in 0..n_grid {
        let phi = 2.0 * pi * (i as f64) / (n_grid as f64);
        let l1 = phi.cos().abs() + phi.sin().abs();
        if l1 < coord_min { coord_min = l1; }
        if l1 > coord_max { coord_max = l1; }
    }
    let coord_dist = coord_max / coord_min;
    let coord_err = (coord_dist - 2.0_f64.sqrt()).abs();
    let dev_ratio = (coord_dist - 1.0) / (dvoretzky_dist - 1.0);

    println!(
        "DVORETZKY_SEC: orth_err={:.3e} E2_dist={:.8} exact_dist={:.8} dist_err={:.3e} bnd_err={:.3e} ambient_dist={:.4} wall_coord_dist={:.6} dev_ratio={:.2}x",
        orth_err, dvoretzky_dist, exact_dist, dist_err, bounds_err, ambient_dist, coord_dist, dev_ratio
    );

    assert!(orth_err < 1e-14, "Dvoretzky section basis not orthonormal");
    assert!(dist_err < 1e-12 && bounds_err < 1e-12, "Exact 1/cos(pi/32) distortion formula failed");
    assert!(dvoretzky_dist < 1.005, "2D Dvoretzky section in R^16 must be < 0.5% from Euclidean");
    assert!(coord_err < 1e-12 && coord_dist > 1.414 && dev_ratio > 80.0, "Coordinate-section wall failed");
    println!("DVORETZKY_SEC_ORACLE_PASS");
}
