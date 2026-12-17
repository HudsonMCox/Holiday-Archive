// Pure-Rust exact numerical oracle for Davis-Kahan sin(Theta) Eigenspace Perturbation Theorem,
// Exact 2x2 Analytic Bound Saturation, and Vanishing Spectral-Gap 45-Degree Rotation Wall.
// Zero external crates, compiled with rustc -O.

fn top_eigvec_2x2(a: f64, b: f64, d: f64) -> (f64, [f64; 2]) {
    // Symmetric 2x2 matrix [[a, b], [b, d]]
    let tr = a + d;
    let diff = a - d;
    let disc = (diff * diff + 4.0 * b * b).sqrt();
    let lam1 = 0.5 * (tr + disc);
    let (vx, vy) = if b.abs() < 1e-15 {
        if a >= d { (1.0, 0.0) } else { (0.0, 1.0) }
    } else {
        let u = 0.5 * (diff + disc);
        let norm = (u * u + b * b).sqrt();
        (u / norm, b / norm)
    };
    (lam1, [vx, vy])
}

fn sin_theta(u: [f64; 2], v: [f64; 2]) -> f64 {
    (u[0] * v[1] - u[1] * v[0]).abs()
}

fn main() {
    // 1. Well-separated symmetric matrix A = diag(5, 1) (spectral gap delta = 4.0)
    //    Perturbation E(eps) = [[0, eps], [eps, 0]] with operator norm ||E||_2 = |eps|.
    //    Davis-Kahan Theorem: sin(theta(v1, v1_tilde)) <= ||E||_2 / delta_tilde <= ||E||_2 / delta!
    //    Exact angle: tan(2*theta) = 2*eps / delta => sin(theta) = eps / delta + O(eps^3).
    let v0 = [1.0_f64, 0.0];
    let delta = 4.0_f64;
    let eps_list = [1.0e-4_f64, 1.0e-3, 1.0e-2, 0.1, 0.4];
    let mut dk_viols = 0usize;
    let mut max_tightness = 0.0_f64;
    let mut st_001 = 0.0_f64;
    for &eps in &eps_list {
        let (_, v_pert) = top_eigvec_2x2(5.0, eps, 1.0);
        let st = sin_theta(v0, v_pert);
        let bound = eps / delta;
        if st > bound + 1e-15 { dk_viols += 1; }
        let ratio = st / bound;
        if ratio > max_tightness { max_tightness = ratio; }
        if (eps - 1.0e-2).abs() < 1e-12 { st_001 = st; }
    }

    // 2. Exact Weyl eigenvalue stability bound: |lam1_tilde - lam1| <= ||E||_2
    let (lam_01, _) = top_eigvec_2x2(5.0, 0.1, 1.0);
    let weyl_shift = (lam_01 - 5.0).abs(); // exact sqrt(4 + 0.01) - 2 = 0.00249844 <= 0.1!

    // 3. Exact orthogonal invariance of sin(theta) under 2D rotation by phi = 0.7 rad
    let phi = 0.7_f64;
    let (c, s) = (phi.cos(), phi.sin());
    let rot = |v: [f64; 2]| [c * v[0] - s * v[1], s * v[0] + c * v[1]];
    let (_, v_01) = top_eigvec_2x2(5.0, 0.1, 1.0);
    let rot_err = (sin_theta(rot(v0), rot(v_01)) - sin_theta(v0, v_01)).abs();

    // 4. HONEST FAILURE WALL: Degenerate / vanishing spectral gap (A = diag(5, 5), delta = 0)!
    //    Tiny perturbation ||E||_2 = 1e-4 rotates top eigenvector by EXACTLY 45 degrees:
    //    sin(theta) = 1/sqrt(2) = 0.707106781 (7,071.07x amplification of ||E||_2!)
    let eps_tiny = 1.0e-4_f64;
    let (_, v_deg) = top_eigvec_2x2(5.0, eps_tiny, 5.0);
    let wall_deg_sin = sin_theta(v0, v_deg);
    let wall_deg_err = (wall_deg_sin - (0.5_f64).sqrt()).abs();
    let wall_amp = wall_deg_sin / eps_tiny;

    println!("=== DAVIS-KAHAN SIN(THETA) PERTURBATION & DEGENERATE-GAP WALL ORACLE ===");
    println!("Gapped A=diag(5,1) (delta=4): viols={}/5, sin_th(eps=0.01)={:.9} <= 0.0025, max_tightness={:.9}",
             dk_viols, st_001, max_tightness);
    println!("Weyl shift(eps=0.1)={:.9} <= 0.1; SO(2) rot_invariance_err={:.3e}", weyl_shift, rot_err);
    println!("wall_degenerate_gap(delta=0, eps=1e-4): sin_theta={:.9} (exact 1/sqrt(2), err={:.3e}), amp={:.2}x",
             wall_deg_sin, wall_deg_err, wall_amp);

    assert_eq!(dk_viols, 0);
    assert!(max_tightness > 0.999999 && max_tightness <= 1.0 + 1e-12);
    assert!(weyl_shift < 0.0025 && weyl_shift < 0.1);
    assert!(rot_err < 1.0e-14);
    assert!(wall_deg_err < 1.0e-14 && wall_amp > 7071.0);
    println!("ALL DAVIS-KAHAN SIN(THETA) & DEGENERATE-GAP WALL CHECKS PASSED");
}
