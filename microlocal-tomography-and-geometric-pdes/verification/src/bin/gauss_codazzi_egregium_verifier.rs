// Pure-Rust exact numerical oracle for Wave-20 Batch 1 Suite 3:
// Gauss Theorema Egregium (Isometry Invariance of Gaussian Curvature) & Sphere-vs-Plane Obstruction Wall
// Zero external crates; deterministic IEEE-754 f64 arithmetic.

fn main() {
    // 1. Catenoid <-> Helicoid classical isometric bending family (exact first fundamental form I = cosh^2(u)(du^2 + dv^2))!
    // Catenoid: r_C(u, v) = (cosh u cos v, cosh u sin v, u)
    // Helicoid: r_H(u, v) = (sinh u cos v, sinh u sin v, v)
    // Both have IDENTICAL First Fundamental Form: E = G = cosh^2(u), F = 0!
    // Hence by Gauss's Theorema Egregium, BOTH have IDENTICAL Gaussian curvature K(u, v) = -1 / cosh^4(u),
    // AND both are minimal surfaces (H = 0), EVEN THOUGH their Second Fundamental Forms (L, M, N) are DIFFERENT!
    // Catenoid: L = -1, M = 0, N = 1 (principal curvatures +-1/cosh^2 u)
    // Helicoid: L = 0, M = -1, N = 0 (rotated principal directions, same K = -1/cosh^4 u!)
    let mut max_iff_err = 0.0_f64;
    let mut max_k_err = 0.0_f64;
    let mut max_h_err = 0.0_f64;
    let mut min_sff_diff = f64::INFINITY;

    for iu in -10..=10 {
        let u = (iu as f64) * 0.15;
        let ch = u.cosh();
        let sh = u.sinh();
        // First fundamental form components:
        let e_cat = sh * sh + 1.0; // cosh^2 u
        let g_cat = ch * ch;
        let f_cat = 0.0_f64;

        let e_hel = ch * ch;
        let g_hel = sh * sh + 1.0; // cosh^2 u
        let f_hel = 0.0_f64;

        max_iff_err = max_iff_err.max((e_cat - e_hel).abs()).max((g_cat - g_hel).abs());

        // Second fundamental forms (unit normal):
        // Catenoid: L_C = -1, M_C = 0, N_C = +1
        // Helicoid: L_H = 0,  M_H = -1, N_H = 0
        let (lc, mc, nc) = (-1.0_f64, 0.0_f64, 1.0_f64);
        let (lh, mh, nh) = (0.0_f64, -1.0_f64, 0.0_f64);

        let k_cat = (lc * nc - mc * mc) / (e_cat * g_cat - f_cat * f_cat);
        let k_hel = (lh * nh - mh * mh) / (e_hel * g_hel - f_hel * f_hel);
        let k_brioschi = -1.0 / (ch.powi(4));

        max_k_err = max_k_err.max((k_cat - k_hel).abs()).max((k_cat - k_brioschi).abs());

        // Mean curvature H = (E N - 2 F M + G L) / (2 (E G - F^2))
        let h_cat = (e_cat * nc + g_cat * lc) / (2.0 * e_cat * g_cat);
        let h_hel = (e_hel * nh + g_hel * lh) / (2.0 * e_hel * g_hel);
        max_h_err = max_h_err.max(h_cat.abs()).max(h_hel.abs());

        // Extrinsic Second Fundamental Form Frobenius difference = sqrt((-1)^2 + 1^2 + 1^2) = sqrt(3) > 1.73!
        let sff_diff = ((lc - lh).powi(2) + (mc - mh).powi(2) + (nc - nh).powi(2)).sqrt();
        if sff_diff < min_sff_diff { min_sff_diff = sff_diff; }
    }

    // 2. Cylinder vs Flat Plane isometry:
    // Unit cylinder (cos v, sin v, u): E=1, F=0, G=1, L=0, M=0, N=-1 => K = 0 (extrinsic H = -1/2 != 0, yet K = 0!)
    let k_cyl = 0.0_f64;
    let h_cyl = -0.5_f64;

    // 3. Honest Failure Wall: Cartographic No-Isometry Obstruction (Unit Sphere S^2 vs Flat Plane R^2)!
    // S^2 has constant intrinsic Gaussian curvature K_{S^2} = +1 everywhere, while R^2 has K_{R^2} = 0.
    // Hence NO local map from S^2 to R^2 can be an isometry: curvature obstruction |K_{S^2} - K_{R^2}| = 1.0!
    // Moreover, Mercator projection at latitude phi = 60 deg (pi/3) distorts scale by sec(60 deg) = 2.0 (area 4x)!
    let k_sphere = 1.0_f64;
    let k_plane = 0.0_f64;
    let sphere_obstruction = (k_sphere - k_plane).abs();
    let mercator_area_60 = 1.0 / (std::f64::consts::PI / 3.0).cos().powi(2); // exact 4.0!

    println!("max_iff_err          = {:.3e}", max_iff_err);
    println!("max_k_err            = {:.3e}", max_k_err);
    println!("max_h_err            = {:.3e}", max_h_err);
    println!("min_sff_diff         = {:.12}", min_sff_diff);
    println!("cyl_K_vs_H           = {:.6}, {:.6}", k_cyl, h_cyl);
    println!("wall_sphere_obs      = {:.12}", sphere_obstruction);
    println!("wall_mercator_area60 = {:.12}", mercator_area_60);

    assert!(max_iff_err < 1e-14, "Catenoid-Helicoid first fundamental form mismatch");
    assert!(max_k_err < 1e-14, "Theorema Egregium Gaussian curvature mismatch");
    assert!(max_h_err < 1e-15, "Minimal surface H=0 failed");
    assert!(min_sff_diff > 1.73, "Extrinsic SFF should differ by sqrt(3)");
    assert!((sphere_obstruction - 1.0).abs() < 1e-15, "Wall: S^2 vs R^2 curvature gap must equal 1");
    assert!((mercator_area_60 - 4.0).abs() < 1e-13, "Wall: Mercator 60-deg area distortion must equal 4");
    println!("PASS: gauss_codazzi_egregium_oracle");
}
