// Pure-Rust exact numerical oracle for Cavalieri-Archimedes Slice Principle,
// Steinmetz Bicylinder Volume, and Sheared Surface-Area Cavalieri Fallacy Wall.
// Zero external crates, compiled with rustc -O.

use std::f64::consts::PI;

fn gl16() -> ([f64; 16], [f64; 16]) {
    let x = [
        -0.9894009349916499, -0.9445750230732326, -0.8656312023878318, -0.7554044083550030,
        -0.6178762444026438, -0.4580167776572274, -0.2816035507792589, -0.0950125098376374,
         0.0950125098376374,  0.2816035507792589,  0.4580167776572274,  0.6178762444026438,
         0.7554044083550030,  0.8656312023878318,  0.9445750230732326,  0.9894009349916499,
    ];
    let w = [
        0.0271524594117541, 0.0622535239386479, 0.0951585116824928, 0.1246289712555339,
        0.1495959888165767, 0.1691565193950025, 0.1826034150449236, 0.1894506104550685,
        0.1894506104550685, 0.1826034150449236, 0.1691565193950025, 0.1495959888165767,
        0.1246289712555339, 0.0951585116824928, 0.0622535239386479, 0.0271524594117541,
    ];
    (x, w)
}

fn integrate<F: Fn(f64) -> f64>(f: F, a: f64, b: f64, panels: usize) -> f64 {
    let (gx, gw) = gl16();
    let h = (b - a) / (panels as f64);
    let mut sum = 0.0;
    for p in 0..panels {
        let mid = a + ((p as f64) + 0.5) * h;
        let half = 0.5 * h;
        for i in 0..16 { sum += gw[i] * f(mid + half * gx[i]); }
    }
    sum * (0.5 * h)
}

fn main() {
    let r = 3.0_f64;

    // 1. Archimedes Cylinder-Hemisphere-Cone exact slice identity on z in [0, R]:
    //    A_hemi(z) + A_cone(z) = pi*(R^2 - z^2) + pi*z^2 === pi*R^2 = A_cyl(z)!
    let mut slice_max_err: f64 = 0.0;
    for k in 0..=100 {
        let z = r * (k as f64) / 100.0;
        let a_hemi = PI * (r * r - z * z);
        let a_cone = PI * z * z;
        let a_cyl = PI * r * r;
        slice_max_err = slice_max_err.max((a_hemi + a_cone - a_cyl).abs());
    }
    let v_hemi = integrate(|z| PI * (r * r - z * z), 0.0, r, 8);
    let v_cone = integrate(|z| PI * z * z, 0.0, r, 8);
    let v_cyl = PI * r * r * r;
    let archimedes_vol_err = (v_hemi + v_cone - v_cyl).abs();
    let sphere_ratio_err = (2.0 * v_hemi / (2.0 * v_cyl) - 2.0 / 3.0).abs();

    // 2. Exact Steinmetz Bicylinder (intersection of two perpendicular unit cylinders):
    //    At height z in [-1, 1], slice is a square of area 4*(1 - z^2) => V = int_{-1}^1 4*(1-z^2) dz = 16/3!
    let v_steinmetz = integrate(|z| 4.0 * (1.0 - z * z), -1.0, 1.0, 8);
    let steinmetz_err = (v_steinmetz - 16.0 / 3.0).abs();

    // 3. HONEST FAILURE WALL: Cavalieri Surface-Area Fallacy under horizontal shear (x, y, z) -> (x + s*z, y, z)!
    //    Consider unit cube [0, 1]^3 sheared by s = 3 along x (z in [0, 1]):
    //    - Every horizontal slice z=const is an identical 1x1 square (Area = 1), so Volume === 1.0 (invariant!).
    //    - Yet the two sheared yz-faces stretch from area 1 to sqrt(1 + 3^2) = sqrt(10) = 3.162277660 each!
    //    Total lateral surface area jumps from 4.0 to 2 + 2*sqrt(10) = 8.324555320 (2.0811x larger!),
    //    proving equal cross-sections guarantee equal VOLUME but strictly FAIL for SURFACE AREA!
    let shear_s = 3.0_f64;
    let vol_unsheared = 1.0_f64;
    let vol_sheared = integrate(|_z| 1.0, 0.0, 1.0, 4);
    let lateral_unsheared = 4.0_f64;
    let lateral_sheared = 2.0 + 2.0 * (1.0 + shear_s * shear_s).sqrt();
    let wall_area_ratio = lateral_sheared / lateral_unsheared;

    println!("=== CAVALIERI-ARCHIMEDES SLICE & SHEARED-AREA FALLACY WALL ORACLE ===");
    println!("Archimedes(R=3): slice_max_err = {:.3e}, vol_err = {:.3e}, 2/3 ratio_err = {:.3e}",
             slice_max_err, archimedes_vol_err, sphere_ratio_err);
    println!("Steinmetz bicylinder: V = {:.15} (exact 16/3, err = {:.3e})", v_steinmetz, steinmetz_err);
    println!("wall_shear(s=3): Vol={:.1}->{:.1} (invariant), LateralArea={:.1}->{:.9} ({:.4}x jump!)",
             vol_unsheared, vol_sheared, lateral_unsheared, lateral_sheared, wall_area_ratio);

    assert!(slice_max_err < 1.0e-13);
    assert!(archimedes_vol_err < 1.0e-13);
    assert!(sphere_ratio_err < 1.0e-14);
    assert!(steinmetz_err < 1.0e-14);
    assert!((vol_sheared - 1.0).abs() < 1.0e-14);
    assert!(wall_area_ratio > 2.08, "Sheared lateral surface area must exceed 2.08x despite equal slices");
    println!("ALL CAVALIERI-ARCHIMEDES & SHEARED-AREA WALL CHECKS PASSED");
}
