// Pure-Rust exact numerical oracle for Wave-18 Batch 1 Suite 2:
// Integral Geometry — Crofton Perimeter, Barbier Constant-Width Theorem & Blaschke-Lebesgue
// Zero external crates; deterministic IEEE-754 f64 arithmetic.

use std::f64::consts::PI;

fn poly_perimeter(pts: &[(f64, f64)]) -> f64 {
    let n = pts.len();
    let mut p = 0.0_f64;
    for i in 0..n {
        let (x0, y0) = pts[i];
        let (x1, y1) = pts[(i + 1) % n];
        p += ((x1 - x0).powi(2) + (y1 - y0).powi(2)).sqrt();
    }
    p
}

fn cauchy_crofton_support_perimeter(pts: &[(f64, f64)], n_angles: usize) -> f64 {
    // Cauchy formula: Perim(conv(K)) = (1/2) * int_0^{2pi} w(theta) dtheta
    // where w(theta) = max_x (x.u) - min_x (x.u) = 2 * h(theta) averaged.
    let dtheta = 2.0 * PI / (n_angles as f64);
    let mut sum_w = 0.0_f64;
    for k in 0..n_angles {
        let th = (k as f64) * dtheta;
        let ux = th.cos();
        let uy = th.sin();
        let mut mn = f64::INFINITY;
        let mut mx = f64::NEG_INFINITY;
        for &(x, y) in pts {
            let proj = x * ux + y * uy;
            if proj < mn { mn = proj; }
            if proj > mx { mx = proj; }
        }
        sum_w += mx - mn;
    }
    0.5 * sum_w * dtheta
}

fn main() {
    // 1. Reuleaux triangle of constant width w = 1
    // Vertices of equilateral triangle of side 1:
    // V0 = (0, 0), V1 = (1, 0), V2 = (1/2, sqrt(3)/2)
    // Boundary consists of three 60-degree circular arcs of radius 1 centered at V0, V1, V2.
    let verts = [
        (0.0_f64, 0.0_f64),
        (1.0_f64, 0.0_f64),
        (0.5_f64, 3.0_f64.sqrt() / 2.0),
    ];
    let arc_angles = [
        (0.0_f64, PI / 3.0),             // centered at V0, sweeps V1 -> V2
        (2.0 * PI / 3.0, PI),            // centered at V1, sweeps V2 -> V0
        (4.0 * PI / 3.0, 5.0 * PI / 3.0),// centered at V2, sweeps V0 -> V1
    ];
    let n_per_arc = 2000_usize;
    let mut reuleaux_pts = Vec::with_capacity(3 * n_per_arc);
    for a in 0..3 {
        let (cx, cy) = verts[a];
        let (t0, t1) = arc_angles[a];
        for k in 0..n_per_arc {
            let t = t0 + (t1 - t0) * (k as f64) / (n_per_arc as f64);
            reuleaux_pts.push((cx + t.cos(), cy + t.sin()));
        }
    }

    // Verify constant width w(theta) == 1 across 360 directions
    let mut max_width_dev = 0.0_f64;
    for k in 0..360 {
        let th = (k as f64) * 2.0 * PI / 360.0;
        let (ux, uy) = (th.cos(), th.sin());
        let mut mn = f64::INFINITY;
        let mut mx = f64::NEG_INFINITY;
        for &(x, y) in &reuleaux_pts {
            let proj = x * ux + y * uy;
            if proj < mn { mn = proj; }
            if proj > mx { mx = proj; }
        }
        let dev = ((mx - mn) - 1.0).abs();
        if dev > max_width_dev { max_width_dev = dev; }
    }

    // Barbier's Theorem: Perim(Reuleaux) = pi * w = pi
    let reuleaux_perim = poly_perimeter(&reuleaux_pts);
    let reuleaux_crofton = cauchy_crofton_support_perimeter(&reuleaux_pts, 4096);
    let barbier_err = (reuleaux_perim - PI).abs();
    let crofton_reuleaux_err = (reuleaux_crofton - PI).abs();

    // Blaschke-Lebesgue Theorem: Reuleaux area = (pi - sqrt(3))/2 < pi/4 = disk area
    let mut area2 = 0.0_f64;
    let m = reuleaux_pts.len();
    for i in 0..m {
        let (x0, y0) = reuleaux_pts[i];
        let (x1, y1) = reuleaux_pts[(i + 1) % m];
        area2 += x0 * y1 - x1 * y0;
    }
    let reuleaux_area = 0.5 * area2.abs();
    let exact_reuleaux_area = (PI - 3.0_f64.sqrt()) / 2.0;
    let disk_area = PI / 4.0;
    let area_err = (reuleaux_area - exact_reuleaux_area).abs();
    let blaschke_gap = disk_area - exact_reuleaux_area;

    // 2. Convex regular hexagon of side 1: exact perimeter = 6
    let mut hex_pts = Vec::new();
    for k in 0..6 {
        let th = (k as f64) * PI / 3.0;
        hex_pts.push((th.cos(), th.sin()));
    }
    let hex_crofton = cauchy_crofton_support_perimeter(&hex_pts, 8192);
    let hex_crofton_err = (hex_crofton - 6.0).abs();

    // 3. Honest Failure Wall: Non-convex Greek cross (12 vertices, all sides length 1)
    // True perimeter = 12, convex hull is octagon with 4 sides of length 1 + 4 diagonals sqrt(2)
    // Convex hull perimeter = 4 + 4*sqrt(2) = 9.65685424949238
    let cross_pts = vec![
        (1.0, 0.0), (2.0, 0.0), (2.0, 1.0), (3.0, 1.0),
        (3.0, 2.0), (2.0, 2.0), (2.0, 3.0), (1.0, 3.0),
        (1.0, 2.0), (0.0, 2.0), (0.0, 1.0), (1.0, 1.0),
    ];
    let cross_true_perim = poly_perimeter(&cross_pts);
    let cross_support_crofton = cauchy_crofton_support_perimeter(&cross_pts, 8192);
    let exact_hull_perim = 4.0 + 4.0 * 2.0_f64.sqrt();
    let cross_hull_err = (cross_support_crofton - exact_hull_perim).abs();
    let nonconvex_underestimation = cross_true_perim - cross_support_crofton;

    println!("reuleaux_max_width_dev    = {:.3e}", max_width_dev);
    println!("reuleaux_perim            = {:.12} (barbier_err = {:.3e})", reuleaux_perim, barbier_err);
    println!("reuleaux_crofton          = {:.12} (err = {:.3e})", reuleaux_crofton, crofton_reuleaux_err);
    println!("reuleaux_area             = {:.12} (err = {:.3e})", reuleaux_area, area_err);
    println!("disk_area_minus_reuleaux  = {:.12}", blaschke_gap);
    println!("hex_crofton_perim         = {:.12} (err = {:.3e})", hex_crofton, hex_crofton_err);
    println!("wall_cross_true_perim     = {:.12}", cross_true_perim);
    println!("wall_cross_crofton_hull   = {:.12} (hull_err = {:.3e})", cross_support_crofton, cross_hull_err);
    println!("wall_nonconvex_deficit    = {:.12}", nonconvex_underestimation);

    assert!(max_width_dev < 1e-6, "Reuleaux width deviation too high");
    assert!(barbier_err < 1e-6, "Barbier perimeter theorem failed");
    assert!(crofton_reuleaux_err < 1e-6, "Crofton Reuleaux failed");
    assert!(area_err < 1e-6, "Reuleaux area mismatch");
    assert!(blaschke_gap > 0.08, "Blaschke-Lebesgue gap should exceed 0.08");
    assert!(hex_crofton_err < 1e-6, "Hexagon Crofton perimeter failed");
    assert!(cross_hull_err < 1e-6, "Cross convex hull mismatch");
    assert!(nonconvex_underestimation > 2.34, "Wall: nonconvex support deficit should exceed 2.34");
    println!("PASS: buffon_barbier_crofton_oracle");
}
