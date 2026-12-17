// Pure-Rust exact numerical oracle for Blaschke-Santalo Inequality, Mahler Volume Product,
// SL(d, R) Affine Invariance, and Un-Centered Non-Santalo Point Blowup Wall.
// Zero external crates, compiled with rustc -O.

use std::f64::consts::PI;

// Compute area of a 2D convex polygon given CCW vertices via shoelace formula
fn poly_area(verts: &[(f64, f64)]) -> f64 {
    let n = verts.len();
    let mut sum = 0.0;
    for i in 0..n {
        let (x1, y1) = verts[i];
        let (x2, y2) = verts[(i + 1) % n];
        sum += x1 * y2 - x2 * y1;
    }
    0.5 * sum.abs()
}

// Exact polar dual polygon of a 2D convex polygon containing the origin in its interior:
// Each edge (v_i -> v_{i+1}) defines a halfspace <a_i, x> <= 1; the vertices of K^circ are the vectors a_i!
fn polar_polygon(verts: &[(f64, f64)]) -> Vec<(f64, f64)> {
    let n = verts.len();
    let mut dual = Vec::with_capacity(n);
    for i in 0..n {
        let (x1, y1) = verts[i];
        let (x2, y2) = verts[(i + 1) % n];
        // Line through (x1, y1) and (x2, y2): a*x + b*y = 1
        // det = x1*y2 - x2*y1 > 0 for CCW polygon containing origin
        let det = x1 * y2 - x2 * y1;
        assert!(det > 1.0e-12, "origin must lie strictly inside CCW polygon");
        let a = (y2 - y1) / det;
        let b = (x1 - x2) / det;
        dual.push((a, b));
    }
    dual
}

fn apply_mat2(m: [[f64; 2]; 2], verts: &[(f64, f64)]) -> Vec<(f64, f64)> {
    verts.iter().map(|&(x, y)| (m[0][0] * x + m[0][1] * y, m[1][0] * x + m[1][1] * y)).collect()
}

fn main() {
    // 1. Exact 2D Blaschke-Santalo & Mahler volume benchmarks:
    //    (a) Unit square Q^2 = [-1,1]^2: Vol(Q^2) = 4, polar is L1 diamond B_1^2 with vertices (+-1,0),(0,+-1),
    //        Vol(B_1^2) = 2 => Mahler volume M(Q^2) = 4 * 2 = 8.0 (conjectural 2D symmetric minimum!).
    //    (b) Regular hexagon H_6: Vol = 3*sqrt(3)/2, polar is rotated hexagon => M(H_6) = 9.0 (8 < 9 < pi^2).
    //    (c) Regular 1024-gon approximating unit disk B_2^2 => M(B_2^2) = pi^2 = 9.869604401089358 (Blaschke-Santalo MAX!).
    let sq = vec![(-1.0, -1.0), (1.0, -1.0), (1.0, 1.0), (-1.0, 1.0)];
    let sq_polar = polar_polygon(&sq);
    let sq_bipolar = polar_polygon(&sq_polar);
    let m_sq = poly_area(&sq) * poly_area(&sq_polar);
    let sq_err = (m_sq - 8.0).abs();

    // Check bipolar duality (K^circ)^circ == K
    let mut bipolar_err: f64 = 0.0;
    for i in 0..4 {
        // Notice polar_polygon shifts index by 1 cyclic step
        let (bx, by) = sq_bipolar[i];
        let mut min_d = f64::INFINITY;
        for &(ox, oy) in &sq {
            let d = ((bx - ox).powi(2) + (by - oy).powi(2)).sqrt();
            if d < min_d { min_d = d; }
        }
        bipolar_err = bipolar_err.max(min_d);
    }

    // Regular hexagon
    let hex: Vec<(f64, f64)> = (0..6).map(|k| {
        let th = 2.0 * PI * (k as f64) / 6.0;
        (th.cos(), th.sin())
    }).collect();
    let hex_polar = polar_polygon(&hex);
    let m_hex = poly_area(&hex) * poly_area(&hex_polar);
    let hex_err = (m_hex - 9.0).abs();

    // Regular 4096-gon -> disk B_2^2 (M = pi^2)
    let n_disk = 4096usize;
    let disk: Vec<(f64, f64)> = (0..n_disk).map(|k| {
        let th = 2.0 * PI * (k as f64) / (n_disk as f64);
        (th.cos(), th.sin())
    }).collect();
    let disk_polar = polar_polygon(&disk);
    let m_disk = poly_area(&disk) * poly_area(&disk_polar);
    let pi_sq = PI * PI;
    let disk_err = (m_disk - pi_sq).abs();

    // 2. Exact SL(2, R) affine invariance: A = [[3, 2], [1, 1]], det(A) = 1
    let sl2 = [[3.0, 2.0], [1.0, 1.0]];
    let sq_sl = apply_mat2(sl2, &sq);
    let sq_sl_polar = polar_polygon(&sq_sl);
    let m_sq_sl = poly_area(&sq_sl) * poly_area(&sq_sl_polar);
    let sl_inv_err = (m_sq_sl - m_sq).abs();

    // 3. Exact 3D analytic Mahler volumes:
    //    Cube Q^3 = [-1,1]^3: Vol = 8, polar octahedron B_1^3 Vol = 4/3 => M(Q^3) = 32/3 = 10.666667
    //    Ball B_2^3: Vol = 4*pi/3 => M(B_2^3) = 16*pi^2/9 = 17.545963
    let m_cube3 = 32.0 / 3.0;
    let m_ball3 = 16.0 * pi_sq / 9.0;
    let gap_3d = m_ball3 - m_cube3;

    // 4. HONEST FAILURE WALL: Un-centered origin shift breaks Blaschke-Santalo!
    //    Shift square [-1,1]^2 by c = (0.9, 0) (not at Santalo point 0):
    //    Shifted vertices x' = x - c lie in [-1.9, 0.1] x [-1, 1], still containing origin!
    //    Polar vertices are (-1/1.9, 0), (1/0.1, 0), (0, -1), (0, 1) => Vol((Q^2-c)^circ) = 2/(1 - 0.9^2) = 2/0.19
    //    Mahler product explodes to 8 / 0.19 = 42.105263 >> pi^2 = 9.869604 (> 4.26x Santalo ceiling!)
    let c_shift = 0.9_f64;
    let sq_shifted: Vec<(f64, f64)> = sq.iter().map(|&(x, y)| (x - c_shift, y)).collect();
    let sq_shifted_polar = polar_polygon(&sq_shifted);
    let m_shifted = poly_area(&sq_shifted) * poly_area(&sq_shifted_polar);
    let m_shifted_exact = 8.0 / (1.0 - c_shift * c_shift);
    let shifted_err = (m_shifted - m_shifted_exact).abs();
    let santalo_violation_ratio = m_shifted / pi_sq;

    println!("=== BLASCHKE-SANTALO & MAHLER VOLUME ORACLE ===");
    println!("M(Q^2) = {:.12} (exact 8, err = {:.3e}), bipolar_err = {:.3e}", m_sq, sq_err, bipolar_err);
    println!("M(H_6) = {:.12} (exact 9, err = {:.3e})", m_hex, hex_err);
    println!("M(B_2^2) = {:.12} (pi^2 = {:.12}, err = {:.3e})", m_disk, pi_sq, disk_err);
    println!("SL(2,R) invariance: M(A*Q^2) = {:.12}, sl_inv_err = {:.3e}", m_sq_sl, sl_inv_err);
    println!("3D: M(Q^3) = {:.6}, M(B_2^3) = {:.6}, Santalo gap = {:.6}", m_cube3, m_ball3, gap_3d);
    println!("wall_uncentered(c=0.9): M_shifted = {:.9} (exact 8/0.19 = {:.9}, err = {:.3e}), ratio/pi^2 = {:.4}x",
             m_shifted, m_shifted_exact, shifted_err, santalo_violation_ratio);

    assert!(sq_err < 1.0e-14);
    assert!(bipolar_err < 1.0e-14);
    assert!(hex_err < 1.0e-14);
    assert!(disk_err < 1.0e-5);
    assert!(sl_inv_err < 1.0e-14);
    assert!(m_sq < m_hex && m_hex < pi_sq);
    assert!(shifted_err < 1.0e-12);
    assert!(santalo_violation_ratio > 4.2, "Un-centered shift must blow past Santalo pi^2 bound by >4.2x");
    println!("ALL BLASCHKE-SANTALO & UNCENTERED BLOWUP WALL CHECKS PASSED");
}
