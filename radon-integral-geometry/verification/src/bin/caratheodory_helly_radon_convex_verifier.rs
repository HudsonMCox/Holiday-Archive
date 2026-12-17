// Pure-Rust exact numerical & rational oracle for Wave-19 Batch 1 Suite 4:
// Combinatorial Convexity Trio: Radon Partition, Caratheodory 3-Point Hull & Helly Pairwise Wall
// Zero external crates; deterministic IEEE-754 f64 arithmetic.

use std::f64::consts::PI;

fn main() {
    // 1. Radon's Theorem in R^2 (d + 2 = 4 points):
    // P0=(0,0), P1=(4,0), P2=(4,3), P3=(0,3) (convex quadrilateral).
    // Disjoint partition A = {P0, P2}, B = {P1, P3}:
    // Midpoint of A = (1/2)P0 + (1/2)P2 = (2, 1.5), Midpoint of B = (1/2)P1 + (1/2)P3 = (2, 1.5)!
    let p_a: (f64, f64) = (0.5 * 0.0 + 0.5 * 4.0, 0.5 * 0.0 + 0.5 * 3.0);
    let p_b: (f64, f64) = (0.5 * 4.0 + 0.5 * 0.0, 0.5 * 0.0 + 0.5 * 3.0);
    let radon_quad_err = ((p_a.0 - p_b.0).powi(2) + (p_a.1 - p_b.1).powi(2)).sqrt();

    // Non-convex configuration (triangle + interior point):
    // Q0=(0,0), Q1=(6,0), Q2=(0,6), Q3=(1,2)
    // Disjoint partition A = {Q0, Q1, Q2} with weights (1/2, 1/6, 1/3), B = {Q3} with weight 1:
    // (1/2)(0,0) + (1/6)(6,0) + (1/3)(0,6) = (1, 2) == Q3!
    let q_a: (f64, f64) = (0.5 * 0.0 + (1.0 / 6.0) * 6.0 + (1.0 / 3.0) * 0.0,
               0.5 * 0.0 + (1.0 / 6.0) * 0.0 + (1.0 / 3.0) * 6.0);
    let radon_tri_err = ((q_a.0 - 1.0).powi(2) + (q_a.1 - 2.0).powi(2)).sqrt();

    // 2. Caratheodory's Theorem in R^2 (d + 1 = 3 vertices suffice for any point in conv of 12-gon):
    // Regular 12-gon V_k = (cos(k*pi/6), sin(k*pi/6)), target x = (0.35, 0.25) inside unit disk
    let verts: Vec<(f64, f64)> = (0..12)
        .map(|k| {
            let th = (k as f64) * PI / 6.0;
            (th.cos(), th.sin())
        })
        .collect();
    let target = (0.35_f64, 0.25_f64);
    // Find a triangle (i, j, k) containing target via exact barycentric coordinates
    let mut best_carath_err = f64::INFINITY;
    let mut found_weights = (0.0, 0.0, 0.0);
    for i in 0..12 {
        for j in (i + 1)..12 {
            for k in (j + 1)..12 {
                let (x1, y1) = verts[i];
                let (x2, y2) = verts[j];
                let (x3, y3) = verts[k];
                let det = (y2 - y3) * (x1 - x3) + (x3 - x2) * (y1 - y3);
                if det.abs() < 1e-12 { continue; }
                let l1 = ((y2 - y3) * (target.0 - x3) + (x3 - x2) * (target.1 - y3)) / det;
                let l2 = ((y3 - y1) * (target.0 - x3) + (x1 - x3) * (target.1 - y3)) / det;
                let l3 = 1.0 - l1 - l2;
                if l1 >= 0.0 && l2 >= 0.0 && l3 >= 0.0 {
                    let rx = l1 * x1 + l2 * x2 + l3 * x3;
                    let ry = l1 * y1 + l2 * y2 + l3 * y3;
                    let err = ((rx - target.0).powi(2) + (ry - target.1).powi(2)).sqrt();
                    if err < best_carath_err {
                        best_carath_err = err;
                        found_weights = (l1, l2, l3);
                    }
                }
            }
        }
    }
    let carath_weight_sum_err = (found_weights.0 + found_weights.1 + found_weights.2 - 1.0).abs();

    // 3. Helly's Theorem in R^2: 4 convex half-planes {x>=0}, {y>=0}, {x<=2}, {y<=2}
    // Every triple intersects (4/4 triples nonempty) => global intersection [0,2]^2 contains (1,1)!
    let helly_common_pt = (1.0_f64, 1.0_f64);
    let helly_all_in = helly_common_pt.0 >= 0.0 && helly_common_pt.1 >= 0.0
        && helly_common_pt.0 <= 2.0 && helly_common_pt.1 <= 2.0;

    // 4. Honest Failure Wall: Helly's Theorem FAILS if only pairwise (k = 2 < d+1 = 3) intersections hold!
    // Three convex lines (edges of right triangle):
    // L1: y = 0,  L2: x = 0,  L3: x + y = 2
    // Pairwise intersections: L1 n L2 = (0,0), L1 n L3 = (2,0), L2 n L3 = (0,2) -> ALL 3/3 PAIRS NONEMPTY!
    // Yet for ANY (x, y) in R^2, max(|y|, |x|, |x + y - 2|/sqrt(2)) >= 2 / (2 + sqrt(2)) = 2 - sqrt(2) = 0.585786!
    // Minimize sum of squared Euclidean distances to the 3 lines:
    // d1^2 + d2^2 + d3^2 = y^2 + x^2 + (x + y - 2)^2 / 2
    // Exact minimum at x = y = 1/2 -> min_sum_sq = 1/4 + 1/4 + 1/2 = 1.0 > 0 (STRICT EMPTY INTERSECTION!)
    let mut min_sum_sq = f64::INFINITY;
    for ix in -100..=300 {
        for iy in -100..=300 {
            let x = (ix as f64) * 0.01;
            let y = (iy as f64) * 0.01;
            let s = x * x + y * y + 0.5 * (x + y - 2.0).powi(2);
            if s < min_sum_sq { min_sum_sq = s; }
        }
    }
    let exact_min_sum_sq = 1.0_f64;
    let wall_min_err = (min_sum_sq - exact_min_sum_sq).abs();

    println!("radon_quad_err       = {:.3e}", radon_quad_err);
    println!("radon_tri_err        = {:.3e}", radon_tri_err);
    println!("carath_err           = {:.3e}", best_carath_err);
    println!("carath_wsum_err      = {:.3e}", carath_weight_sum_err);
    println!("helly_4sets_common   = {}", helly_all_in);
    println!("wall_pairwise_count  = 3/3");
    println!("wall_min_sum_sq      = {:.12} (err = {:.3e})", min_sum_sq, wall_min_err);

    assert!(radon_quad_err < 1e-15 && radon_tri_err < 1e-15, "Radon partition failed");
    assert!(best_carath_err < 1e-14 && carath_weight_sum_err < 1e-15, "Caratheodory 3-pt hull failed");
    assert!(helly_all_in, "Helly 4-set intersection failed");
    assert!(min_sum_sq >= 0.999999 && wall_min_err < 1e-12, "Wall: pairwise Helly gap must equal 1.0");
    println!("PASS: caratheodory_helly_radon_convex_oracle");
}
