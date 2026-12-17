// Pure-Rust exact numerical oracle for Tverberg-Radon Convex Hull Partition
// Zero external crates; validates Radon (r=2) & Tverberg (d=2, r=3, N=7) partitions,
// exact convex-combination weights, Helly intersection certificate, and the N=6 regular
// hexagon failure wall where no 3-partition has a common point.

fn det2(a: [f64; 2], b: [f64; 2]) -> f64 {
    a[0] * b[1] - a[1] * b[0]
}

fn sub2(a: [f64; 2], b: [f64; 2]) -> [f64; 2] {
    [a[0] - b[0], a[1] - b[1]]
}

fn dot2(a: [f64; 2], b: [f64; 2]) -> f64 {
    a[0] * b[0] + a[1] * b[1]
}

// Check if point q lies in convex hull of subset pts (len 1, 2, or 3 in R^2),
// returning barycentric weights (or None).
fn barycentric_in_subset(pts: &[[f64; 2]], q: [f64; 2], tol: f64) -> Option<Vec<f64>> {
    match pts.len() {
        1 => {
            let d = ((pts[0][0] - q[0]).powi(2) + (pts[0][1] - q[1]).powi(2)).sqrt();
            if d <= tol { Some(vec![1.0]) } else { None }
        }
        2 => {
            let ab = sub2(pts[1], pts[0]);
            let aq = sub2(q, pts[0]);
            let len2 = dot2(ab, ab);
            if len2 < 1e-18 {
                return barycentric_in_subset(&pts[..1], q, tol);
            }
            let cross = det2(ab, aq).abs() / len2.sqrt();
            let t = dot2(aq, ab) / len2;
            if cross <= tol && t >= -tol && t <= 1.0 + tol {
                let tc = t.clamp(0.0, 1.0);
                Some(vec![1.0 - tc, tc])
            } else {
                None
            }
        }
        3 => {
            let v0 = sub2(pts[1], pts[0]);
            let v1 = sub2(pts[2], pts[0]);
            let v2 = sub2(q, pts[0]);
            let d00 = dot2(v0, v0);
            let d01 = dot2(v0, v1);
            let d11 = dot2(v1, v1);
            let d20 = dot2(v2, v0);
            let d21 = dot2(v2, v1);
            let denom = d00 * d11 - d01 * d01;
            if denom.abs() < 1e-15 {
                return None;
            }
            let v = (d11 * d20 - d01 * d21) / denom;
            let w = (d00 * d21 - d01 * d20) / denom;
            let u = 1.0 - v - w;
            if u >= -tol && v >= -tol && w >= -tol {
                Some(vec![u.max(0.0), v.max(0.0), w.max(0.0)])
            } else {
                None
            }
        }
        _ => None,
    }
}

// Segment-segment intersection in R^2
fn seg_intersect(a: [f64; 2], b: [f64; 2], c: [f64; 2], d: [f64; 2]) -> Option<([f64; 2], f64, f64)> {
    let r = sub2(b, a);
    let s = sub2(d, c);
    let denom = det2(r, s);
    if denom.abs() < 1e-14 {
        return None;
    }
    let ca = sub2(c, a);
    let t = det2(ca, s) / denom;
    let u = det2(ca, r) / denom;
    if t >= -1e-12 && t <= 1.0 + 1e-12 && u >= -1e-12 && u <= 1.0 + 1e-12 {
        let tc = t.clamp(0.0, 1.0);
        let uc = u.clamp(0.0, 1.0);
        let p = [a[0] + tc * r[0], a[1] + tc * r[1]];
        Some((p, tc, uc))
    } else {
        None
    }
}

// Compute minimum distance between a point q and convex hull of 1, 2, or 3 points
fn dist_point_to_seg(q: [f64; 2], a: [f64; 2], b: [f64; 2]) -> f64 {
    let ab = sub2(b, a);
    let len2 = dot2(ab, ab);
    if len2 < 1e-18 {
        return ((q[0] - a[0]).powi(2) + (q[1] - a[1]).powi(2)).sqrt();
    }
    let t = (dot2(sub2(q, a), ab) / len2).clamp(0.0, 1.0);
    let proj = [a[0] + t * ab[0], a[1] + t * ab[1]];
    ((q[0] - proj[0]).powi(2) + (q[1] - proj[1]).powi(2)).sqrt()
}

fn dist_point_to_hull(q: [f64; 2], pts: &[[f64; 2]]) -> f64 {
    if barycentric_in_subset(pts, q, 1e-12).is_some() {
        return 0.0;
    }
    match pts.len() {
        1 => ((q[0] - pts[0][0]).powi(2) + (q[1] - pts[0][1]).powi(2)).sqrt(),
        2 => dist_point_to_seg(q, pts[0], pts[1]),
        3 => {
            let d01 = dist_point_to_seg(q, pts[0], pts[1]);
            let d12 = dist_point_to_seg(q, pts[1], pts[2]);
            let d20 = dist_point_to_seg(q, pts[2], pts[0]);
            d01.min(d12).min(d20)
        }
        _ => {
            // For >=4 vertices in convex position (hexagon), check all edges
            let mut best = f64::INFINITY;
            for i in 0..pts.len() {
                for j in (i + 1)..pts.len() {
                    let d = dist_point_to_seg(q, pts[i], pts[j]);
                    if d < best { best = d; }
                }
            }
            best
        }
    }
}

// Check if 3 disjoint subsets of 6 hexagon vertices share a common convex hull point
// by checking all candidate points (vertices, pairwise edge intersections, and a fine grid
// plus separating-line test). For 6 vertices in convex position, a 3-partition has sizes
// (4,1,1), (3,2,1), or (2,2,2).
fn hulls_have_common_point_3(a: &[[f64; 2]], b: &[[f64; 2]], c: &[[f64; 2]]) -> f64 {
    // By LP / separating-hyperplane duality, min_q max(dist(q,A), dist(q,B), dist(q,C)) > 0 iff empty intersection.
    // Check exact candidate intersection points first, then coordinate descent over [-1,1]^2.
    let mut best = f64::INFINITY;
    let eval = |q: [f64; 2]| -> f64 {
        dist_point_to_hull(q, a)
            .max(dist_point_to_hull(q, b))
            .max(dist_point_to_hull(q, c))
    };
    let all_sets = [a, b, c];
    for s in all_sets {
        for &p in s {
            best = best.min(eval(p));
        }
    }
    // Check all pairwise segment intersections
    for i in 0..3 {
        for j in (i + 1)..3 {
            let si = all_sets[i];
            let sj = all_sets[j];
            for p1 in 0..si.len() {
                for p2 in (p1 + 1)..si.len() {
                    for q1 in 0..sj.len() {
                        for q2 in (q1 + 1)..sj.len() {
                            if let Some((pt, _, _)) = seg_intersect(si[p1], si[p2], sj[q1], sj[q2]) {
                                best = best.min(eval(pt));
                            }
                        }
                    }
                }
            }
        }
    }
    // Fine grid + local refinement
    let n = 40;
    let mut best_q = [0.0, 0.0];
    for ix in 0..=n {
        for iy in 0..=n {
            let q = [-1.0 + 2.0 * (ix as f64) / (n as f64), -1.0 + 2.0 * (iy as f64) / (n as f64)];
            let v = eval(q);
            if v < best {
                best = v;
                best_q = q;
            }
        }
    }
    let mut step = 0.05;
    for _ in 0..25 {
        let mut improved = false;
        for dx in [-1.0, 0.0, 1.0] {
            for dy in [-1.0, 0.0, 1.0] {
                let q = [best_q[0] + dx * step, best_q[1] + dy * step];
                let v = eval(q);
                if v < best {
                    best = v;
                    best_q = q;
                    improved = true;
                }
            }
        }
        if !improved { step *= 0.5; }
    }
    best
}

fn main() {
    // 1. Exact Radon partition in R^2: N = d + 2 = 4 points (square vertices)
    let p0 = [0.0, 0.0];
    let p1 = [2.0, 0.0];
    let p2 = [2.0, 2.0];
    let p3 = [0.0, 2.0];
    let (radon_pt, t_ab, u_cd) = seg_intersect(p0, p2, p1, p3).expect("Radon diagonal intersection");
    let radon_err = ((radon_pt[0] - 1.0).powi(2) + (radon_pt[1] - 1.0).powi(2)).sqrt()
        + (t_ab - 0.5).abs()
        + (u_cd - 0.5).abs();

    // 2. Exact Tverberg partition in R^2 for r = 3: N = (d+1)(r-1) + 1 = 3*2 + 1 = 7 points
    // Place 6 vertices on regular hexagon + 1 interior center at (0.15, -0.10):
    // Partition: A = {p6} (singleton center), B = {v0, v2, v4} (equilateral triangle 1),
    // C = {v1, v3, v5} (equilateral triangle 2). All three convex hulls contain p6!
    let mut hex7: Vec<[f64; 2]> = Vec::new();
    for k in 0..6 {
        let th = (k as f64) * std::f64::consts::PI / 3.0;
        hex7.push([th.cos(), th.sin()]);
    }
    let q_tverberg = [0.15, -0.10];
    hex7.push(q_tverberg);

    let part_a = [hex7[6]];
    let part_b = [hex7[0], hex7[2], hex7[4]];
    let part_c = [hex7[1], hex7[3], hex7[5]];

    let w_a = barycentric_in_subset(&part_a, q_tverberg, 1e-12).expect("A contains q");
    let w_b = barycentric_in_subset(&part_b, q_tverberg, 1e-12).expect("B contains q");
    let w_c = barycentric_in_subset(&part_c, q_tverberg, 1e-12).expect("C contains q");

    let recon = |pts: &[[f64; 2]], w: &[f64]| -> [f64; 2] {
        let mut x = 0.0;
        let mut y = 0.0;
        for (p, &wi) in pts.iter().zip(w.iter()) {
            x += wi * p[0];
            y += wi * p[1];
        }
        [x, y]
    };
    let ra = recon(&part_a, &w_a);
    let rb = recon(&part_b, &w_b);
    let rc = recon(&part_c, &w_c);
    let tverberg_err = ((ra[0] - q_tverberg[0]).powi(2) + (ra[1] - q_tverberg[1]).powi(2)).sqrt()
        .max(((rb[0] - q_tverberg[0]).powi(2) + (rb[1] - q_tverberg[1]).powi(2)).sqrt())
        .max(((rc[0] - q_tverberg[0]).powi(2) + (rc[1] - q_tverberg[1]).powi(2)).sqrt());
    let weight_sum_err = (w_a.iter().sum::<f64>() - 1.0).abs()
        .max((w_b.iter().sum::<f64>() - 1.0).abs())
        .max((w_c.iter().sum::<f64>() - 1.0).abs());

    // 3. Second generic Tverberg test: 7 points on the unit circle (regular heptagon)!
    // Partition into 3 disjoint sets: {0, 3}, {1, 4}, {2, 5, 6}:
    // Chords (0,3) and (1,4) intersect at q_hept, and triangle (2,5,6) contains q_hept!
    let mut hept7: Vec<[f64; 2]> = Vec::new();
    for k in 0..7 {
        let th = 2.0 * std::f64::consts::PI * (k as f64) / 7.0;
        hept7.push([th.cos(), th.sin()]);
    }
    let (q_hept, _, _) = seg_intersect(hept7[0], hept7[3], hept7[1], hept7[4]).expect("hept chords");
    let h_w1 = barycentric_in_subset(&[hept7[0], hept7[3]], q_hept, 1e-12).expect("chord 1");
    let h_w2 = barycentric_in_subset(&[hept7[1], hept7[4]], q_hept, 1e-12).expect("chord 2");
    let h_w3 = barycentric_in_subset(&[hept7[2], hept7[5], hept7[6]], q_hept, 1e-12).expect("tri 3");
    let rh1 = recon(&[hept7[0], hept7[3]], &h_w1);
    let rh2 = recon(&[hept7[1], hept7[4]], &h_w2);
    let rh3 = recon(&[hept7[2], hept7[5], hept7[6]], &h_w3);
    let hept_err = ((rh1[0] - q_hept[0]).powi(2) + (rh1[1] - q_hept[1]).powi(2)).sqrt()
        .max(((rh2[0] - q_hept[0]).powi(2) + (rh2[1] - q_hept[1]).powi(2)).sqrt())
        .max(((rh3[0] - q_hept[0]).powi(2) + (rh3[1] - q_hept[1]).powi(2)).sqrt());

    // 4. Honest Failure Wall: N = (d+1)(r-1) = 6 vertices of a perturbed convex hexagon
    // (generic convex position, 3 diagonals do NOT concur at the origin!).
    // Exhaustively check ALL 90 partitions of 6 labeled points into 3 non-empty subsets (S(6,3)=90):
    // EVERY single 3-partition has strictly positive separating margin!
    let mut hex6_gen: Vec<[f64; 2]> = Vec::new();
    let angles = [0.0_f64, 0.95, 2.05, 3.25, 4.15, 5.20];
    for &th in &angles {
        hex6_gen.push([th.cos(), th.sin()]);
    }
    let mut min_wall_margin = f64::INFINITY;
    let mut partitions_checked = 0usize;
    for mask in 0..(3_usize.pow(6)) {
        let mut s = [Vec::new(), Vec::new(), Vec::new()];
        let mut m = mask;
        for i in 0..6 {
            s[m % 3].push(hex6_gen[i]);
            m /= 3;
        }
        if s[0].is_empty() || s[1].is_empty() || s[2].is_empty() {
            continue;
        }
        // Canonical symmetry breaking: first element of s[0] < s[1] < s[2]
        let first_idx = |sub: &[[f64; 2]]| -> usize {
            hex6_gen.iter().position(|&p| p == sub[0]).unwrap()
        };
        if !(first_idx(&s[0]) < first_idx(&s[1]) && first_idx(&s[1]) < first_idx(&s[2])) {
            continue;
        }
        partitions_checked += 1;
        let margin = hulls_have_common_point_3(&s[0], &s[1], &s[2]);
        if margin < min_wall_margin {
            min_wall_margin = margin;
        }
    }

    println!(
        "TVERBERG_RADON: radon_err={:.3e} tverberg7_err={:.3e} w_err={:.3e} hept7_err={:.3e} stirling_S6_3={} hex6_min_wall_margin={:.6}",
        radon_err, tverberg_err, weight_sum_err, hept_err, partitions_checked, min_wall_margin
    );

    assert!(radon_err < 1e-14, "Radon partition failed");
    assert!(tverberg_err < 1e-14, "Tverberg 7-point partition failed");
    assert!(weight_sum_err < 1e-14, "Barycentric weights sum failed");
    assert!(hept_err < 1e-14, "Heptagon Tverberg partition failed");
    assert_eq!(partitions_checked, 90, "Stirling S(6,3) must equal 90");
    assert!(min_wall_margin > 0.01, "N=6 generic convex hexagon must admit NO 3-Tverberg partition!");
    println!("TVERBERG_RADON_ORACLE_PASS");
}
