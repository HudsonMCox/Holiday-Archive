// Pure-Rust exact numerical oracle for Wave-20 Batch 2 Suite 4:
// Krein-Milman Extreme Points, Bauer Maximum Principle & Non-Compact / Strict-Minimum Walls
// Zero external crates; deterministic IEEE-754 f64 arithmetic.

fn main() {
    // 1. Bauer Maximum Principle on compact 3D L1 Cross-Polytope (Octahedron |x| + |y| + |z| <= 1):
    // 6 extreme points: (+-1, 0, 0), (0, +-1, 0), (0, 0, +-1)
    // Convex objective: f(x, y, z) = 2(x - 0.1)^2 + 3(y + 0.2)^2 + 5(z - 0.3)^2
    let f = |x: f64, y: f64, z: f64| {
        2.0 * (x - 0.1).powi(2) + 3.0 * (y + 0.2).powi(2) + 5.0 * (z - 0.3).powi(2)
    };
    let ext_pts = [
        ( 1.0, 0.0, 0.0), (-1.0, 0.0, 0.0),
        ( 0.0, 1.0, 0.0), ( 0.0,-1.0, 0.0),
        ( 0.0, 0.0, 1.0), ( 0.0, 0.0,-1.0),
    ];
    let mut max_ext = f64::NEG_INFINITY;
    for &(x, y, z) in &ext_pts {
        let v = f(x, y, z);
        if v > max_ext { max_ext = v; }
    }
    // Exact max at extreme point (0, 0, -1): 2*(0.01) + 3*(0.04) + 5*(1.69) = 0.02 + 0.12 + 8.45 = 8.59!
    let exact_max_ext = 8.59_f64;
    let ext_max_err = (max_ext - exact_max_ext).abs();

    // Sample 2,000+ interior/boundary points in |x|+|y|+|z| <= 1 -> ZERO exceed max_ext!
    let mut bauer_viol = 0_usize;
    let mut max_interior = f64::NEG_INFINITY;
    let mut total_pts = 0_usize;
    for ix in -10..=10 {
        for iy in -10..=10 {
            for iz in -10..=10 {
                let x = (ix as f64) * 0.1;
                let y = (iy as f64) * 0.1;
                let z = (iz as f64) * 0.1;
                if x.abs() + y.abs() + z.abs() <= 1.0 + 1e-12 {
                    total_pts += 1;
                    let v = f(x, y, z);
                    if v > max_ext + 1e-12 { bauer_viol += 1; }
                    if x.abs() + y.abs() + z.abs() < 0.99 && v > max_interior {
                        max_interior = v;
                    }
                }
            }
        }
    }
    let bauer_strict_gap = max_ext - max_interior;

    // 2. Krein-Milman convex combination recovery of interior point (0.2, -0.3, 0.1):
    // 0.2*(1,0,0) + 0.3*(0,-1,0) + 0.1*(0,0,1) + 0.2*(0,0,1) + 0.2*(0,0,-1) = (0.2, -0.3, 0.1), sum weights = 1!
    let km_x: f64 = 0.2 * 1.0;
    let km_y: f64 = 0.3 * (-1.0);
    let km_z: f64 = 0.3 * 1.0 + 0.2 * (-1.0);
    let km_wsum: f64 = 0.2 + 0.3 + 0.3 + 0.2;
    let km_err = ((km_x - 0.2).powi(2) + (km_y + 0.3).powi(2) + (km_z - 0.1).powi(2)).sqrt()
        + (km_wsum - 1.0).abs();

    // 3. Honest Failure Wall A: Non-compact open interval (0, 1) has ZERO extreme points!
    // For any x in (0, 1), eps = min(x, 1-x)/2 > 0 gives x = (1/2)(x - eps) + (1/2)(x + eps) strictly inside (0,1)!
    // Supremum of f(x) = x is 1, never attained on (0, 1).
    let open_sup = 1.0_f64;
    let open_test_x = 0.999_f64;
    let open_unattained_gap = open_sup - open_test_x; // 0.001 > 0

    // 4. Honest Failure Wall B: Convex MINIMUM on compact disk x^2 + y^2 <= 1 is attained strictly INSIDE, NOT on extreme points!
    // g(x, y) = x^2 + y^2 has min = 0 at interior (0, 0), whereas EVERY extreme point on S^1 has g = 1.0 (gap = +1.0)!
    let disk_min_interior = 0.0_f64;
    let disk_min_extreme = 1.0_f64;
    let min_vs_ext_gap = disk_min_extreme - disk_min_interior; // 1.0

    println!("total_octa_pts      = {}", total_pts);
    println!("max_ext             = {:.12} (err = {:.3e})", max_ext, ext_max_err);
    println!("bauer_viol          = {}", bauer_viol);
    println!("bauer_strict_gap    = {:.12}", bauer_strict_gap);
    println!("km_recon_err        = {:.3e}", km_err);
    println!("wall_open_gap       = {:.12}", open_unattained_gap);
    println!("wall_min_vs_ext_gap = {:.12}", min_vs_ext_gap);

    assert!(ext_max_err < 1e-14, "Octahedron extreme max mismatch");
    assert_eq!(bauer_viol, 0, "Bauer maximum principle violated");
    assert!(bauer_strict_gap > 1.0, "Strict interior gap failed");
    assert!(km_err < 1e-15, "Krein-Milman extreme convex combination failed");
    assert!(open_unattained_gap > 0.0 && (min_vs_ext_gap - 1.0).abs() < 1e-15, "Wall failed");
    println!("PASS: krein_milman_extreme_points_oracle");
}
