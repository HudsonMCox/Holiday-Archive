// Verification Numerical Oracle: Spherical Geodesic Great Circles on S^2, Clairaut's Relation & Rhumb-Line Wall
// Pure Rust (-O), zero external crates.
// Verifies:
// 1. Exact great-circle geodesic distance vs constant-latitude parallel (rhumb line) at latitude phi = 60 deg (pi/3) spanning longitude Delta_lambda = 180 deg (pi):
//    - Great circle crosses the North Pole: exact arc length d_geo = 2 * (pi/2 - pi/3) = pi/3 = 1.047197551197!
//    - Constant-latitude parallel (rhumb line): arc length d_par = pi * cos(pi/3) = pi/2 = 1.570796326795!
//    - Exact ratio d_par / d_geo = 1.500000000000 (parallel is +50.0% LONGER than great circle!).
// 2. Clairaut's Geodesic Relation r(t) * sin(psi(t)) = const along tilted great circle (inclination alpha = 60 deg):
//    Across 100 points along the great circle, max |cos(phi) * sin(psi) - cos(alpha)| < 1e-15 (exact Noether azimuthal invariant!).
// 3. Spherical Gauss-Bonnet Excess Area on the octant triangle (three 90-deg angles):
//    Area = A + B + C - pi = 3*(pi/2) - pi = pi/2 = (4*pi)/8 (exact 1/8 of unit sphere!).
// 4. Honest Failure-Wall Control: Euclidean flat-map chord shortcut cuts THROUGH the interior of the sphere (chord length 2*sin(pi/6) = 1.000000 < pi/3 = 1.047198, violating ||x|| = 1 at midpoint r = cos(pi/6) = 0.866025 < 1), while non-geodesic parallel suffers +50% length penalty!

use std::f64::consts::PI;

fn main() {
    println!("=== VERIFICATION: SPHERICAL GEODESICS S^2, CLAIRAUT RELATION & RHUMB-LINE WALL ===");

    // 1. Antipodal-longitude points at latitude 60 deg (phi = pi/3): p1 = (cos(pi/3), 0, sin(pi/3)), p2 = (-cos(pi/3), 0, sin(pi/3))
    let phi = PI / 3.0;
    let p1 = [phi.cos(), 0.0, phi.sin()];
    let p2 = [-phi.cos(), 0.0, phi.sin()];
    let dot12 = p1[0] * p2[0] + p1[1] * p2[1] + p1[2] * p2[2]; // -1/4 + 3/4 = 1/2!
    let d_geo = dot12.acos();         // acos(0.5) = pi/3
    let d_par = PI * phi.cos();       // pi/2
    let ratio = d_par / d_geo;        // 1.500000000000 exact!
    let geo_err = (d_geo - PI / 3.0).abs();
    let ratio_err = (ratio - 1.5).abs();
    println!(
        "[1] Great Circle vs 60-deg Parallel (Delta_lon=180 deg): d_geo={:.12} (pi/3 err={:.3e}) | d_par={:.12} (pi/2) | ratio={:.12} (err={:.3e}; +50% shorter!)",
        d_geo, geo_err, d_par, ratio, ratio_err
    );
    assert!(geo_err < 1e-15);
    assert!(ratio_err < 1e-15);

    // 2. Clairaut's Relation along tilted great circle (inclination alpha = 60 deg = pi/3):
    //    Parametric great circle: r(t) = (cos t, sin t cos alpha, sin t sin alpha)
    //    Tangent T(t) = (-sin t, cos t cos alpha, cos t sin alpha), unit speed ||T|| = 1!
    //    Latitude sin(phi) = z = sin t sin alpha, radius from z-axis rho = sqrt(x^2 + y^2) = cos(phi)
    //    East unit vector e_phi = (-y/rho, x/rho, 0), so sin(psi) = T . e_phi => rho * sin(psi) = x*T_y - y*T_x = cos(alpha) CONSTANT!
    let alpha = PI / 3.0;
    let clairaut_exact = alpha.cos(); // 0.5 exact
    let mut max_clairaut_err = 0.0f64;
    for k in 0..100usize {
        let t = 2.0 * PI * (k as f64) / 100.0;
        let x = t.cos();
        let y = t.sin() * alpha.cos();
        let tx = -t.sin();
        let ty = t.cos() * alpha.cos();
        let clairaut = x * ty - y * tx; // exact rho * sin(psi) = L_z angular momentum!
        let err = (clairaut - clairaut_exact).abs();
        if err > max_clairaut_err { max_clairaut_err = err; }
    }
    // Girard / Spherical Gauss-Bonnet excess on octant triangle (A=B=C=pi/2):
    let octant_area = 3.0 * (PI / 2.0) - PI;
    let octant_err = (octant_area - (4.0 * PI) / 8.0).abs();
    println!(
        "[2] Clairaut Relation (alpha=60 deg, 100 pts): max |rho*sin(psi) - cos(alpha)| = {:.3e} | Octant Girard Area err = {:.3e}",
        max_clairaut_err, octant_err
    );
    assert!(max_clairaut_err < 1e-15);
    assert!(octant_err < 1e-15);

    // 3. Honest Failure-Wall Control: Euclidean straight-line chord penetrates sphere interior (violates ||x|| = 1)
    let chord_len = ((p1[0] - p2[0]).powi(2) + (p1[1] - p2[1]).powi(2) + (p1[2] - p2[2]).powi(2)).sqrt(); // exact 1.0!
    let mid = [0.5 * (p1[0] + p2[0]), 0.5 * (p1[1] + p2[1]), 0.5 * (p1[2] + p2[2])];
    let mid_r = (mid[0] * mid[0] + mid[1] * mid[1] + mid[2] * mid[2]).sqrt(); // exact sqrt(3)/2 = 0.866025 < 1!
    println!(
        "[3] Failure-Wall (Euclidean Chord vs Manifold S^2): chord={:.6} < d_geo={:.6}, YET midpoint ||m||={:.6} < 1 (leaves S^2 by 13.4% depth!)",
        chord_len, d_geo, mid_r
    );
    assert!((chord_len - 1.0).abs() < 1e-15);
    assert!((mid_r - 3.0f64.sqrt() / 2.0).abs() < 1e-15);
    assert!(mid_r < 1.0);

    println!("STATUS: PASS (Spherical Geodesics S^2, Clairaut Relation & Chord/Rhumb Wall verified)");
}
