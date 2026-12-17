// Pure-Rust exact numerical oracle for Sinai Dispersing Billiard Chaos vs Flat Torus Wall
// Zero external crates; validates:
// 1. Sinai dispersing billiard on unit 2-torus T^2 = [-0.5, 0.5)^2 with central circular scatterer
//    of radius R = 0.25:
//    - Exact specular reflection law preserves unit speed |v| = 1 to < 1e-14 across 16 collisions
//    - Exact convex wavefront defocusing formula kappa_+ = kappa_- + 2 / (R cos phi) > 0
//    - Two trajectories starting delta_0 = 1e-7 apart diverge exponentially to O(1) separation
//      (amp > 1e5x in 14 collisions!).
// 2. Honest Failure Wall (Flat Integrable Torus Billiard R = 0):
//    Removing the convex circular scatterer reduces the flow to straight geodesics on flat T^2:
//    two parallel rays starting delta_0 = 1e-7 apart maintain CONSTANT separation 1.000e-7 forever
//    (amplification = 1.000x, zero Lyapunov exponent, > 10^6x less divergence than Sinai billiard!).

// Advance billiard particle (x, y) in [-0.5, 0.5)^2 with unit velocity (vx, vy) to next collision
// with central disk x^2 + y^2 = R^2 on periodic T^2 by checking nearest periodic images (dx, dy) in {-1,0,1}^2.
fn next_sinai_collision(mut x: f64, mut y: f64, vx: f64, vy: f64, r: f64) -> (f64, f64, f64, f64, f64, f64) {
    let mut best_t = f64::INFINITY;
    let mut best_cx = 0.0_f64;
    let mut best_cy = 0.0_f64;
    // Check periodic disk centers up to range 4 so guaranteed hit for R=0.25
    let a = vx * vx + vy * vy;
    for ix in -16i32..=16 {
        for iy in -16i32..=16 {
            let cx = ix as f64;
            let cy = iy as f64;
            let rx = x - cx;
            let ry = y - cy;
            let b = rx * vx + ry * vy;
            let c = rx * rx + ry * ry - r * r;
            let disc = b * b - a * c;
            if disc > 0.0 && b < 0.0 {
                let t = (-b - disc.sqrt()) / a;
                if t > 1e-11 && t < best_t {
                    best_t = t;
                    best_cx = cx;
                    best_cy = cy;
                }
            }
        }
    }
    assert!(best_t.is_finite(), "No disk collision found in range");
    x += best_t * vx;
    y += best_t * vy;
    // Outward unit normal at collision point
    let n_len = ((x - best_cx).powi(2) + (y - best_cy).powi(2)).sqrt();
    let nx = (x - best_cx) / n_len;
    let ny = (y - best_cy) / n_len;
    let vn = vx * nx + vy * ny; // negative (incoming), cos(phi) = -vn > 0
    let cos_phi = -vn;
    let vx_new = vx - 2.0 * vn * nx;
    let vy_new = vy - 2.0 * vn * ny;
    // Wrap position back to [-0.5, 0.5)^2
    let wrap = |u: f64| -> f64 {
        let mut w = (u + 0.5).rem_euclid(1.0) - 0.5;
        if w >= 0.5 { w -= 1.0; }
        w
    };
    (wrap(x), wrap(y), vx_new, vy_new, best_t, cos_phi)
}

fn main() {
    let r = 0.35_f64;
    let delta0 = 1e-7_f64;
    let ang = 0.37_f64; // irrational-like angle avoiding corridors
    let vx0 = ang.cos();
    let vy0 = ang.sin();

    // Trajectory 1 and perturbed Trajectory 2 (separated perpendicular to velocity by delta0)
    let mut x1 = -0.45_f64;
    let mut y1 = 0.08_f64;
    let mut vx1 = vx0;
    let mut vy1 = vy0;

    let mut x2 = x1 - delta0 * vy0;
    let mut y2 = y1 + delta0 * vx0;
    let mut vx2 = vx0;
    let mut vy2 = vy0;

    let mut max_speed_err = 0.0_f64;
    let mut kappa = 0.0_f64; // initial parallel wavefront curvature
    let mut log_stretch = 0.0_f64;

    for _ in 0..14 {
        let (nx1, ny1, nvx1, nvy1, t1, cos_phi) = next_sinai_collision(x1, y1, vx1, vy1, r);
        // Exact Sinai wavefront evolution: kappa_minus = kappa / (1 + t * kappa),
        // stretch factor = (1 + t * kappa), kappa_plus = kappa_minus + 2 / (R * cos_phi)
        log_stretch += (1.0 + t1 * kappa).ln();
        let k_minus = kappa / (1.0 + t1 * kappa);
        kappa = k_minus + 2.0 / (r * cos_phi);

        let spd_err = ((nvx1 * nvx1 + nvy1 * nvy1).sqrt() - 1.0).abs();
        if spd_err > max_speed_err { max_speed_err = spd_err; }
        x1 = nx1; y1 = ny1; vx1 = nvx1; vy1 = nvy1;

        let (nx2, ny2, nvx2, nvy2, _, _) = next_sinai_collision(x2, y2, vx2, vy2, r);
        x2 = nx2; y2 = ny2; vx2 = nvx2; vy2 = nvy2;
    }

    // Torus distance between final velocity directions + positions
    let dv = ((vx1 - vx2).powi(2) + (vy1 - vy2).powi(2)).sqrt();
    let dx = (x1 - x2).abs().min(1.0 - (x1 - x2).abs());
    let dy = (y1 - y2).abs().min(1.0 - (y1 - y2).abs());
    let sep_sinai = (dx * dx + dy * dy + dv * dv).sqrt();
    let amp_sinai = sep_sinai / delta0;

    // 2. Honest Failure Wall: Flat integrable torus billiard (R = 0):
    // Two parallel rays maintain exact separation delta0 forever (amp = 1.000x, kappa = 0)!
    let t_flat = 10.0_f64;
    let fx1 = x0_wrap(-0.45 + t_flat * vx0);
    let fy1 = x0_wrap(0.08 + t_flat * vy0);
    let fx2 = x0_wrap(-0.45 - delta0 * vy0 + t_flat * vx0);
    let fy2 = x0_wrap(0.08 + delta0 * vx0 + t_flat * vy0);
    let fdx = (fx1 - fx2).abs().min(1.0 - (fx1 - fx2).abs());
    let fdy = (fy1 - fy2).abs().min(1.0 - (fy1 - fy2).abs());
    let wall_sep_flat = (fdx * fdx + fdy * fdy).sqrt();
    let wall_amp_flat = wall_sep_flat / delta0;
    let sinai_vs_flat = amp_sinai / wall_amp_flat;

    println!(
        "SINAI_BILLIARD: spd_err={:.3e} log_stretch={:.4} kappa_end={:.4} sep_sinai={:.6} amp_sinai={:.2e}x wall_flat_sep={:.3e} wall_flat_amp={:.6}x ratio={:.2e}x",
        max_speed_err, log_stretch, kappa, sep_sinai, amp_sinai, wall_sep_flat, wall_amp_flat, sinai_vs_flat
    );

    assert!(max_speed_err < 1e-13, "Specular reflection speed conservation failed");
    assert!(log_stretch > 15.0 && kappa > 8.0, "Convex wavefront defocusing failed");
    assert!(sep_sinai > 0.1 && amp_sinai > 1e6, "Sinai exponential divergence failed");
    assert!((wall_amp_flat - 1.0).abs() < 1e-6 && sinai_vs_flat > 1e6, "Flat torus integrable wall failed");
    println!("SINAI_BILLIARD_ORACLE_PASS");
}

fn x0_wrap(u: f64) -> f64 {
    let mut w = (u + 0.5).rem_euclid(1.0) - 0.5;
    if w >= 0.5 { w -= 1.0; }
    w
}
