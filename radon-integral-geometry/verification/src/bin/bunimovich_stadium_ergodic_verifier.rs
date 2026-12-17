fn trace_stadium(a_half: f64, mut x: f64, mut y: f64, mut vx: f64, mut vy: f64, n_bounces: usize) -> (f64, f64, f64, f64, f64, f64) {
    // Stadium: straight top/bottom y = +-1 for x in [-a_half, a_half],
    // right semicircle centered at (a_half, 0) R=1, left semicircle centered at (-a_half, 0) R=1.
    // When a_half = 0, reduces to the integrable unit circle R=1!
    let mut max_spd_err = 0.0_f64;
    let mut max_ang_err = 0.0_f64;
    let j0 = x * vy - y * vx;
    let mut max_j_drift = 0.0_f64;

    for _ in 0..n_bounces {
        let mut best_t = f64::INFINITY;
        let mut nx = 0.0_f64;
        let mut ny = 0.0_f64;

        // 1. Top wall y = 1 (if a_half > 0)
        if a_half > 0.0 && vy > 1e-14 {
            let t = (1.0 - y) / vy;
            if t > 1e-11 && t < best_t {
                let xh = x + t * vx;
                if xh >= -a_half - 1e-12 && xh <= a_half + 1e-12 {
                    best_t = t; nx = 0.0; ny = -1.0;
                }
            }
        }
        // 2. Bottom wall y = -1
        if a_half > 0.0 && vy < -1e-14 {
            let t = (-1.0 - y) / vy;
            if t > 1e-11 && t < best_t {
                let xh = x + t * vx;
                if xh >= -a_half - 1e-12 && xh <= a_half + 1e-12 {
                    best_t = t; nx = 0.0; ny = 1.0;
                }
            }
        }
        // 3. Right semicircle (x - a_half)^2 + y^2 = 1, x >= a_half
        {
            let dx = x - a_half;
            let b = dx * vx + y * vy;
            let c = dx * dx + y * y - 1.0;
            let disc = b * b - c;
            if disc >= 0.0 {
                let sd = disc.sqrt();
                for &t in &[-b - sd, -b + sd] {
                    if t > 1e-11 && t < best_t {
                        let xh = x + t * vx;
                        let yh = y + t * vy;
                        if xh >= a_half - 1e-12 {
                            best_t = t;
                            nx = -(xh - a_half);
                            ny = -yh;
                        }
                    }
                }
            }
        }
        // 4. Left semicircle (x + a_half)^2 + y^2 = 1, x <= -a_half
        {
            let dx = x + a_half;
            let b = dx * vx + y * vy;
            let c = dx * dx + y * y - 1.0;
            let disc = b * b - c;
            if disc >= 0.0 {
                let sd = disc.sqrt();
                for &t in &[-b - sd, -b + sd] {
                    if t > 1e-11 && t < best_t {
                        let xh = x + t * vx;
                        let yh = y + t * vy;
                        if xh <= -a_half + 1e-12 {
                            best_t = t;
                            nx = -(xh + a_half);
                            ny = -yh;
                        }
                    }
                }
            }
        }

        x += best_t * vx;
        y += best_t * vy;
        let n_len = nx.hypot(ny);
        nx /= n_len;
        ny /= n_len;
        let dot_in = vx * nx + vy * ny;
        let nvx = vx - 2.0 * dot_in * nx;
        let nvy = vy - 2.0 * dot_in * ny;
        let dot_out = nvx * nx + nvy * ny;
        max_ang_err = max_ang_err.max((dot_in + dot_out).abs());
        vx = nvx;
        vy = nvy;
        max_spd_err = max_spd_err.max((vx.hypot(vy) - 1.0).abs());
        max_j_drift = max_j_drift.max(((x * vy - y * vx) - j0).abs());
    }
    (x, y, vx, vy, max_spd_err.max(max_ang_err), max_j_drift)
}

fn main() {
    let eps = 1e-7_f64;
    let ang1 = 0.61_f64;
    let ang2 = ang1 + eps;

    // 1. Bunimovich Stadium (a_half = 1.0, L = 2.0): defocusing chaos amplifies 1e-7 perturbation by > 1e6x in 25 bounces!
    let (x1, y1, vx1, vy1, iso_err_s, _) = trace_stadium(1.0, 0.2, 0.3, ang1.cos(), ang1.sin(), 25);
    let (x2, y2, vx2, vy2, _, _) = trace_stadium(1.0, 0.2, 0.3, ang2.cos(), ang2.sin(), 25);
    let sep_stadium = ((x1 - x2).powi(2) + (y1 - y2).powi(2) + (vx1 - vx2).powi(2) + (vy1 - vy2).powi(2)).sqrt();
    let amp_stadium = sep_stadium / eps;

    // 2. Honest Failure Wall: Integrable Circle Billiard (a_half = 0.0, L = 0):
    // Angular momentum J = x*vy - y*vx is conserved identically (drift < 1e-13),
    // suppressing chaos to mild linear growth!
    let (cx1, cy1, cvx1, cvy1, iso_err_c, j_drift_c) = trace_stadium(0.0, 0.2, 0.3, ang1.cos(), ang1.sin(), 25);
    let (cx2, cy2, cvx2, cvy2, _, _) = trace_stadium(0.0, 0.2, 0.3, ang2.cos(), ang2.sin(), 25);
    let sep_circle = ((cx1 - cx2).powi(2) + (cy1 - cy2).powi(2) + (cvx1 - cvx2).powi(2) + (cvy1 - cvy2).powi(2)).sqrt();
    let amp_circle = sep_circle / eps;
    let chaos_ratio = amp_stadium / amp_circle;

    println!(
        "BUNIMOVICH_ORACLE: iso_s={:.3e} iso_c={:.3e} amp_stadium={:.2} amp_circle={:.2} chaos_ratio={:.2} wall_j_drift={:.3e}",
        iso_err_s, iso_err_c, amp_stadium, amp_circle, chaos_ratio, j_drift_c
    );

    assert!(iso_err_s < 1e-13);
    assert!(iso_err_c < 1e-13);
    assert!(amp_stadium > 1e6);
    assert!(amp_circle < 200.0);
    assert!(chaos_ratio > 1e4);
    assert!(j_drift_c < 1e-13);
    println!("BUNIMOVICH_STADIUM_ERGODIC_ORACLE_PASS");
}
