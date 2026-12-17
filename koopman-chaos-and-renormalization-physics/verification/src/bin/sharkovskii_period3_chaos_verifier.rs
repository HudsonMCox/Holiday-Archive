fn f_iter(r: f64, mut x: f64, k: usize) -> f64 {
    for _ in 0..k { x = r * x * (1.0 - x); }
    x
}

fn find_root_bisect(r: f64, k: usize, mut lo: f64, mut hi: f64) -> f64 {
    let mut flo = f_iter(r, lo, k) - lo;
    for _ in 0..100 {
        let mid = 0.5 * (lo + hi);
        let fmid = f_iter(r, mid, k) - mid;
        if (flo > 0.0) == (fmid > 0.0) {
            lo = mid;
            flo = fmid;
        } else {
            hi = mid;
        }
    }
    0.5 * (lo + hi)
}

fn find_minimal_orbit(r: f64, p: usize) -> Option<(f64, f64)> {
    let n = 10000usize;
    let mut prev_x = 0.001_f64;
    let mut prev_g = f_iter(r, prev_x, p) - prev_x;
    for i in 1..n {
        let x = 0.001 + 0.998 * (i as f64) / (n as f64);
        let g = f_iter(r, x, p) - x;
        if prev_g * g <= 0.0 {
            let root = find_root_bisect(r, p, prev_x, x);
            // Check minimal period: not fixed by any proper divisor of p
            let mut proper_div = false;
            for d in 1..p {
                if p % d == 0 && (f_iter(r, root, d) - root).abs() < 1e-5 {
                    proper_div = true;
                    break;
                }
            }
            if !proper_div {
                let res = (f_iter(r, root, p) - root).abs();
                return Some((root, res));
            }
        }
        prev_x = x;
        prev_g = g;
    }
    None
}

fn main() {
    // 1. Sharkovskii / Li-Yorke "Period 3 Implies Chaos" at r = 3.835 (inside period-3 window!):
    // Period 3 exists => ALL periods p = 1, 2, 3, 4, 5 MUST coexist simultaneously!
    let r_p3 = 3.835_f64;
    let mut max_orbit_res = 0.0_f64;
    let mut periods_found = 0usize;
    for p in 1..=5usize {
        if let Some((_x0, res)) = find_minimal_orbit(r_p3, p) {
            periods_found += 1;
            if res > max_orbit_res { max_orbit_res = res; }
        }
    }

    // 2. Honest Failure Wall: Sub-chaotic period-2 regime r = 3.2 < r_inf = 3.5699456...
    // Period-1 and Period-2 exist, yet ZERO Period-3 orbits exist (Sharkovskii reverse hierarchy!)
    let r_p2 = 3.2_f64;
    let p2_has_1 = find_minimal_orbit(r_p2, 1).is_some() as usize;
    let p2_has_2 = find_minimal_orbit(r_p2, 2).is_some() as usize;
    let p2_has_3 = find_minimal_orbit(r_p2, 3).is_some() as usize;

    // Also measure minimum distance of f^3(x) - x from 0 outside the two fixed points 0 and 1 - 1/r
    let x_fix = 1.0 - 1.0 / r_p2; // 0.6875
    let mut wall_min_p3_gap = f64::INFINITY;
    for i in 1..4000usize {
        let x = (i as f64) / 4000.0;
        if x > 0.05 && (x - x_fix).abs() > 0.05 {
            let g = (f_iter(r_p2, x, 3) - x).abs();
            if g < wall_min_p3_gap { wall_min_p3_gap = g; }
        }
    }

    println!(
        "SHARKOVSKII_ORACLE: r3835_periods={}/5 max_res={:.3e} wall_r32_has=[p1={},p2={},p3={}] wall_p3_gap={:.6}",
        periods_found, max_orbit_res, p2_has_1, p2_has_2, p2_has_3, wall_min_p3_gap
    );

    assert_eq!(periods_found, 5);
    assert!(max_orbit_res < 1e-13);
    assert_eq!(p2_has_1, 1);
    assert_eq!(p2_has_2, 1);
    assert_eq!(p2_has_3, 0);
    assert!(wall_min_p3_gap > 0.03);
    println!("SHARKOVSKII_PERIOD3_CHAOS_ORACLE_PASS");
}
