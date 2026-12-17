use std::f64::consts::PI;

fn map_t(x: [f64; 3]) -> [f64; 3] {
    // Nonlinear continuous self-map T: Delta^2 -> Delta^2
    let w0 = 0.2 + 0.5 * x[1] * x[1] + 0.3 * x[2];
    let w1 = 0.25 + 0.4 * x[2] * x[2] + 0.35 * x[0];
    let w2 = 0.15 + 0.45 * x[0] * x[0] + 0.4 * x[1];
    let s = w0 + w1 + w2;
    [w0 / s, w1 / s, w2 / s]
}

fn sperner_color(x: [f64; 3]) -> usize {
    // Standard Sperner coloring for Brouwer proof: first index i with x_i > 0 and T(x)_i <= x_i
    let tx = map_t(x);
    for i in 0..3 {
        if x[i] > 1e-15 && tx[i] <= x[i] + 1e-15 {
            return i;
        }
    }
    0
}

fn main() {
    // 1. Exact Sperner triangulation of 2-simplex Delta^2 (N = 32, 1024 elementary triangles)
    let n = 32usize;
    let mut color = vec![vec![0usize; n + 1]; n + 1];
    for i in 0..=n {
        for j in 0..=(n - i) {
            let k = n - i - j;
            let x = [(i as f64) / (n as f64), (j as f64) / (n as f64), (k as f64) / (n as f64)];
            color[i][j] = sperner_color(x);
        }
    }

    // Count panchromatic (0,1,2) triangles (both up-pointing and down-pointing)
    let mut rainbow = 0usize;
    let mut rainbow_center = [0.0_f64; 3];
    let is_rainbow = |a: usize, b: usize, c: usize| -> bool {
        (a != b) && (b != c) && (a != c)
    };
    for i in 0..n {
        for j in 0..(n - i) {
            if is_rainbow(color[i][j], color[i + 1][j], color[i][j + 1]) {
                rainbow += 1;
                let ci = (3 * i + 1) as f64 / (3.0 * n as f64);
                let cj = (3 * j + 1) as f64 / (3.0 * n as f64);
                rainbow_center = [ci, cj, 1.0 - ci - cj];
            }
            if i + j + 2 <= n && is_rainbow(color[i + 1][j], color[i][j + 1], color[i + 1][j + 1]) {
                rainbow += 1;
                let ci = (3 * i + 2) as f64 / (3.0 * n as f64);
                let cj = (3 * j + 2) as f64 / (3.0 * n as f64);
                rainbow_center = [ci, cj, 1.0 - ci - cj];
            }
        }
    }

    // Refine fixed point from Sperner rainbow triangle via damped iteration
    let mut x = rainbow_center;
    for _ in 0..400 {
        let tx = map_t(x);
        x = [0.5 * (x[0] + tx[0]), 0.5 * (x[1] + tx[1]), 0.5 * (x[2] + tx[2])];
    }
    let tx = map_t(x);
    let fp_res = ((tx[0] - x[0]).powi(2) + (tx[1] - x[1]).powi(2) + (tx[2] - x[2]).powi(2)).sqrt();
    let simplex_err = (x[0] + x[1] + x[2] - 1.0).abs();

    // 2. Honest Failure Wall: Non-convex punctured annulus 0.4 <= ||p|| <= 1.0
    // Continuous rotation by theta = pi/3 maps annulus into itself with ZERO fixed points:
    // ||R(p) - p|| = 2 sin(pi/6) ||p|| = ||p|| >= 0.4000 uniformly!
    let th = PI / 3.0;
    let mut wall_min_disp = f64::INFINITY;
    for ri in 0..=40 {
        let r = 0.4 + 0.6 * (ri as f64) / 40.0;
        for ai in 0..64 {
            let a = 2.0 * PI * (ai as f64) / 64.0;
            let px = r * a.cos();
            let py = r * a.sin();
            let qx = px * th.cos() - py * th.sin();
            let qy = px * th.sin() + py * th.cos();
            let d = (qx - px).hypot(qy - py);
            if d < wall_min_disp { wall_min_disp = d; }
        }
    }

    println!(
        "SCHAUDER_BROUWER_ORACLE: rainbow={} odd={} fp=[{:.6},{:.6},{:.6}] fp_res={:.3e} simp_err={:.3e} wall_annulus_min_disp={:.6}",
        rainbow, rainbow % 2, x[0], x[1], x[2], fp_res, simplex_err, wall_min_disp
    );

    assert_eq!(rainbow % 2, 1);
    assert!(fp_res < 1e-14);
    assert!(simplex_err < 1e-15);
    assert!((wall_min_disp - 0.4).abs() < 1e-14);
    println!("SCHAUDER_BROUWER_FIXED_PT_ORACLE_PASS");
}
