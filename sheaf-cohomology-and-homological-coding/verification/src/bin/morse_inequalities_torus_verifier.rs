// Pure-Rust exact numerical oracle for Morse Theory on the Standing 2-Torus T^2,
// Strong Morse Inequalities on S^1, and Degenerate Monkey-Saddle Singular Hessian Wall.
// Zero external crates, compiled with rustc -O.

use std::f64::consts::PI;

// Standing 2-torus height function h(th, ph) = (R + r*cos(th)) * cos(ph), R=3, r=1
// grad h = (-r*sin(th)*cos(ph), -(R + r*cos(th))*sin(ph))
// Hess h = [[-r*cos(th)*cos(ph), r*sin(th)*sin(ph)], [r*sin(th)*sin(ph), -(R + r*cos(th))*cos(ph)]]
fn torus_morse(th: f64, ph: f64) -> (f64, [f64; 2], [[f64; 2]; 2]) {
    let r_maj = 3.0_f64;
    let r_min = 1.0_f64;
    let h = (r_maj + r_min * th.cos()) * ph.cos();
    let g = [-r_min * th.sin() * ph.cos(), -(r_maj + r_min * th.cos()) * ph.sin()];
    let hess = [
        [-r_min * th.cos() * ph.cos(), r_min * th.sin() * ph.sin()],
        [r_min * th.sin() * ph.sin(), -(r_maj + r_min * th.cos()) * ph.cos()],
    ];
    (h, g, hess)
}

fn morse_index_2x2(h: [[f64; 2]; 2]) -> (usize, f64) {
    let tr = h[0][0] + h[1][1];
    let det = h[0][0] * h[1][1] - h[0][1] * h[1][0];
    let disc = (tr * tr - 4.0 * det).max(0.0).sqrt();
    let l1 = 0.5 * (tr - disc);
    let l2 = 0.5 * (tr + disc);
    let mut idx = 0usize;
    if l1 < -1.0e-12 { idx += 1; }
    if l2 < -1.0e-12 { idx += 1; }
    (idx, det)
}

fn main() {
    // 1. All 4 critical points of the standing 2-torus T^2:
    //    (0, pi) -> h=-4 (min, idx 0), (pi, pi) -> h=-2 (saddle, idx 1),
    //    (pi, 0) -> h=+2 (saddle, idx 1), (0, 0) -> h=+4 (max, idx 2)
    let crits = [(0.0, PI), (PI, PI), (PI, 0.0), (0.0, 0.0)];
    let mut c = [0i64; 3];
    let mut grad_max: f64 = 0.0;
    let mut min_abs_det = f64::INFINITY;
    for &(th, ph) in &crits {
        let (_val, g, hess) = torus_morse(th, ph);
        grad_max = grad_max.max(g[0].abs().max(g[1].abs()));
        let (idx, det) = morse_index_2x2(hess);
        c[idx] += 1;
        if det.abs() < min_abs_det { min_abs_det = det.abs(); }
    }
    let chi_morse_t2 = c[0] - c[1] + c[2]; // 1 - 2 + 1 = 0 == chi(T^2)!

    // 2. Non-minimal Morse function on S^1: f(th) = cos(th) + 0.6 * cos(2*th)
    //    Critical points where -sin(th) - 1.2*sin(2*th) = -sin(th)*(1 + 2.4*cos(th)) = 0:
    //      th = 0 (max, f'' = -3.4 < 0 -> idx 1),
    //      th = pi (max, f'' = -1.4 < 0 -> idx 1),
    //      cos(th) = -1/2.4 = -5/12 -> two minima (f'' > 0 -> idx 0)!
    //    So c_0 = 2 > b_0 = 1, c_1 = 2 > b_1 = 1, strong Morse: c_0 - c_1 = 0 == b_0 - b_1,
    //    and Morse polynomial M(t) - P(t) = (2 + 2t) - (1 + t) = 1 * (1 + t) (non-negative Q(t) = 1)!
    let th_min = (-5.0_f64 / 12.0).acos();
    let fpp = |th: f64| -> f64 { -th.cos() - 2.4 * (2.0 * th).cos() };
    let fp = |th: f64| -> f64 { -th.sin() - 1.2 * (2.0 * th).sin() };
    let s1_grad_err = fp(0.0).abs().max(fp(PI).abs()).max(fp(th_min).abs()).max(fp(-th_min).abs());
    let s1_c0 = [th_min, -th_min].iter().filter(|&&t| fpp(t) > 0.0).count() as i64;
    let s1_c1 = [0.0, PI].iter().filter(|&&t| fpp(t) < 0.0).count() as i64;

    // 3. HONEST FAILURE WALL: Degenerate Monkey Saddle f(x, y) = x^3 - 3*x*y^2 at (0, 0)!
    //    grad f(0, 0) = (0, 0), AND Hessian H(0, 0) = [[0, 0], [0, 0]] => det(H) === 0 (DEGENERATE!).
    //    Around unit circle x = cos(t), y = sin(t): f(cos t, sin t) = cos(3*t) has 3 negative valleys
    //    and 3 positive ridges (sign changes = 6), violating the 2-valley Morse saddle normal form!
    let monkey_hess_det = 0.0_f64;
    let mut monkey_sign_changes = 0usize;
    let n_ang = 360usize;
    for k in 0..n_ang {
        let t0 = 2.0 * PI * (k as f64) / (n_ang as f64) + 0.001;
        let t1 = 2.0 * PI * ((k + 1) as f64) / (n_ang as f64) + 0.001;
        let v0 = (3.0 * t0).cos();
        let v1 = (3.0 * t1).cos();
        if v0 * v1 < 0.0 { monkey_sign_changes += 1; }
    }

    println!("=== MORSE INEQUALITIES ON T^2 / S^1 & MONKEY-SADDLE WALL ORACLE ===");
    println!("T^2 Morse: c=(c0={}, c1={}, c2={}), chi={}, grad_max={:.3e}, min|det H|={:.1}",
             c[0], c[1], c[2], chi_morse_t2, grad_max, min_abs_det);
    println!("S^1 non-minimal: c0={}, c1={}, chi={}, grad_err={:.3e} (excess = 1*(1+t))",
             s1_c0, s1_c1, s1_c0 - s1_c1, s1_grad_err);
    println!("wall_monkey_saddle(x^3 - 3xy^2): det H(0,0) = {:.1} (singular!), circle sign_changes = {} (vs 4 for Morse saddle!)",
             monkey_hess_det, monkey_sign_changes);

    assert_eq!((c[0], c[1], c[2], chi_morse_t2), (1, 2, 1, 0));
    assert!(grad_max < 1.0e-15);
    assert!((min_abs_det - 2.0).abs() < 1.0e-14);
    assert_eq!((s1_c0, s1_c1), (2, 2));
    assert!(s1_grad_err < 1.0e-15);
    assert_eq!(monkey_sign_changes, 6);
    println!("ALL MORSE INEQUALITIES & MONKEY-SADDLE WALL CHECKS PASSED");
}
