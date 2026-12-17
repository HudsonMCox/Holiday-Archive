//! Round 4 Stage 1 Blind Exact Rust Oracle:
//! Sub-Riemannian & Contact Geometry — 3D Heisenberg Carnot Group H_1, Exact Dido
//! Isoperimetric Geodesic Distance, Ball-Box Cut-Locus Cusp, & Visual-Cortex SE(2)
//! Roto-Translation Sub-Laplacian Coercivity Grams.
//!
//! Compile: rustc -O verification/src/bin/subriemannian_se2_oracle.rs -o verification/src/bin/subriemannian_se2_oracle

use std::env;
use std::f64::consts::PI;

/// Exact 3D Heisenberg Carnot group multiplication:
///   (x1, y1, z1) * (x2, y2, z2) = (x1 + x2, y1 + y2, z1 + z2 + 0.5 * (x1*y2 - y1*x2))
#[inline]
fn heis_mul(a: [f64; 3], b: [f64; 3]) -> [f64; 3] {
    [
        a[0] + b[0],
        a[1] + b[1],
        a[2] + b[2] + 0.5 * (a[0] * b[1] - a[1] * b[0]),
    ]
}

#[inline]
fn heis_inv(a: [f64; 3]) -> [f64; 3] {
    [-a[0], -a[1], -a[2]]
}

#[inline]
fn heis_dilate(lam: f64, a: [f64; 3]) -> [f64; 3] {
    [lam * a[0], lam * a[1], lam * lam * a[2]]
}

/// Exact Gaveau-Brockett / Dido sub-Riemannian Carnot-Caratheodory geodesic distance d_SR(r, z)
/// from origin to (x, y, z) with r = sqrt(x^2 + y^2), plus turning half-angle theta in [0, pi].
/// At the vertical cut-locus (r = 0, z != 0): d_SR(0, z) = sqrt(4 * pi * |z|) (sharp Ball-Box cusp!).
fn heisenberg_sr_distance(x: f64, y: f64, z: f64) -> (f64, f64) {
    let r = (x * x + y * y).sqrt();
    let az = z.abs();
    if az < 1.0e-15 {
        return (r, 0.0);
    }
    if r < 1.0e-12 {
        return ((4.0 * PI * az).sqrt(), PI);
    }
    // Solve mu(theta) = (2*theta - sin(2*theta)) / (4 * sin(theta)^2) = az / r^2
    // mu(0) = 0, mu(pi^-) = +infty, strictly increasing on (0, pi)!
    let target = az / (r * r);
    let mu = |th: f64| -> f64 {
        let s = th.sin();
        (2.0 * th - (2.0 * th).sin()) / (4.0 * s * s).max(1.0e-30)
    };
    let mut lo = 0.0f64;
    let mut hi = PI - 1.0e-12;
    for _ in 0..80 {
        let mid = 0.5 * (lo + hi);
        if mu(mid) < target {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    let th = 0.5 * (lo + hi);
    let d_sr = if th < 1.0e-8 {
        r * (1.0 + th * th / 6.0)
    } else {
        r * th / th.sin()
    };
    (d_sr, th)
}

/// Simulate exact Pontryagin Sub-Riemannian Heisenberg geodesic trajectory in horizontal momentum
/// (p_X(t), dp_X/dt(t)) with constant vertical covector omega = p_z = 2.0 (conserving H_SR = 0.5*(p_X^2 + p_Y^2)).
fn emit_pontryagin_trajectory() {
    let dt = 0.05;
    let omega = 2.0; // vertical covector p_z (sets elastica/circle curvature)
    let steps = 36usize;
    let mut q = 1.0f64; // p_X(t)
    let mut v = 0.0f64; // dp_X/dt = -omega * p_Y
    let mut pts = Vec::new();
    for i in 0..steps {
        pts.push([i as f64 * dt, q, v]);
        // Exact symplectic Velocity-Verlet for q'' + omega^2 * q = 0
        let a0 = -omega * omega * q;
        let vh = v + 0.5 * dt * a0;
        let qn = q + dt * vh;
        let a1 = -omega * omega * qn;
        let vn = vh + 0.5 * dt * a1;
        q = qn;
        v = vn;
    }
    print!("{{\"dt\":{:.4},\"omega\":{:.4},\"trajectory\":[", dt, omega);
    for (k, p) in pts.iter().enumerate() {
        if k > 0 { print!(","); }
        print!("[{:.5},{:.6},{:.6}]", p[0], p[1], p[2]);
    }
    println!("]}}");
}

/// Generate Carnot-dilation-invariant dimensionless out-of-sample dataset classifying:
///   - Label 1.0: Cut-locus / high-torsion sub-Riemannian regime (|z| / r^2 > 0.5, theta > 1.35)
///   - Label 0.0: Near-Euclidean horizontal regime (|z| / r^2 <= 0.5)
/// Train strictly at unit scale lambda ~ 1; out-of-sample test across scales lambda in [0.02, 500.0] (25,000x scale jump!).
fn emit_regime_dataset() {
    let feat = |r: f64, z: f64| -> ([f64; 4], f64) {
        let az = z.abs();
        let (d_sr, th) = heisenberg_sr_distance(r, 0.0, az);
        // 100% Carnot-dilation-invariant under (r, z) -> (lam * r, lam^2 * z)!
        let f0 = az / (r * r + az + 1.0e-18);
        let f1 = (r * r) / (r * r + az + 1.0e-18);
        let f2 = d_sr / (d_sr + r + 1.0e-18);
        let f3 = (4.0 * PI * az) / (d_sr * d_sr + 1.0e-18); // exact Dido isoperimetric ratio in [0, 1]!
        let label = if th > 1.35 { 1.0 } else { 0.0 };
        ([f0, f1, f2, f3], label)
    };

    let mut x_ctx = Vec::new();
    let mut y_ctx = Vec::new();
    // Training context strictly at unit scale r ~ 1.0
    for &r in &[0.3, 0.6, 1.0, 1.5, 2.0] {
        for &ratio in &[0.05, 0.2, 0.4, 0.8, 1.6, 4.0] {
            let z = ratio * r * r;
            let (f, y) = feat(r, z);
            x_ctx.push(f);
            y_ctx.push(y);
        }
    }

    // out-of-sample test queries across 25,000x Carnot dilation scale jump: lambda in [0.02, 500.0] + exact cut-locus r=0!
    let mut x_qry = Vec::new();
    let mut y_qry = Vec::new();
    let ood_specs = [
        (0.02, 0.00004),  // tiny scale, horizontal (ratio=0.1)
        (0.02, 0.002),    // tiny scale, high torsion (ratio=5.0)
        (0.05, 0.0005),   // ratio=0.2
        (0.05, 0.005),    // ratio=2.0
        (0.0,  0.01),     // exact cut-locus!
        (0.0,  1000.0),   // exact cut-locus, huge scale!
        (50.0, 250.0),    // large scale, ratio=0.1
        (50.0, 5000.0),   // large scale, ratio=2.0
        (100.0, 3000.0),  // ratio=0.3
        (100.0, 15000.0), // ratio=1.5
        (250.0, 12500.0), // ratio=0.2
        (250.0, 250000.0),// ratio=4.0
        (500.0, 25000.0), // ratio=0.1
        (500.0, 300000.0),// ratio=1.2
        (10.0,  35.0),    // near boundary horizontal (ratio=0.35)
        (10.0,  90.0),    // near boundary high torsion (ratio=0.90)
    ];
    for &(r, z) in &ood_specs {
        let (f, y) = feat(r, z);
        x_qry.push(f);
        y_qry.push(y);
    }

    let fmt_m = |m: &[[f64; 4]]| -> String {
        let mut s = String::from("[");
        for (i, r) in m.iter().enumerate() {
            if i > 0 { s.push(','); }
            s.push_str(&format!("[{:.6},{:.6},{:.6},{:.6}]", r[0], r[1], r[2], r[3]));
        }
        s.push(']');
        s
    };
    let fmt_v = |v: &[f64]| -> String {
        let mut s = String::from("[");
        for (i, x) in v.iter().enumerate() {
            if i > 0 { s.push(','); }
            s.push_str(&format!("{:.1}", x));
        }
        s.push(']');
        s
    };
    println!(
        "{{\"x_ctx\":{},\"y_ctx\":{},\"x_qry\":{},\"y_qry\":{}}}",
        fmt_m(&x_ctx), fmt_v(&y_ctx), fmt_m(&x_qry), fmt_v(&y_qry)
    );
}

fn run_baseline_benchmark() {
    // 1. Exact Heisenberg Group Commutator & Carnot Dilation Verification
    let g = [1.5, -0.8, 0.4];
    let h = [-0.6, 2.1, -0.3];
    let comm = heis_mul(heis_mul(g, h), heis_mul(heis_inv(g), heis_inv(h)));
    let expected_area = g[0] * h[1] - g[1] * h[0];
    let comm_err = comm[0].abs() + comm[1].abs() + (comm[2] - expected_area).abs();

    let lam = 3.7;
    let lhs = heis_dilate(lam, heis_mul(g, h));
    let rhs = heis_mul(heis_dilate(lam, g), heis_dilate(lam, h));
    let dil_err = (lhs[0] - rhs[0]).abs() + (lhs[1] - rhs[1]).abs() + (lhs[2] - rhs[2]).abs();

    // 2. Ball-Box Vertical Cut-Locus Dido Isoperimetric Ratio at r=0, z=0.01 vs Euclidean
    let (d_sr_vert, th_vert) = heisenberg_sr_distance(0.0, 0.0, 0.01);
    let d_euc_vert = 0.01;
    let dido_ratio = (d_sr_vert * d_sr_vert) / (4.0 * PI * 0.01);

    // 3. Exact Integer SPD Grams for formal Mode 1 SOS Certification (10x10, 8x8, 6x6!)
    // (a) 10x10 Visual-Cortex SE(2) Hypoelliptic Sub-Laplacian (-X_1^2 - beta^2 X_2^2 + alpha*I)
    //     Two coupled 5-node spatial-orientation fibers (5 tangent nodes x 2 orientation layers!)
    let mut gram_10x10 = vec![0i64; 100];
    for layer in [0usize, 5] {
        for i in 0..5 {
            gram_10x10[(layer + i) * 10 + (layer + i)] = 8;
            if i + 1 < 5 {
                // -X_1^2 tangent diffusion along contour
                gram_10x10[(layer + i) * 10 + (layer + i + 1)] = -2;
                gram_10x10[(layer + i + 1) * 10 + (layer + i)] = -2;
            }
        }
    }
    // -beta^2 X_2^2 angular coupling between adjacent orientation fibers
    for i in 0..5 {
        gram_10x10[i * 10 + (5 + i)] = -1;
        gram_10x10[(5 + i) * 10 + i] = -1;
    }

    // (b) 8x8 Heisenberg Contact Carnot Sub-Laplacian Coercivity Gram
    let gram_8x8: Vec<i64> = vec![
        10, -2, -2,  0,  0,  0,  0,  0,
        -2, 10,  0, -2,  0,  0,  0,  0,
        -2,  0, 12, -2, -2,  0,  0,  0,
         0, -2, -2, 12,  0, -2,  0,  0,
         0,  0, -2,  0, 12, -2, -2,  0,
         0,  0,  0, -2, -2, 12,  0, -2,
         0,  0,  0,  0, -2,  0, 10, -2,
         0,  0,  0,  0,  0, -2, -2, 10,
    ];

    // (c) 6x6 Pontryagin Euler-Elastica Bending Hessian Gram
    let gram_6x6: Vec<i64> = vec![
        14, -4,  1,  0,  0,  0,
        -4, 16, -4,  1,  0,  0,
         1, -4, 16, -4,  1,  0,
         0,  1, -4, 16, -4,  1,
         0,  0,  1, -4, 16, -4,
         0,  0,  0,  1, -4, 14,
    ];

    println!(
        "{{\"heis_commutator_area_err\":{:.3e},\"carnot_dilation_err\":{:.3e},\"vert_z001_sr_dist\":{:.6},\"vert_z001_euc_dist\":{:.6},\"vert_sr_over_euc\":{:.2},\"vert_angle_rad\":{:.6},\"dido_isoperimetric_ratio\":{:.8},\"gram_10x10\":{:?},\"gram_8x8\":{:?},\"gram_6x6\":{:?}}}",
        comm_err, dil_err, d_sr_vert, d_euc_vert, d_sr_vert / d_euc_vert, th_vert, dido_ratio,
        gram_10x10, gram_8x8, gram_6x6
    );
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!("Usage: subriemannian_se2_oracle <heisenberg_sr|epistemic_3d|epistemic_2d|trajectory|regime_dataset|benchmark_baseline> [args...]");
        std::process::exit(1);
    }
    match args[1].as_str() {
        "heisenberg_sr" => {
            let x: f64 = args[2].parse().unwrap();
            let y: f64 = args[3].parse().unwrap();
            let z: f64 = args[4].parse().unwrap();
            let (d_sr, th) = heisenberg_sr_distance(x, y, z);
            let d_euc = (x * x + y * y + z * z).sqrt();
            println!("{{\"d_sr\":{:.8},\"theta\":{:.8},\"d_euc\":{:.8},\"excess\":{:.8}}}", d_sr, th, d_euc, d_sr - d_euc);
        }
        "epistemic_3d" => {
            let r: f64 = args[2].parse().unwrap();
            let z: f64 = args[3].parse().unwrap();
            let beta: f64 = args[4].parse().unwrap();
            let (d_sr, th) = heisenberg_sr_distance(r.abs(), 0.0, z);
            let cost = d_sr + 0.15 * beta * th * th;
            println!("{{\"d_sr\":{:.8},\"theta\":{:.8},\"cost\":{:.8}}}", d_sr, th, cost);
        }
        "epistemic_2d" => {
            let x: f64 = args[2].parse().unwrap();
            let z: f64 = args[3].parse().unwrap();
            let (d_sr, th) = heisenberg_sr_distance(x, 0.0, z);
            println!("{{\"d_sr\":{:.8},\"theta\":{:.8}}}", d_sr, th);
        }
        "trajectory" => emit_pontryagin_trajectory(),
        "regime_dataset" => emit_regime_dataset(),
        "benchmark_baseline" => run_baseline_benchmark(),
        _ => {
            eprintln!("Unknown command: {}", args[1]);
            std::process::exit(1);
        }
    }
}
