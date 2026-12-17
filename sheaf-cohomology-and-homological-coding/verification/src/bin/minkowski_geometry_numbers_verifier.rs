// Pure-Rust exact numerical oracle for Wave-16 Batch 2 (Suite 177):
// Minkowski Convex Body Theorem, Gauss 2D Lattice Reduction (Hermite gamma_2) & Sharp Boundary Wall
// Zero external crates; compiles with `rustc -O`.

fn norm2(v: [f64; 2]) -> f64 {
    v[0] * v[0] + v[1] * v[1]
}

fn dot(u: [f64; 2], v: [f64; 2]) -> f64 {
    u[0] * v[0] + u[1] * v[1]
}

// Gauss-Lagrange exact 2D shortest vector lattice reduction
fn gauss_reduce(mut u: [f64; 2], mut v: [f64; 2]) -> ([f64; 2], [f64; 2]) {
    if norm2(v) < norm2(u) {
        std::mem::swap(&mut u, &mut v);
    }
    loop {
        let mu = (dot(u, v) / norm2(u)).round();
        let r = [v[0] - mu * u[0], v[1] - mu * u[1]];
        if norm2(r) >= norm2(u) - 1e-12 {
            return (u, r);
        }
        v = u;
        u = r;
    }
}

fn main() {
    // 1. Hexagonal A_2 lattice achieves the sharp 2D Hermite constant gamma_2 = 2 / sqrt(3) = 1.15470054!
    // Basis b1 = (1, 0), b2 = (1/2, sqrt(3)/2), det(A_2) = sqrt(3)/2, shortest vector lambda_1 = 1
    // => lambda_1^2 / det = 2 / sqrt(3) == gamma_2!
    let a2_b1 = [1.0_f64, 0.0];
    let a2_b2 = [0.5_f64, 3.0_f64.sqrt() / 2.0];
    let det_a2 = (a2_b1[0] * a2_b2[1] - a2_b1[1] * a2_b2[0]).abs();
    let gamma2_exact = 2.0 / 3.0_f64.sqrt();
    let a2_ratio = norm2(a2_b1) / det_a2;
    let a2_hermite_err = (a2_ratio - gamma2_exact).abs();

    // 2. Test Gauss 2D reduction across 25 sheared unimodular/general lattices:
    // Every reduced shortest vector MUST satisfy lambda_1^2 / det(L) <= gamma_2 = 2/sqrt(3) (Minkowski / Hermite bound)
    // AND lie inside Minkowski's ball of radius sqrt(4 * det / pi) (since pi * r^2 = 4 * det)!
    let mut hermite_viol = 0usize;
    let mut minkowski_viol = 0usize;
    let mut max_hermite_ratio = 0.0_f64;
    for k in 1..=25 {
        let kf = k as f64;
        // Heavily sheared basis with unimodular transform [[1, k], [2, 2k+1]] applied to (1, 0.2*sin(k))
        let u0 = [1.0 + 3.0 * kf, 0.7 * kf + 0.3 * kf.sin()];
        let v0 = [2.0 + 6.0 * kf + 0.4, 1.4 * kf + 0.6 * kf.sin() + 1.1];
        let det = (u0[0] * v0[1] - u0[1] * v0[0]).abs();
        let (s1, _) = gauss_reduce(u0, v0);
        let ratio = norm2(s1) / det;
        if ratio > gamma2_exact + 1e-11 {
            hermite_viol += 1;
        }
        // Minkowski disk bound: pi * R^2 > 4 * det => lambda_1^2 <= (4 / pi) * det
        if norm2(s1) > (4.0 / std::f64::consts::PI) * det + 1e-11 {
            minkowski_viol += 1;
        }
        max_hermite_ratio = max_hermite_ratio.max(ratio);
    }

    // 3. Honest Failure Wall: Sharpness of Minkowski's 2^n Threshold!
    // On Z^2 (det = 1), the open square K = (-1, 1)^2 has volume EXACTLY 2^2 * det = 4.0,
    // YET contains ZERO non-zero integer lattice points!
    let mut nonzero_inside_open_cube = 0usize;
    for x in -3_i32..=3 {
        for y in -3_i32..=3 {
            if (x != 0 || y != 0) && x.abs() < 1 && y.abs() < 1 {
                nonzero_inside_open_cube += 1;
            }
        }
    }
    // Enlarging by eps = 0.01 to (-1.01, 1.01)^2 (vol = 4.0804 > 4) immediately captures 8 non-zero lattice points!
    let mut nonzero_inside_enlarged = 0usize;
    for x in -3_i32..=3 {
        for y in -3_i32..=3 {
            if (x != 0 || y != 0) && (x as f64).abs() < 1.01 && (y as f64).abs() < 1.01 {
                nonzero_inside_enlarged += 1;
            }
        }
    }

    assert!(a2_hermite_err < 1e-15, "a2_hermite_err={}", a2_hermite_err);
    assert_eq!(hermite_viol, 0);
    assert_eq!(minkowski_viol, 0);
    assert_eq!(nonzero_inside_open_cube, 0);
    assert_eq!(nonzero_inside_enlarged, 8);

    println!(
        "MINKOWSKI_GEOMETRY_NUMBERS_ORACLE PASS | gamma2={:.8} a2_hermite_err={:.3e} hermite_viol={}/25 minkowski_viol={}/25 max_ratio={:.6} | WALL_SHARP_BOUNDARY open_cube_pts={} enlarged_pts={}",
        gamma2_exact, a2_hermite_err, hermite_viol, minkowski_viol, max_hermite_ratio, nonzero_inside_open_cube, nonzero_inside_enlarged
    );
}
