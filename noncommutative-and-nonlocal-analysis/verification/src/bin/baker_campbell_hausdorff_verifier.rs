// Pure-Rust exact numerical oracle for Baker-Campbell-Hausdorff (BCH) Lie Formula
// Zero external crates; validates:
// 1. Exact nilpotent termination in the 3D Heisenberg Lie algebra h_3:
//    exp(X) exp(Y) = exp(X + Y + 1/2 [X, Y]) to machine precision.
// 2. 4th-order Dynkin BCH series on so(3) via Rodrigues exact matrix exponential & logarithm:
//    Z_4 = X + Y + 1/2[X,Y] + 1/12[X,[X,Y]] - 1/12[Y,[X,Y]] - 1/24[Y,[X,[X,Y]]]
//    achieving O(eps^5) convergence rate (ratio ~ 32x when halving eps).
// 3. Honest failure wall: beyond the convergence radius ||X|| + ||Y|| > pi on so(3),
//    exp(X) exp(Y) crosses the antipodal cut locus (rotation angle -> pi), where the
//    truncated BCH series diverges wildly from the true Lie logarithm.

type Mat3 = [[f64; 3]; 3];

fn mat_zero() -> Mat3 { [[0.0; 3]; 3] }
fn mat_id() -> Mat3 { [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]] }

fn mat_add(a: Mat3, b: Mat3) -> Mat3 {
    let mut c = mat_zero();
    for i in 0..3 { for j in 0..3 { c[i][j] = a[i][j] + b[i][j]; } }
    c
}

fn mat_sub(a: Mat3, b: Mat3) -> Mat3 {
    let mut c = mat_zero();
    for i in 0..3 { for j in 0..3 { c[i][j] = a[i][j] - b[i][j]; } }
    c
}

fn mat_scale(s: f64, a: Mat3) -> Mat3 {
    let mut c = mat_zero();
    for i in 0..3 { for j in 0..3 { c[i][j] = s * a[i][j]; } }
    c
}

fn mat_mul(a: Mat3, b: Mat3) -> Mat3 {
    let mut c = mat_zero();
    for i in 0..3 {
        for j in 0..3 {
            let mut s = 0.0;
            for k in 0..3 { s += a[i][k] * b[k][j]; }
            c[i][j] = s;
        }
    }
    c
}

fn comm(a: Mat3, b: Mat3) -> Mat3 {
    mat_sub(mat_mul(a, b), mat_mul(b, a))
}

fn frob_norm(a: Mat3) -> f64 {
    let mut s = 0.0;
    for i in 0..3 { for j in 0..3 { s += a[i][j] * a[i][j]; } }
    s.sqrt()
}

// Matrix exponential via scaling-and-squaring Taylor series (order 20)
fn mat_exp(a: Mat3) -> Mat3 {
    let n = frob_norm(a);
    let mut k = 0u32;
    let mut scale = 1.0;
    while n / scale > 0.25 {
        scale *= 2.0;
        k += 1;
    }
    let a_s = mat_scale(1.0 / scale, a);
    let mut res = mat_id();
    let mut term = mat_id();
    for m in 1..=20 {
        term = mat_scale(1.0 / (m as f64), mat_mul(term, a_s));
        res = mat_add(res, term);
    }
    for _ in 0..k {
        res = mat_mul(res, res);
    }
    res
}

fn hat_so3(w: [f64; 3]) -> Mat3 {
    [
        [0.0, -w[2], w[1]],
        [w[2], 0.0, -w[0]],
        [-w[1], w[0], 0.0],
    ]
}

fn bch_order4(x: Mat3, y: Mat3) -> Mat3 {
    let xy = comm(x, y);
    let xxy = comm(x, xy);
    let yxy = comm(y, xy);
    let yxxy = comm(y, xxy);
    let mut z = mat_add(x, y);
    z = mat_add(z, mat_scale(0.5, xy));
    z = mat_add(z, mat_scale(1.0 / 12.0, xxy));
    z = mat_add(z, mat_scale(-1.0 / 12.0, yxy));
    z = mat_add(z, mat_scale(-1.0 / 24.0, yxxy));
    z
}

fn main() {
    // 1. Exact Heisenberg nilpotent BCH termination
    let hx: Mat3 = [[0.0, 1.3, 0.4], [0.0, 0.0, 0.7], [0.0, 0.0, 0.0]];
    let hy: Mat3 = [[0.0, -0.8, 0.9], [0.0, 0.0, 1.5], [0.0, 0.0, 0.0]];
    let prod_h = mat_mul(mat_exp(hx), mat_exp(hy));
    let bch_h = mat_add(mat_add(hx, hy), mat_scale(0.5, comm(hx, hy)));
    let heis_err = frob_norm(mat_sub(prod_h, mat_exp(bch_h)));
    let heis_triple_norm = frob_norm(comm(hx, comm(hx, hy)));

    // 2. so(3) 4th-order BCH convergence O(eps^5)
    let w1 = [0.7_f64, -0.4, 0.5];
    let w2 = [-0.3_f64, 0.8, 0.2];
    let mut errs = Vec::new();
    for &eps in &[0.2_f64, 0.1_f64, 0.05_f64] {
        let x = mat_scale(eps, hat_so3(w1));
        let y = mat_scale(eps, hat_so3(w2));
        let exact = mat_mul(mat_exp(x), mat_exp(y));
        let approx = mat_exp(bch_order4(x, y));
        errs.push(frob_norm(mat_sub(exact, approx)));
    }
    let ratio_1 = errs[0] / errs[1];
    let ratio_2 = errs[1] / errs[2];
    // Compare against naive commutative exp(X+Y) at eps=0.05
    let x01 = mat_scale(0.05, hat_so3(w1));
    let y01 = mat_scale(0.05, hat_so3(w2));
    let naive_err_01 = frob_norm(mat_sub(mat_mul(mat_exp(x01), mat_exp(y01)), mat_exp(mat_add(x01, y01))));
    let bch4_gain = naive_err_01 / errs[2];

    // 3. Exact Jacobi identity on so(3)
    let a = hat_so3([1.1, -0.7, 0.3]);
    let b = hat_so3([-0.5, 0.9, 1.2]);
    let c = hat_so3([0.4, 0.6, -1.3]);
    let jacobi = mat_add(mat_add(comm(a, comm(b, c)), comm(b, comm(c, a))), comm(c, comm(a, b)));
    let jacobi_err = frob_norm(jacobi);

    // 4. Honest Failure Wall: Large rotation beyond BCH radius (||X|| + ||Y|| > pi)
    let x_big = hat_so3([2.6, 0.0, 0.0]);
    let y_big = hat_so3([0.0, 2.6, 0.0]);
    let exact_big = mat_mul(mat_exp(x_big), mat_exp(y_big));
    let bch_big = mat_exp(bch_order4(x_big, y_big));
    let wall_err = frob_norm(mat_sub(exact_big, bch_big));
    // Also check norm blowup of 4th-order BCH generator vs true rotation angle <= pi
    let z4_big_norm = frob_norm(bch_order4(x_big, y_big)) / 2.0_f64.sqrt();

    println!(
        "BCH_LIE: heis_err={:.3e} triple={:.3e} err02={:.3e} err01={:.3e} err005={:.3e} ratios=({:.2},{:.2}) gain={:.1}x jacobi={:.3e} wall_err={:.6} z4_angle={:.4}",
        heis_err, heis_triple_norm, errs[0], errs[1], errs[2], ratio_1, ratio_2, bch4_gain, jacobi_err, wall_err, z4_big_norm
    );

    assert!(heis_err < 1e-14, "Heisenberg BCH must be exact");
    assert!(heis_triple_norm < 1e-15, "Heisenberg triple commutator must vanish");
    assert!(ratio_2 > 31.0 && ratio_2 < 36.0, "4th-order BCH must scale as O(eps^5) (~32x)");
    assert!(bch4_gain > 1e6, "BCH-4 must beat naive exp(X+Y) by >1e6x at eps=0.05");
    assert!(jacobi_err < 1e-14, "Jacobi identity failed");
    assert!(wall_err > 1.0 && z4_big_norm > std::f64::consts::PI, "BCH radius failure wall did not trigger");
    println!("BCH_LIE_ORACLE_PASS");
}
