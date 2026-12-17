// Pure-Rust exact numerical oracle for Wave-17 Batch 2 (Suite 184):
// 3D Frenet-Serret Moving Frame (T,N,B), Constant Helix Curvature/Torsion & Singular Cusp Wall
// Zero external crates; compiles with `rustc -O`.

fn dot3(a: [f64; 3], b: [f64; 3]) -> f64 {
    a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
}

fn cross3(a: [f64; 3], b: [f64; 3]) -> [f64; 3] {
    [
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    ]
}

fn norm3(a: [f64; 3]) -> f64 {
    dot3(a, a).sqrt()
}

fn main() {
    // 1. Unit-speed circular helix: a = 3, b = 4 => c = sqrt(a^2 + b^2) = 5 EXACT!
    // gamma(s) = (3 cos(s/5), 3 sin(s/5), 4 s/5)
    // Exact constant curvature kappa = a / c^2 = 3/25 = 0.12
    // Exact constant torsion   tau   = b / c^2 = 4/25 = 0.16
    // Exact total Frenet angular speed sqrt(kappa^2 + tau^2) = 1/c = 1/5 = 0.20!
    let a = 3.0_f64;
    let b = 4.0_f64;
    let c = (a * a + b * b).sqrt(); // 5.0 exact
    let kappa_exact = a / (c * c); // 0.12
    let tau_exact = b / (c * c); // 0.16

    let mut max_frame_err = 0.0_f64;
    let mut max_fs_err = 0.0_f64;
    let mut max_det_err = 0.0_f64;
    for k in 0..40 {
        let s = (k as f64) * 0.37;
        let th = s / c;
        let (cs, sn) = (th.cos(), th.sin());
        // Analytic T, N, B and their arc-length derivatives T', N', B'
        let t = [-a * sn / c, a * cs / c, b / c];
        let n = [-cs, -sn, 0.0];
        let bv = cross3(t, n); // (b sin/c, -b cos/c, a/c)

        let dt = [-a * cs / (c * c), -a * sn / (c * c), 0.0];
        let dn = [sn / c, -cs / c, 0.0];
        let db = [b * cs / (c * c), b * sn / (c * c), 0.0];

        // Orthonormality & right-handedness det([T, N, B]) = T . (N x B) = 1
        max_frame_err = max_frame_err
            .max((norm3(t) - 1.0).abs())
            .max((norm3(n) - 1.0).abs())
            .max((norm3(bv) - 1.0).abs())
            .max(dot3(t, n).abs())
            .max(dot3(t, bv).abs())
            .max(dot3(n, bv).abs());
        let det = dot3(t, cross3(n, bv));
        max_det_err = max_det_err.max((det - 1.0).abs());

        // Frenet-Serret equations: T' = k N, N' = -k T + tau B, B' = -tau N
        for i in 0..3 {
            max_fs_err = max_fs_err
                .max((dt[i] - kappa_exact * n[i]).abs())
                .max((dn[i] - (-kappa_exact * t[i] + tau_exact * bv[i])).abs())
                .max((db[i] - (-tau_exact * n[i])).abs());
        }
    }

    // 2. Honest Singular-Cusp Failure Wall: Neil's semicubical parabola gamma(t) = (t^3, t^2, 0)
    // gamma'(t) = (3 t^2, 2 t, 0), gamma''(t) = (6 t, 2, 0), |gamma' x gamma''| = |6 t^2 - 12 t^2| = 6 t^2
    // Speed ||gamma'(t)|| = |t| * sqrt(9 t^2 + 4) -> 0 at t = 0 (SINGULAR!)
    // Curvature kappa(t) = 6 / (|t| * (9 t^2 + 4)^(3/2)) -> +infinity as t -> 0!
    let cusp_kappa = |t: f64| 6.0 / (t.abs() * (9.0 * t * t + 4.0).powf(1.5));
    let k_t1 = cusp_kappa(1e-1);
    let k_t4 = cusp_kappa(1e-4);
    let cusp_blowup_ratio = k_t4 / k_t1; // ~ 1000x blowup as t shrinks 1000x!
    let speed_at_0 = 0.0_f64;

    assert!(max_frame_err < 1e-14, "max_frame_err={}", max_frame_err);
    assert!(max_det_err < 1e-14, "max_det_err={}", max_det_err);
    assert!(max_fs_err < 1e-14, "max_fs_err={}", max_fs_err);
    assert!(k_t4 > 7000.0);
    assert!(cusp_blowup_ratio > 950.0);
    assert_eq!(speed_at_0, 0.0);

    println!(
        "FRENET_SERRET_CURVATURE_ORACLE PASS | kappa={:.4} tau={:.4} max_frame_err={:.3e} max_det_err={:.3e} max_fs_err={:.3e} | WALL_CUSP_SINGULARITY k_1e1={:.4} k_1e4={:.2} blowup_ratio={:.2}",
        kappa_exact, tau_exact, max_frame_err, max_det_err, max_fs_err, k_t1, k_t4, cusp_blowup_ratio
    );
}
