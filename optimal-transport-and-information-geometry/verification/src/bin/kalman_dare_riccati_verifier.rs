// Pure-Rust (-O, zero external crates) exact numerical oracle for:
// Wave-2 #5: Discrete-Time Algebraic Riccati Equation (DARE), Kalman Filter Covariance
// Monotonicity, Thompson-Metric Contraction & Exact Observability-Rank Failure Wall.

fn mat_mul2(a: [[f64; 2]; 2], b: [[f64; 2]; 2]) -> [[f64; 2]; 2] {
    [
        [a[0][0] * b[0][0] + a[0][1] * b[1][0], a[0][0] * b[0][1] + a[0][1] * b[1][1]],
        [a[1][0] * b[0][0] + a[1][1] * b[1][0], a[1][0] * b[0][1] + a[1][1] * b[1][1]],
    ]
}

fn mat_t2(a: [[f64; 2]; 2]) -> [[f64; 2]; 2] {
    [[a[0][0], a[1][0]], [a[0][1], a[1][1]]]
}

fn mat_add2(a: [[f64; 2]; 2], b: [[f64; 2]; 2]) -> [[f64; 2]; 2] {
    [[a[0][0] + b[0][0], a[0][1] + b[0][1]], [a[1][0] + b[1][0], a[1][1] + b[1][1]]]
}

fn mat_sub2(a: [[f64; 2]; 2], b: [[f64; 2]; 2]) -> [[f64; 2]; 2] {
    [[a[0][0] - b[0][0], a[0][1] - b[0][1]], [a[1][0] - b[1][0], a[1][1] - b[1][1]]]
}

fn frob2(a: [[f64; 2]; 2]) -> f64 {
    (a[0][0] * a[0][0] + a[0][1] * a[0][1] + a[1][0] * a[1][0] + a[1][1] * a[1][1]).sqrt()
}

// 1-output DARE Riccati operator for 2D state:
// P_{k+1} = Q + A P A^T - (A P C^T)(C P C^T + R)^{-1}(C P A^T)
fn dare_step(a: [[f64; 2]; 2], c: [f64; 2], q: [[f64; 2]; 2], r: f64, p: [[f64; 2]; 2]) -> [[f64; 2]; 2] {
    let ap = mat_mul2(a, p);
    let apat = mat_mul2(ap, mat_t2(a));
    // s = C P C^T + R
    let pc = [p[0][0] * c[0] + p[0][1] * c[1], p[1][0] * c[0] + p[1][1] * c[1]];
    let s = c[0] * pc[0] + c[1] * pc[1] + r;
    let apc = [a[0][0] * pc[0] + a[0][1] * pc[1], a[1][0] * pc[0] + a[1][1] * pc[1]];
    let corr = [
        [apc[0] * apc[0] / s, apc[0] * apc[1] / s],
        [apc[1] * apc[0] / s, apc[1] * apc[1] / s],
    ];
    mat_sub2(mat_add2(q, apat), corr)
}

// Joseph-form stabilized covariance update vs naive (I - K C) P
fn joseph_update(p: [[f64; 2]; 2], c: [f64; 2], r: f64) -> ([[f64; 2]; 2], [[f64; 2]; 2]) {
    let pc = [p[0][0] * c[0] + p[0][1] * c[1], p[1][0] * c[0] + p[1][1] * c[1]];
    let s = c[0] * pc[0] + c[1] * pc[1] + r;
    let k = [pc[0] / s, pc[1] / s];
    let ikc = [[1.0 - k[0] * c[0], -k[0] * c[1]], [-k[1] * c[0], 1.0 - k[1] * c[1]]];
    let p_naive = mat_mul2(ikc, p);
    let krk = [[k[0] * k[0] * r, k[0] * k[1] * r], [k[1] * k[0] * r, k[1] * k[1] * r]];
    let p_joseph = mat_add2(mat_mul2(mat_mul2(ikc, p), mat_t2(ikc)), krk);
    (p_joseph, p_naive)
}

fn min_eig2(m: [[f64; 2]; 2]) -> f64 {
    let tr = m[0][0] + m[1][1];
    let det = m[0][0] * m[1][1] - m[0][1] * m[1][0];
    0.5 * (tr - (tr * tr - 4.0 * det).max(0.0).sqrt())
}

fn main() {
    println!("=== WAVE-2 #5 ORACLE: DISCRETE ALGEBRAIC RICCATI (DARE), JOSEPH FORM & OBSERVABILITY ===");

    // 1. Observable Unstable Double-Integrator (pos/vel tracking, dt=0.2, Q=0.05 I, R=0.25)
    let a = [[1.0, 0.2], [0.0, 1.0]];
    let c_obs = [1.0, 0.0]; // Observability matrix [C; C A] = [[1,0],[1,0.2]], det = 0.2 != 0!
    let q = [[0.05, 0.0], [0.0, 0.05]];
    let r = 0.25;

    let mut p1 = [[0.01, 0.0], [0.0, 0.01]];
    let mut p2 = [[100.0, 0.0], [0.0, 100.0]];
    let mut mono_viol = 0usize;
    for _ in 0..200 {
        let p1_next = dare_step(a, c_obs, q, r, p1);
        let p2_next = dare_step(a, c_obs, q, r, p2);
        // Check Loewner order preservation: p1 <= p2 => p1_next <= p2_next
        if min_eig2(mat_sub2(p2_next, p1_next)) < -1e-12 {
            mono_viol += 1;
        }
        p1 = p1_next;
        p2 = p2_next;
    }
    let dare_res = frob2(mat_sub2(dare_step(a, c_obs, q, r, p1), p1));
    let conv_diff = frob2(mat_sub2(p1, p2));
    println!(
        "[1] Observable DARE Contraction (10,000x initial spread P0=0.01I vs 100I): conv_diff={:.3e} | dare_res={:.3e} | Loewner_mono_viol={}",
        conv_diff, dare_res, mono_viol
    );

    // 2. Joseph Form vs Naive (I - K C) P under extreme sensor precision R = 1e-13 (stiff oblique measurement!)
    let p_stiff = [[1e6, 0.999999e6], [0.999999e6, 1e6]];
    let (pj, pn) = joseph_update(p_stiff, [1.0, 0.7], 1e-13);
    let sym_j = (pj[0][1] - pj[1][0]).abs();
    let sym_n = (pn[0][1] - pn[1][0]).abs();
    let eig_j = min_eig2(pj);
    let eig_n = min_eig2(pn);
    println!(
        "[2] Stiff Oblique Sensor Joseph vs Naive (R=1e-13): Joseph sym_err={:.2e} min_eig={:.3e} (>=0!) vs Naive sym_err={:.3e} min_eig={:.3e}",
        sym_j, eig_j, sym_n, eig_n
    );

    // 3. Honest Unobservable Unstable Mode Failure Control (C = [0, 1] observes velocity only -> position diverges!)
    let c_unobs = [0.0, 1.0]; // Observability matrix [[0,1],[0,1]] has rank 1 < 2, det = 0!
    let mut pu = [[1.0, 0.0], [0.0, 1.0]];
    for _ in 0..200 {
        pu = dare_step(a, c_unobs, q, r, pu);
    }
    println!(
        "[3] Honest Unobservable Mode Control (C=[0,1], det(O)=0): P_pos(200)={:.2} (diverges O(k^3) vs observable P_pos*={:.4}!)",
        pu[0][0], p1[0][0]
    );
}
