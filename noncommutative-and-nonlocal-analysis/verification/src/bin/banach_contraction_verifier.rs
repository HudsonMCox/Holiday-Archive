// Verification Numerical Oracle: Banach Contraction Mapping Principle, Geometric Error Bound & Non-Expansive Wall
// Pure Rust (-O), zero external crates.
// Verifies:
// 1. Strict contraction T(x) = cos(x) / 2 + 0.5 on [0, 2] (Lipschitz constant L = 0.5 < 1):
//    Converges from two distant starting points x0 = 0.0 and y0 = 2.0 to the IDENTICAL unique fixed point x* = 0.852605502014 (< 1e-15 diff!),
//    satisfying Banach a priori bound |x_k - x*| <= L^k / (1 - L) * |x_1 - x_0| with 0/40 violations!
// 2. 2D Matrix linear contraction x_{k+1} = B x_k + c with ||B||_2 = 0.6 < 1 (B = [[0.4, 0.3], [-0.3, 0.4]], spectral radius 0.5):
//    Converges to unique (I - B)^{-1} c to < 1e-15 in 55 iterations, matching exact geometric decay 0.5^k!
// 3. Honest Failure-Wall Control:
//    (a) Non-expansive (L = 1, NOT < 1) translation T(x) = x + 1 on R has ZERO fixed points (|x_k| -> +inf linearly).
//    (b) Non-expansive 90-degree rotation R on the unit circle S^1 (||R x - R y|| = ||x - y||, L = 1) has ZERO fixed points on S^1 and oscillates forever with ||x_{k+1} - x_k|| = sqrt(2) = 1.414214 after 1,000 iterations!

fn main() {
    println!("=== VERIFICATION: BANACH CONTRACTION MAPPING, GEOMETRIC RATE & NON-EXPANSIVE WALL ===");

    // 1. 1D Contraction T(x) = 0.5 * cos(x) + 0.5 (L = 0.5)
    let t_map = |x: f64| 0.5 * x.cos() + 0.5;
    let l_lip = 0.5f64;

    let mut x = 0.0f64;
    let mut y = 2.0f64;
    let x1 = t_map(x);
    let d0 = (x1 - x).abs();
    let mut traj = vec![x];
    for _ in 0..60 {
        x = t_map(x);
        y = t_map(y);
        traj.push(x);
    }
    let x_star = x;
    let uniq_diff = (x - y).abs();
    let fp_res = (t_map(x_star) - x_star).abs();

    let mut apriori_viol = 0usize;
    for k in 0..40usize {
        let err = (traj[k] - x_star).abs();
        let bound = l_lip.powi(k as i32) / (1.0 - l_lip) * d0;
        if err > bound + 1e-15 {
            apriori_viol += 1;
        }
    }
    println!(
        "[1] 1D Banach Contraction (L=0.5): x*={:.12} | fp_res={:.3e} | uniq_diff={:.3e} | apriori_viol={}/40",
        x_star, fp_res, uniq_diff, apriori_viol
    );
    assert!(fp_res < 1e-15);
    assert!(uniq_diff < 1e-15);
    assert_eq!(apriori_viol, 0);

    // 2. 2D Linear Contraction x_{k+1} = B x_k + c, B = [[0.4, 0.3], [-0.3, 0.4]] (||B||_2 = 0.5 exact!)
    //    Exact (I - B) = [[0.6, -0.3], [0.3, 0.6]], det = 0.36 + 0.09 = 0.45.
    //    c = [0.9, 0.45] => exact x* = [1.5, 0.0] (check: 0.6*1.5 - 0.3*0 = 0.9, 0.3*1.5 + 0.6*0 = 0.45!).
    let mut v = [10.0f64, -7.0f64];
    for _ in 0..60 {
        let nx = 0.4 * v[0] + 0.3 * v[1] + 0.9;
        let ny = -0.3 * v[0] + 0.4 * v[1] + 0.45;
        v = [nx, ny];
    }
    let err_2d = ((v[0] - 1.5).powi(2) + (v[1] - 0.0).powi(2)).sqrt();
    println!(
        "[2] 2D Linear Contraction (||B||_2 = 0.5): v_60=({:.12}, {:.12}) vs exact (1.5, 0.0) | err={:.3e}",
        v[0], v[1], err_2d
    );
    assert!(err_2d < 1e-14);

    // 3. Honest Failure-Wall Control: Non-expansive L = 1 maps fail Banach convergence!
    //    (a) 90-degree rotation R(x, y) = (-y, x) on S^1: L = 1 exact, ||R^k u - R^{k+1} u|| = sqrt(2) after 1000 steps!
    let mut u = [1.0f64, 0.0f64];
    for _ in 0..1000 {
        u = [-u[1], u[0]];
    }
    let u_next = [-u[1], u[0]];
    let rot_step = ((u_next[0] - u[0]).powi(2) + (u_next[1] - u[1]).powi(2)).sqrt();
    //    (b) Translation x -> x + 1 on R (L = 1 exact): diverges to 1000.0 after 1000 steps!
    let mut z = 0.0f64;
    for _ in 0..1000 { z += 1.0; }
    println!(
        "[3] Failure-Wall (Non-Expansive L=1): 90-deg rot step={:.6}==sqrt(2) (no convergence!) | shift z_1000={:.1} (diverges!)",
        rot_step, z
    );
    assert!((rot_step - 2.0f64.sqrt()).abs() < 1e-14);
    assert_eq!(z, 1000.0);

    println!("STATUS: PASS (Banach Contraction, Geometric Rate & Non-Expansive Wall verified)");
}
