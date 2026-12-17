// Pure-Rust exact numerical oracle for Wave-17 Batch 2 (Suite 183):
// Convex QP Karush-Kuhn-Tucker (KKT) Complementary Slackness & Non-Convex KKT Saddle Trap Wall
// Zero external crates; compiles with `rustc -O`.

fn main() {
    // 1. Strictly convex 2D QP:
    // min f(x, y) = (x - 3)^2 + (y - 2)^2
    // s.t. g1(x, y) = x + y - 3 <= 0  (ACTIVE!)
    //      g2(x, y) = -x <= 0         (INACTIVE!)
    //      g3(x, y) = -y <= 0         (INACTIVE!)
    // Unconstrained min is (3, 2) with x + y = 5 > 3 (infeasible).
    // KKT conditions:
    // 2(x - 3) + lam1 = 0, 2(y - 2) + lam1 = 0, x + y = 3
    // => x - 3 = y - 2 => x - y = 1; with x + y = 3 => x* = 2.0, y* = 1.0!
    // Dual multipliers: lam1 = 2*(3 - 2) = 2.0 > 0, lam2 = 0.0, lam3 = 0.0!
    // Optimal value f* = (2 - 3)^2 + (1 - 2)^2 = 1 + 1 = 2.0 exact!
    let xs = 2.0_f64;
    let ys = 1.0_f64;
    let lam1 = 2.0_f64;
    let lam2 = 0.0_f64;
    let lam3 = 0.0_f64;

    let grad_l_x = 2.0 * (xs - 3.0) + lam1 - lam2;
    let grad_l_y = 2.0 * (ys - 2.0) + lam1 - lam3;
    let g1 = xs + ys - 3.0;
    let g2 = -xs;
    let g3 = -ys;
    let kkt_res = grad_l_x
        .abs()
        .max(grad_l_y.abs())
        .max((lam1 * g1).abs())
        .max((lam2 * g2).abs())
        .max((lam3 * g3).abs());
    let f_star = (xs - 3.0).powi(2) + (ys - 2.0).powi(2); // 2.0

    // Dual objective at lam1=2: d(lam1) = min_{x,y} (x-3)^2 + (y-2)^2 + lam1*(x+y-3)
    // = -lam1^2/2 + 2*lam1 = -2 + 4 = 2.0 == f* (ZERO duality gap!)
    let d_star = -0.5 * lam1 * lam1 + 2.0 * lam1;
    let duality_gap = (f_star - d_star).abs();

    // Verify 200 feasible points (x >= 0, y >= 0, x + y <= 3) NEVER beat f* = 2.0!
    let mut opt_viol = 0usize;
    let mut min_excess = f64::INFINITY;
    for i in 0..20 {
        for j in 0..10 {
            let x = (i as f64) * 0.14 + 0.05;
            let y = (j as f64) * 0.14 + 0.05;
            if x + y <= 3.0 && ((x - xs).abs() > 1e-6 || (y - ys).abs() > 1e-6) {
                let fx = (x - 3.0).powi(2) + (y - 2.0).powi(2);
                if fx + 1e-12 < f_star {
                    opt_viol += 1;
                }
                min_excess = min_excess.min(fx - f_star);
            }
        }
    }

    // 2. Honest Failure Wall: Non-Convex KKT Global-Maximum Trap!
    // Minimize h(x) = -x^2 subject to -1 <= x <= 1:
    // At x_kkt = 0 with multipliers mu1 = mu2 = 0: h'(0) = 0, feasible, complementary slackness = 0 (ALL KKT hold!),
    // YET h(0) = 0.0 is the STRICT GLOBAL MAXIMUM while h(1) = h(-1) = -1.0 is strictly lower by 1.0!
    let trap_grad = -2.0 * 0.0_f64;
    let trap_val = -(0.0_f64).powi(2);
    let true_min = -(1.0_f64).powi(2);
    let trap_subopt = trap_val - true_min; // +1.0!

    assert!(kkt_res < 1e-15);
    assert!((f_star - 2.0).abs() < 1e-15);
    assert!(duality_gap < 1e-15);
    assert_eq!(opt_viol, 0);
    assert!(min_excess > 0.0);
    assert_eq!(trap_grad, 0.0);
    assert!((trap_subopt - 1.0).abs() < 1e-15);

    println!(
        "KARUSH_KUHN_TUCKER_QP_ORACLE PASS | f_star={:.6} d_star={:.6} kkt_res={:.3e} duality_gap={:.3e} opt_viol={} min_excess={:.6} | WALL_NONCONVEX_KKT trap_grad={:.3e} trap_val={:.4} true_min={:.4} trap_subopt={:.4}",
        f_star, d_star, kkt_res, duality_gap, opt_viol, min_excess, trap_grad, trap_val, true_min, trap_subopt
    );
}
