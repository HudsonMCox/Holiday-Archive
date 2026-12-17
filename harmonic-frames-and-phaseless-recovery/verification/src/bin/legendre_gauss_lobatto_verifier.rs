// Pure-Rust exact numerical oracle for Wave-14 Batch 1 (Suite 158):
// Legendre-Gauss-Lobatto Spectral Quadrature, Summation-by-Parts & Runge Equispaced Explosion Wall
// Zero external crates; compiles with `rustc -O`.

use std::f64::consts::PI;

fn legendre_and_deriv(n: usize, x: f64) -> (f64, f64) {
    if n == 0 {
        return (1.0, 0.0);
    }
    if n == 1 {
        return (x, 1.0);
    }
    let mut p0 = 1.0;
    let mut p1 = x;
    for k in 2..=n {
        let kf = k as f64;
        let p2 = ((2.0 * kf - 1.0) * x * p1 - (kf - 1.0) * p0) / kf;
        p0 = p1;
        p1 = p2;
    }
    let nf = n as f64;
    let dp = nf * (x * p1 - p0) / (x * x - 1.0);
    (p1, dp)
}

// Compute N+1 Legendre-Gauss-Lobatto nodes x_0=-1 < ... < x_N=1 and weights w_j
fn lgl_nodes_weights(n: usize) -> (Vec<f64>, Vec<f64>) {
    let mut x = vec![0.0; n + 1];
    let mut w = vec![0.0; n + 1];
    x[0] = -1.0;
    x[n] = 1.0;
    let nf = n as f64;
    w[0] = 2.0 / (nf * (nf + 1.0));
    w[n] = w[0];
    // Interior nodes are zeros of P_N'(x), found by Newton-Raphson from Chebyshev-Lobatto initial guesses
    for j in 1..n {
        let mut xj = -((j as f64) * PI / nf).cos();
        for _ in 0..40 {
            let (pn, dpn) = legendre_and_deriv(n, xj);
            // Legendre ODE: (1-x^2) P_N'' - 2x P_N' + N(N+1) P_N = 0
            // => P_N'' = (2x P_N' - N(N+1) P_N) / (1 - x^2)
            let d2pn = (2.0 * xj * dpn - nf * (nf + 1.0) * pn) / (1.0 - xj * xj);
            let step = dpn / d2pn;
            xj -= step;
            if step.abs() < 1e-15 {
                break;
            }
        }
        x[j] = xj;
        let (pn, _) = legendre_and_deriv(n, xj);
        w[j] = 2.0 / (nf * (nf + 1.0) * pn * pn);
    }
    (x, w)
}

fn lgl_diff_matrix(x: &[f64]) -> Vec<Vec<f64>> {
    let n = x.len() - 1;
    let nf = n as f64;
    let mut p_vals = vec![0.0; n + 1];
    for j in 0..=n {
        p_vals[j] = if j == 0 {
            if n % 2 == 0 { 1.0 } else { -1.0 }
        } else if j == n {
            1.0
        } else {
            legendre_and_deriv(n, x[j]).0
        };
    }
    let mut d = vec![vec![0.0; n + 1]; n + 1];
    for i in 0..=n {
        for j in 0..=n {
            if i != j {
                d[i][j] = p_vals[i] / (p_vals[j] * (x[i] - x[j]));
            }
        }
    }
    d[0][0] = -nf * (nf + 1.0) / 4.0;
    d[n][n] = nf * (nf + 1.0) / 4.0;
    d
}

fn barycentric_interp(nodes: &[f64], vals: &[f64], x_eval: f64) -> f64 {
    let m = nodes.len();
    for i in 0..m {
        if (x_eval - nodes[i]).abs() < 1e-14 {
            return vals[i];
        }
    }
    let mut bw = vec![1.0; m];
    for i in 0..m {
        let mut prod = 1.0;
        for j in 0..m {
            if i != j {
                prod *= nodes[i] - nodes[j];
            }
        }
        bw[i] = 1.0 / prod;
    }
    let mut num = 0.0;
    let mut den = 0.0;
    for i in 0..m {
        let term = bw[i] / (x_eval - nodes[i]);
        num += term * vals[i];
        den += term;
    }
    num / den
}

fn runge(x: f64) -> f64 {
    1.0 / (1.0 + 25.0 * x * x)
}

fn main() {
    // 1. LGL quadrature exactness for ALL monomials x^k, k = 0..=2N-1 (N = 12 => degree 23)
    let n = 12_usize;
    let (x_lgl, w_lgl) = lgl_nodes_weights(n);
    let mut max_quad_err = 0.0_f64;
    for deg in 0..=(2 * n - 1) {
        let num_int: f64 = x_lgl.iter().zip(w_lgl.iter()).map(|(&xi, &wi)| wi * xi.powi(deg as i32)).sum();
        let exact_int = if deg % 2 == 1 { 0.0 } else { 2.0 / ((deg + 1) as f64) };
        max_quad_err = max_quad_err.max((num_int - exact_int).abs());
    }
    // Check degree 2N = 24 has non-zero exact remainder (sharp degree-of-exactness bound)
    let num_2n: f64 = x_lgl.iter().zip(w_lgl.iter()).map(|(&xi, &wi)| wi * xi.powi((2 * n) as i32)).sum();
    let exact_2n = 2.0 / ((2 * n + 1) as f64);
    let deg_2n_err = (num_2n - exact_2n).abs();

    // 2. Summation-by-Parts (SBP) identity: W D + D^T W = diag(-1, 0, ..., 0, +1)
    let d = lgl_diff_matrix(&x_lgl);
    let mut max_sbp_err = 0.0_f64;
    for i in 0..=n {
        for j in 0..=n {
            let lhs = w_lgl[i] * d[i][j] + w_lgl[j] * d[j][i];
            let rhs = if i == 0 && j == 0 {
                -1.0
            } else if i == n && j == n {
                1.0
            } else {
                0.0
            };
            max_sbp_err = max_sbp_err.max((lhs - rhs).abs());
        }
    }

    // 3. Spectral differentiation exactness on exp(x) at N=16
    let (x16, _) = lgl_nodes_weights(16);
    let d16 = lgl_diff_matrix(&x16);
    let f16: Vec<f64> = x16.iter().map(|&xi| xi.exp()).collect();
    let mut max_diff_err = 0.0_f64;
    for i in 0..=16 {
        let df: f64 = (0..=16).map(|j| d16[i][j] * f16[j]).sum();
        max_diff_err = max_diff_err.max((df - x16[i].exp()).abs());
    }

    // 4. Honest Failure Wall: Runge phenomenon on equispaced nodes vs LGL spectral convergence
    // At N = 24 on f(x) = 1 / (1 + 25 x^2):
    let n_runge = 24_usize;
    let (x_lgl24, _) = lgl_nodes_weights(n_runge);
    let v_lgl24: Vec<f64> = x_lgl24.iter().map(|&xi| runge(xi)).collect();
    let x_eq24: Vec<f64> = (0..=n_runge).map(|j| -1.0 + 2.0 * (j as f64) / (n_runge as f64)).collect();
    let v_eq24: Vec<f64> = x_eq24.iter().map(|&xi| runge(xi)).collect();

    let mut lgl_runge_err = 0.0_f64;
    let mut eq_runge_err = 0.0_f64;
    for k in 0..=1000 {
        let xe = -1.0 + 2.0 * (k as f64) / 1000.0;
        let truth = runge(xe);
        lgl_runge_err = lgl_runge_err.max((barycentric_interp(&x_lgl24, &v_lgl24, xe) - truth).abs());
        eq_runge_err = eq_runge_err.max((barycentric_interp(&x_eq24, &v_eq24, xe) - truth).abs());
    }
    let explosion_ratio = eq_runge_err / lgl_runge_err;

    assert!(max_quad_err < 1e-14, "max_quad_err={}", max_quad_err);
    assert!(deg_2n_err > 1e-10, "deg_2n_err should be positive");
    assert!(max_sbp_err < 1e-12, "max_sbp_err={}", max_sbp_err);
    assert!(max_diff_err < 1e-11, "max_diff_err={}", max_diff_err);
    assert!(lgl_runge_err < 1e-2, "lgl_runge_err={}", lgl_runge_err);
    assert!(eq_runge_err > 100.0, "equispaced Runge wall failed: {}", eq_runge_err);

    println!(
        "LEGENDRE_GAUSS_LOBATTO_ORACLE PASS | max_quad_err={:.3e} deg_2n_err={:.3e} max_sbp_err={:.3e} max_diff_err={:.3e} | WALL_RUNGE_EQUISPACED lgl_runge_err={:.6} eq_runge_err={:.4} explosion_ratio={:.1}",
        max_quad_err, deg_2n_err, max_sbp_err, max_diff_err, lgl_runge_err, eq_runge_err, explosion_ratio
    );
}
