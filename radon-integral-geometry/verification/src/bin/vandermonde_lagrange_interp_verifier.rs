// Pure-Rust exact numerical oracle for Wave-15 Batch 2 (Suite 169):
// Vandermonde Determinant Product Formula, Lagrange Partition of Unity & Coalescing/Conditioning Wall
// Zero external crates; compiles with `rustc -O`.

fn det_gauss(mat: &[Vec<f64>]) -> f64 {
    let n = mat.len();
    let mut a = mat.to_vec();
    let mut det = 1.0_f64;
    for i in 0..n {
        let mut piv = i;
        for r in (i + 1)..n {
            if a[r][i].abs() > a[piv][i].abs() {
                piv = r;
            }
        }
        if a[piv][i].abs() < 1e-18 {
            return 0.0;
        }
        if piv != i {
            a.swap(i, piv);
            det = -det;
        }
        det *= a[i][i];
        let d = a[i][i];
        for r in (i + 1)..n {
            let f = a[r][i] / d;
            for c in i..n {
                a[r][c] -= f * a[i][c];
            }
        }
    }
    det
}

fn invert_gauss(mat: &[Vec<f64>]) -> Vec<Vec<f64>> {
    let n = mat.len();
    let mut a = vec![vec![0.0; 2 * n]; n];
    for i in 0..n {
        for j in 0..n {
            a[i][j] = mat[i][j];
        }
        a[i][n + i] = 1.0;
    }
    for i in 0..n {
        let mut piv = i;
        for r in (i + 1)..n {
            if a[r][i].abs() > a[piv][i].abs() {
                piv = r;
            }
        }
        a.swap(i, piv);
        let d = a[i][i];
        for c in 0..(2 * n) {
            a[i][c] /= d;
        }
        for r in 0..n {
            if r != i {
                let f = a[r][i];
                for c in 0..(2 * n) {
                    a[r][c] -= f * a[i][c];
                }
            }
        }
    }
    (0..n).map(|i| a[i][n..(2 * n)].to_vec()).collect()
}

fn inf_norm(m: &[Vec<f64>]) -> f64 {
    m.iter()
        .map(|row| row.iter().map(|x| x.abs()).sum::<f64>())
        .fold(0.0_f64, f64::max)
}

fn vandermonde(xs: &[f64]) -> Vec<Vec<f64>> {
    let n = xs.len();
    let mut v = vec![vec![0.0; n]; n];
    for i in 0..n {
        let mut p = 1.0;
        for j in 0..n {
            v[i][j] = p;
            p *= xs[i];
        }
    }
    v
}

fn main() {
    // 1. Exact Vandermonde determinant product formula on 6 distinct nodes
    let xs = [-1.5_f64, -0.7, 0.0, 0.4, 1.1, 2.0];
    let v = vandermonde(&xs);
    let det_num = det_gauss(&v);
    let mut det_prod = 1.0_f64;
    for i in 0..xs.len() {
        for j in (i + 1)..xs.len() {
            det_prod *= xs[j] - xs[i];
        }
    }
    let det_rel_err = (det_num - det_prod).abs() / det_prod.abs();

    // 2. Lagrange cardinal basis partition of unity sum_k l_k(x) == 1 & exact degree-5 poly recovery
    // p(x) = 1 - 2x + 3x^2 - x^3 + 0.5 x^4 - 0.25 x^5
    let poly = |x: f64| 1.0 - 2.0 * x + 3.0 * x * x - x.powi(3) + 0.5 * x.powi(4) - 0.25 * x.powi(5);
    let ys: Vec<f64> = xs.iter().map(|&x| poly(x)).collect();
    let mut max_part_err = 0.0_f64;
    let mut max_poly_err = 0.0_f64;
    for s in 0..=100 {
        let xe = -1.6 + 3.8 * (s as f64) / 100.0;
        let mut sum_l = 0.0;
        let mut p_eval = 0.0;
        for k in 0..xs.len() {
            let mut lk = 1.0;
            for j in 0..xs.len() {
                if j != k {
                    lk *= (xe - xs[j]) / (xs[k] - xs[j]);
                }
            }
            sum_l += lk;
            p_eval += lk * ys[k];
        }
        max_part_err = max_part_err.max((sum_l - 1.0).abs());
        max_poly_err = max_poly_err.max((p_eval - poly(xe)).abs());
    }

    // 3. Honest Failure Wall A: Coalescing / Duplicate Nodes collapse det(V) == 0.000e0!
    let xs_dup = [-1.5_f64, 0.4, 0.0, 0.4, 1.1, 2.0];
    let det_dup = det_gauss(&vandermonde(&xs_dup));

    // 4. Honest Failure Wall B: 12-point equispaced Vandermonde on [0, 1] explodes condition number kappa_inf > 1e8!
    let xs12: Vec<f64> = (0..12).map(|k| (k as f64) / 11.0).collect();
    let v12 = vandermonde(&xs12);
    let v12_inv = invert_gauss(&v12);
    let kappa_v12 = inf_norm(&v12) * inf_norm(&v12_inv);

    assert!(det_rel_err < 1e-13, "det_rel_err={}", det_rel_err);
    assert!(max_part_err < 1e-13, "max_part_err={}", max_part_err);
    assert!(max_poly_err < 1e-12, "max_poly_err={}", max_poly_err);
    assert_eq!(det_dup, 0.0);
    assert!(kappa_v12 > 1e8, "Vandermonde conditioning wall failed: {}", kappa_v12);

    println!(
        "VANDERMONDE_LAGRANGE_INTERP_ORACLE PASS | det_prod={:.6} det_rel_err={:.3e} max_part_err={:.3e} max_poly_err={:.3e} | WALL_COALESCE_COND det_dup={:.3e} kappa_v12={:.3e}",
        det_prod, det_rel_err, max_part_err, max_poly_err, det_dup, kappa_v12
    );
}
