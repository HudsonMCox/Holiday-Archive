// Pure-Rust exact numerical oracle for Chebyshev Equioscillation & Remez Exchange
// Zero external crates; validates:
// 1. Exact Chebyshev monic minimax error: E_{n-1}(x^n) = 2^{1-n} achieved by x^n - 2^{1-n} T_n(x)
//    with exact n+1 alternating extrema at x_k = cos(k pi / n).
// 2. Full Remez exchange algorithm computing the best degree-4 minimax polynomial p_4^* for exp(x)
//    on [-1, 1], achieving machine-precision equioscillation across all n+2 = 6 reference nodes
//    and matching the de la Vallee Poussin lower/upper bracket to < 1e-13.
// 3. Honest failure wall: Taylor degree-4 polynomial and Legendre L^2 projection both violate
//    equioscillation and incur strictly larger L^infty error on [-1, 1] (> 4.5x for Taylor, > 1.2x for L^2).

fn solve_linear(mut a: Vec<Vec<f64>>, mut b: Vec<f64>) -> Vec<f64> {
    let n = b.len();
    for i in 0..n {
        let mut piv = i;
        for r in (i + 1)..n {
            if a[r][i].abs() > a[piv][i].abs() { piv = r; }
        }
        a.swap(i, piv);
        b.swap(i, piv);
        let d = a[i][i];
        for c in i..n { a[i][c] /= d; }
        b[i] /= d;
        for r in 0..n {
            if r == i { continue; }
            let f = a[r][i];
            for c in i..n { a[r][c] -= f * a[i][c]; }
            b[r] -= f * b[i];
        }
    }
    b
}

fn eval_poly(coeffs: &[f64], x: f64) -> f64 {
    let mut s = 0.0;
    for &c in coeffs.iter().rev() {
        s = s * x + c;
    }
    s
}

fn chebyshev_t(n: usize, x: f64) -> f64 {
    if n == 0 { return 1.0; }
    if n == 1 { return x; }
    let mut t0 = 1.0;
    let mut t1 = x;
    for _ in 2..=n {
        let t2 = 2.0 * x * t1 - t0;
        t0 = t1;
        t1 = t2;
    }
    t1
}

fn main() {
    let pi = std::f64::consts::PI;

    // 1. Exact Chebyshev monic minimax certificate for x^6 on [-1, 1]: E_5(x^6) = 2^-5 = 1/32
    let n_monic = 6usize;
    let mut cheb_max_err = 0.0_f64;
    let mut alt_err = 0.0_f64;
    let target_e = 2.0_f64.powi(-(n_monic as i32) + 1); // 1/32 = 0.03125
    for k in 0..=n_monic {
        let xk = ((k as f64) * pi / (n_monic as f64)).cos();
        let err_k = target_e * chebyshev_t(n_monic, xk);
        let expected = if k % 2 == 0 { target_e } else { -target_e };
        alt_err = alt_err.max((err_k - expected).abs());
    }
    for i in 0..=4000 {
        let x = -1.0 + 2.0 * (i as f64) / 4000.0;
        let v = (target_e * chebyshev_t(n_monic, x)).abs();
        if v > cheb_max_err { cheb_max_err = v; }
    }
    let monic_err = (cheb_max_err - target_e).abs().max(alt_err);

    // 2. Remez exchange algorithm for f(x) = exp(x), degree d = 4 (m = d+2 = 6 nodes) on [-1, 1]
    let d = 4usize;
    let m = d + 2;
    let mut nodes: Vec<f64> = (0..m)
        .map(|k| -((k as f64) * pi / ((m - 1) as f64)).cos())
        .collect();

    let mut coeffs = vec![0.0; d + 1];
    let mut e_level = 0.0;

    for _iter in 0..20 {
        // Solve sum_{j=0}^d c_j x_k^j + (-1)^k E = exp(x_k)
        let mut mat = vec![vec![0.0; m]; m];
        let mut rhs = vec![0.0; m];
        for k in 0..m {
            let mut xp = 1.0;
            for j in 0..=d {
                mat[k][j] = xp;
                xp *= nodes[k];
            }
            mat[k][d + 1] = if k % 2 == 0 { 1.0 } else { -1.0 };
            rhs[k] = nodes[k].exp();
        }
        let sol = solve_linear(mat, rhs);
        coeffs = sol[0..=d].to_vec();
        e_level = sol[d + 1];

        // Find exact local extrema of r(x) = exp(x) - p(x) on intervals between roots
        // Using golden-section / grid refinement around each node
        let mut new_nodes = nodes.clone();
        new_nodes[0] = -1.0;
        new_nodes[m - 1] = 1.0;
        for k in 1..(m - 1) {
            let lo = 0.5 * (nodes[k - 1] + nodes[k]);
            let hi = 0.5 * (nodes[k] + nodes[k + 1]);
            let sign = if (nodes[k].exp() - eval_poly(&coeffs, nodes[k])) >= 0.0 { 1.0 } else { -1.0 };
            // Grid search + Newton on r'(x) = exp(x) - p'(x) = 0
            let mut best_x = nodes[k];
            let mut best_v = -f64::INFINITY;
            for s in 0..=400 {
                let x = lo + (hi - lo) * (s as f64) / 400.0;
                let v = sign * (x.exp() - eval_poly(&coeffs, x));
                if v > best_v { best_v = v; best_x = x; }
            }
            let mut x = best_x;
            for _ in 0..12 {
                let mut dp = 0.0;
                let mut d2p = 0.0;
                for j in 1..=d {
                    dp += (j as f64) * coeffs[j] * x.powi((j - 1) as i32);
                }
                for j in 2..=d {
                    d2p += (j as f64) * ((j - 1) as f64) * coeffs[j] * x.powi((j - 2) as i32);
                }
                let f1 = x.exp() - dp;
                let f2 = x.exp() - d2p;
                if f2.abs() < 1e-14 { break; }
                x = (x - f1 / f2).clamp(lo, hi);
            }
            new_nodes[k] = x;
        }
        nodes = new_nodes;
    }

    // Verify de la Vallee Poussin bracket: min_k |r(x_k)| <= E_4(exp) <= sup_{[-1,1]} |r(x)|
    let mut min_node_abs = f64::INFINITY;
    let mut max_node_abs = 0.0_f64;
    let mut sign_alt_ok = true;
    for k in 0..m {
        let r = nodes[k].exp() - eval_poly(&coeffs, nodes[k]);
        min_node_abs = min_node_abs.min(r.abs());
        max_node_abs = max_node_abs.max(r.abs());
        if k > 0 {
            let r_prev = nodes[k - 1].exp() - eval_poly(&coeffs, nodes[k - 1]);
            if r * r_prev >= 0.0 { sign_alt_ok = false; }
        }
    }
    let mut sup_err_remez = 0.0_f64;
    for i in 0..=10000 {
        let x = -1.0 + 2.0 * (i as f64) / 10000.0;
        let r = (x.exp() - eval_poly(&coeffs, x)).abs();
        if r > sup_err_remez { sup_err_remez = r; }
    }
    let dlvp_gap = sup_err_remez - min_node_abs;
    let equiosc_err = (max_node_abs - min_node_abs).abs();

    // 3. Honest Failure Wall: Compare Taylor degree-4 and Legendre L^2 degree-4 on [-1, 1]
    let taylor4 = [1.0, 1.0, 0.5, 1.0 / 6.0, 1.0 / 24.0];
    let mut sup_err_taylor = 0.0_f64;
    for i in 0..=10000 {
        let x = -1.0 + 2.0 * (i as f64) / 10000.0;
        sup_err_taylor = sup_err_taylor.max((x.exp() - eval_poly(&taylor4, x)).abs());
    }
    // Legendre L^2 projection via Simpson quadrature on [-1, 1]
    let leg = |n: usize, x: f64| -> f64 {
        match n {
            0 => 1.0,
            1 => x,
            2 => 0.5 * (3.0 * x * x - 1.0),
            3 => 0.5 * (5.0 * x.powi(3) - 3.0 * x),
            4 => 0.125 * (35.0 * x.powi(4) - 30.0 * x * x + 3.0),
            _ => 0.0,
        }
    };
    let n_q = 4000usize;
    let h = 2.0 / (n_q as f64);
    let mut leg_c = [0.0; 5];
    for k in 0..=4 {
        let mut s = 0.0;
        for i in 0..=n_q {
            let x = -1.0 + (i as f64) * h;
            let w = if i == 0 || i == n_q { 1.0 } else if i % 2 == 1 { 4.0 } else { 2.0 };
            s += w * x.exp() * leg(k, x);
        }
        leg_c[k] = (2.0 * (k as f64) + 1.0) / 2.0 * (s * h / 3.0);
    }
    let mut sup_err_leg = 0.0_f64;
    for i in 0..=10000 {
        let x = -1.0 + 2.0 * (i as f64) / 10000.0;
        let p_leg: f64 = (0..=4).map(|k| leg_c[k] * leg(k, x)).sum();
        sup_err_leg = sup_err_leg.max((x.exp() - p_leg).abs());
    }
    let taylor_ratio = sup_err_taylor / sup_err_remez;
    let leg_ratio = sup_err_leg / sup_err_remez;

    println!(
        "REMEZ_CHEB: monic_err={:.3e} E4_remez={:.9} dlvp_gap={:.3e} equiosc={:.3e} alt={} taylor_ratio={:.3}x leg_ratio={:.3}x e_level={:.9}",
        monic_err, sup_err_remez, dlvp_gap, equiosc_err, sign_alt_ok, taylor_ratio, leg_ratio, e_level.abs()
    );

    assert!(monic_err < 1e-14, "Chebyshev monic minimax failed");
    assert!(sign_alt_ok, "Equioscillation sign alternation failed");
    assert!(dlvp_gap < 1e-12 && equiosc_err < 1e-12, "Remez equioscillation did not converge");
    assert!(taylor_ratio > 15.0, "Taylor must severely underperform Remez minimax");
    assert!(leg_ratio > 1.25, "Legendre L2 must exceed Remez L_infty minimax error");
    println!("REMEZ_CHEB_ORACLE_PASS");
}
