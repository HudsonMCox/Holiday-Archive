fn matvec(a: &[Vec<f64>], v: &[f64]) -> Vec<f64> {
    let n = a.len();
    let mut out = vec![0.0; n];
    for i in 0..n {
        let mut s = 0.0;
        for j in 0..n {
            s += a[i][j] * v[j];
        }
        out[i] = s;
    }
    out
}

fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b.iter()).map(|(x, y)| x * y).sum()
}

fn norm(a: &[f64]) -> f64 {
    dot(a, a).sqrt()
}

fn main() {
    // 1. Discretized strictly positive symmetric Fredholm operator on [0, 1]
    // K(x, y) = exp(-(x - y)^2 / 2) + 0.5, N = 16 midpoint rule
    let n = 16usize;
    let h = 1.0 / (n as f64);
    let mut a = vec![vec![0.0; n]; n];
    for i in 0..n {
        let xi = (i as f64 + 0.5) * h;
        for j in 0..n {
            let xj = (j as f64 + 0.5) * h;
            a[i][j] = h * ((-0.5 * (xi - xj).powi(2)).exp() + 0.5);
        }
    }

    // Power iteration for dominant Krein-Rutman eigenpair (lambda_1, v_1)
    let mut v1 = vec![1.0 / (n as f64).sqrt(); n];
    let mut lam1 = 0.0;
    for _ in 0..300 {
        let w = matvec(&a, &v1);
        lam1 = dot(&v1, &w);
        let nw = norm(&w);
        for i in 0..n { v1[i] = w[i] / nw; }
    }
    let av1 = matvec(&a, &v1);
    let res1: f64 = av1.iter().zip(v1.iter()).map(|(x, y)| (x - lam1 * y).powi(2)).sum::<f64>().sqrt();
    let v1_min = v1.iter().cloned().fold(f64::INFINITY, f64::min);
    let v1_max = v1.iter().cloned().fold(f64::NEG_INFINITY, f64::max);

    // Deflated power iteration for second eigenvalue (lambda_2, v_2)
    let mut v2 = vec![0.0; n];
    for i in 0..n { v2[i] = (i as f64) - 7.5; }
    let proj = dot(&v2, &v1);
    for i in 0..n { v2[i] -= proj * v1[i]; }
    let nv2 = norm(&v2);
    for i in 0..n { v2[i] /= nv2; }
    let mut lam2 = 0.0;
    for _ in 0..400 {
        let mut w = matvec(&a, &v2);
        let p = dot(&w, &v1);
        for i in 0..n { w[i] -= p * v1[i]; }
        lam2 = dot(&v2, &w);
        let nw = norm(&w);
        for i in 0..n { v2[i] = w[i] / nw; }
    }
    let gap = lam1 - lam2;
    let v2_min = v2.iter().cloned().fold(f64::INFINITY, f64::min);
    let v2_max = v2.iter().cloned().fold(f64::NEG_INFINITY, f64::max);

    // 2. Collatz-Wielandt minimax bounds across 64 strictly positive test vectors
    let mut cw_viols = 0usize;
    let mut state: u64 = 0x5EED_CAFE_1234_5678;
    for _ in 0..64 {
        let mut x = vec![0.0; n];
        for i in 0..n {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let u = ((state >> 11) as f64) / ((1u64 << 53) as f64);
            x[i] = 0.1 + 3.0 * u;
        }
        let ax = matvec(&a, &x);
        let mut rmin = f64::INFINITY;
        let mut rmax = f64::NEG_INFINITY;
        for i in 0..n {
            let r = ax[i] / x[i];
            if r < rmin { rmin = r; }
            if r > rmax { rmax = r; }
        }
        if rmin > lam1 + 1e-12 || rmax < lam1 - 1e-12 {
            cw_viols += 1;
        }
    }
    let mut cw_v1_min = f64::INFINITY;
    let mut cw_v1_max = f64::NEG_INFINITY;
    for i in 0..n {
        let r = av1[i] / v1[i];
        if r < cw_v1_min { cw_v1_min = r; }
        if r > cw_v1_max { cw_v1_max = r; }
    }
    let cw_v1_spread = cw_v1_max - cw_v1_min;

    // 3. Honest Failure Wall: 6x6 cyclic permutation matrix P (nonnegative, irreducible, imprimitive d=6)
    // All 6 eigenvalues have |lambda_k| = 1 => spectral gap = 0, power iteration never converges!
    let mut x_cyc: Vec<f64> = vec![1.0, 0.0, 0.0, 0.0, 0.0, 0.0];
    let mut last_step_diff = 0.0;
    for _ in 0..500 {
        let mut nx: Vec<f64> = vec![0.0; 6];
        for i in 0..6 { nx[(i + 1) % 6] = x_cyc[i]; }
        last_step_diff = nx.iter().zip(x_cyc.iter()).map(|(u, v)| (u - v).powi(2)).sum::<f64>().sqrt();
        x_cyc = nx;
    }
    let wall_imprimitive_gap = 1.0 - 1.0_f64; // |lambda_1| - |lambda_2| = 0

    println!(
        "KREIN_RUTMAN_ORACLE: lam1={:.10} lam2={:.10} gap={:.6} res1={:.3e} v1_min={:.6} v1_max={:.6} v2_sign=[{:.4},{:.4}] cw_viols={} cw_spread={:.3e} wall_gap={:.4} wall_osc={:.6}",
        lam1, lam2, gap, res1, v1_min, v1_max, v2_min, v2_max, cw_viols, cw_v1_spread, wall_imprimitive_gap, last_step_diff
    );

    assert!(res1 < 1e-14);
    assert!(v1_min > 0.20);
    assert!(gap > 1.20);
    assert!(v2_min < -0.10 && v2_max > 0.10);
    assert_eq!(cw_viols, 0);
    assert!(cw_v1_spread < 1e-13);
    assert!((last_step_diff - 2.0_f64.sqrt()).abs() < 1e-14);
    println!("KREIN_RUTMAN_POSITIVE_CONE_ORACLE_PASS");
}
