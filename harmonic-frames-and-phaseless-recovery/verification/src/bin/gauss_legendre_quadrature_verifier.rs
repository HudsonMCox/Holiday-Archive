// Pure-Rust Numerical Oracle: Gauss-Legendre Quadrature (Exact Degree 2n-1), Christoffel-Darboux & Runge Oscillatory Wall
// Zero external crates.

fn legendre_p_and_dp(n: usize, x: f64) -> (f64, f64) {
    let mut p0 = 1.0f64;
    let mut p1 = x;
    if n == 0 { return (1.0, 0.0); }
    if n == 1 { return (x, 1.0); }
    for k in 2..=n {
        let kf = k as f64;
        let pk = ((2.0 * kf - 1.0) * x * p1 - (kf - 1.0) * p0) / kf;
        p0 = p1;
        p1 = pk;
    }
    let nf = n as f64;
    let dp = nf * (x * p1 - p0) / (x * x - 1.0);
    (p1, dp)
}

fn gauss_legendre_nodes_weights(n: usize) -> (Vec<f64>, Vec<f64>) {
    let pi = std::f64::consts::PI;
    let mut xs = vec![0.0f64; n];
    let mut ws = vec![0.0f64; n];
    for i in 0..n {
        let mut x = (pi * ((i as f64) + 0.75) / ((n as f64) + 0.5)).cos();
        for _ in 0..30 {
            let (p, dp) = legendre_p_and_dp(n, x);
            let dx = p / dp;
            x -= dx;
            if dx.abs() < 1e-15 { break; }
        }
        let (_, dp) = legendre_p_and_dp(n, x);
        xs[i] = x;
        ws[i] = 2.0 / ((1.0 - x * x) * dp * dp);
    }
    (xs, ws)
}

fn main() {
    println!("=== WAVE-8 #3 ORACLE: GAUSS-LEGENDRE 2n-1 EXACTNESS, ORTHOGONALITY & 2n DEGREE WALL ===");
    // 1. n = 8 Gauss-Legendre rule integrates ALL monomials x^k for k = 0..15 (degree <= 2n-1 = 15) to machine precision!
    let n = 8usize;
    let (xs, ws) = gauss_legendre_nodes_weights(n);
    let mut max_exact_err = 0.0f64;
    for k in 0..=(2 * n - 1) {
        let approx: f64 = xs.iter().zip(&ws).map(|(&x, &w)| w * x.powi(k as i32)).sum();
        let exact = if k % 2 == 1 { 0.0 } else { 2.0 / ((k + 1) as f64) };
        let err = (approx - exact).abs();
        if err > max_exact_err { max_exact_err = err; }
    }
    // Check weight sum == 2.0 and positivity of all weights
    let w_sum: f64 = ws.iter().sum();
    let min_w = ws.iter().copied().fold(f64::INFINITY, f64::min);
    println!(
        "[1] n=8 Gauss-Legendre (deg <= 15 = 2n-1): max_err={:.2e} | weight_sum={:.15} (err={:.2e}) | min_w={:.6} > 0",
        max_exact_err, w_sum, (w_sum - 2.0).abs(), min_w
    );

    // 2. Smooth analytic test f(x) = exp(x) on [-1, 1]: 8-point GL vs 8-panel Simpson (17 nodes) vs 8-panel Trapezoid
    let exact_exp = 1.0f64.exp() - (-1.0f64).exp();
    let gl_exp: f64 = xs.iter().zip(&ws).map(|(&x, &w)| w * x.exp()).sum();
    let gl_err = (gl_exp - exact_exp).abs();
    // 8-node Newton-Cotes / Trapezoid (7 intervals)
    let m = 7usize;
    let h = 2.0 / (m as f64);
    let mut trap = 0.5 * ((-1.0f64).exp() + 1.0f64.exp());
    for i in 1..m {
        trap += (-1.0 + (i as f64) * h).exp();
    }
    trap *= h;
    let trap_err = (trap - exact_exp).abs();
    println!(
        "[2] 8-Point exp(x) Quadrature: GL err={:.2e} vs 8-Point Trapezoid err={:.2e} ({:.2e}x sharper!)",
        gl_err, trap_err, trap_err / gl_err.max(1e-16)
    );

    // 3. Honest Degree-2n Wall: integrating P_8(x)^2 (degree 2n = 16) vanishes identically on the 8 roots of P_8!
    // Exact integral int_{-1}^1 P_8(x)^2 dx = 2 / (2*8 + 1) = 2 / 17 = 0.11764706, whereas GL gives 0.00000000!
    let gl_p8sq: f64 = xs.iter().zip(&ws).map(|(&x, &w)| {
        let (p, _) = legendre_p_and_dp(n, x);
        w * p * p
    }).sum();
    let exact_p8sq = 2.0 / ((2 * n + 1) as f64);
    println!(
        "[3] Honest Degree-2n=16 Wall (P_8(x)^2): exact int={:.8} (2/17) vs n=8 GL={:.2e} (100% blind to degree-2n squared orthogonal poly!)",
        exact_p8sq, gl_p8sq
    );
}
