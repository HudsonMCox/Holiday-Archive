// Pure-Rust Numerical Oracle: 1D Heat Equation Crank-Nicolson Unconditional Stability vs Explicit FTCS r=1/2 Blowup Wall
// Zero external crates, exact Thomas O(N) tridiagonal solver.

fn solve_tridiag(a: &[f64], b: &[f64], c: &[f64], d: &[f64]) -> Vec<f64> {
    let n = d.len();
    let mut cp = vec![0.0f64; n];
    let mut dp = vec![0.0f64; n];
    cp[0] = c[0] / b[0];
    dp[0] = d[0] / b[0];
    for i in 1..n {
        let denom = b[i] - a[i] * cp[i - 1];
        cp[i] = c[i] / denom;
        dp[i] = (d[i] - a[i] * dp[i - 1]) / denom;
    }
    let mut x = vec![0.0f64; n];
    x[n - 1] = dp[n - 1];
    for i in (0..(n - 1)).rev() {
        x[i] = dp[i] - cp[i] * x[i + 1];
    }
    x
}

fn main() {
    println!("=== WAVE-8 #7 ORACLE: HEAT EQUATION CRANK-NICOLSON UNCONDITIONAL STABILITY & FTCS WALL ===");
    let pi = std::f64::consts::PI;
    // Domain [0, 1], u(0,t)=u(1,t)=0, u(x,0) = sin(pi x), exact u(x,t) = exp(-pi^2 t) sin(pi x)
    let m = 32usize; // interior nodes 1..m-1 -> n = 31
    let n = m - 1;
    let dx = 1.0 / (m as f64);

    // 1. High-CFL test r = dt / dx^2 = 4.0 (8x ABOVE explicit FTCS limit r <= 0.5!) over T = 0.25 (64 steps)
    let r_big = 4.0f64;
    let dt = r_big * dx * dx;
    let steps = 64usize;
    let t_end = (steps as f64) * dt; // 0.25 exact!

    // Crank-Nicolson: (I - (r/2) L) u^{k+1} = (I + (r/2) L) u^k
    let mut u_cn: Vec<f64> = (1..m).map(|i| (pi * (i as f64) * dx).sin()).collect();
    let a_tri = vec![-0.5 * r_big; n];
    let b_tri = vec![1.0 + r_big; n];
    let c_tri = vec![-0.5 * r_big; n];
    let mut l2_mono_viol = 0usize;
    for _ in 0..steps {
        let e_prev: f64 = u_cn.iter().map(|v| v * v).sum();
        let mut rhs = vec![0.0f64; n];
        for i in 0..n {
            let left = if i > 0 { u_cn[i - 1] } else { 0.0 };
            let right = if i + 1 < n { u_cn[i + 1] } else { 0.0 };
            rhs[i] = 0.5 * r_big * left + (1.0 - r_big) * u_cn[i] + 0.5 * r_big * right;
        }
        u_cn = solve_tridiag(&a_tri, &b_tri, &c_tri, &rhs);
        let e_next: f64 = u_cn.iter().map(|v| v * v).sum();
        if e_next > e_prev + 1e-15 {
            l2_mono_viol += 1;
        }
    }
    let mut cn_err = 0.0f64;
    for i in 0..n {
        let x = ((i + 1) as f64) * dx;
        let exact = (-pi * pi * t_end).exp() * (pi * x).sin();
        cn_err = cn_err.max((u_cn[i] - exact).abs());
    }
    println!(
        "[1] Crank-Nicolson at r=4.0 (8x above FTCS limit, T={:.4}): max_err={:.3e} | L2-dissipation viol={}/{}",
        t_end, cn_err, l2_mono_viol, steps
    );

    // 2. Stable Explicit FTCS at r = 0.25 (< 0.5) over same T = 0.25 (1024 steps): verify exact convergence
    let r_safe = 0.25f64;
    let steps_safe = 1024usize;
    let mut u_ftcs_safe: Vec<f64> = (1..m).map(|i| (pi * (i as f64) * dx).sin()).collect();
    for _ in 0..steps_safe {
        let mut nxt = vec![0.0f64; n];
        for i in 0..n {
            let left = if i > 0 { u_ftcs_safe[i - 1] } else { 0.0 };
            let right = if i + 1 < n { u_ftcs_safe[i + 1] } else { 0.0 };
            nxt[i] = u_ftcs_safe[i] + r_safe * (left - 2.0 * u_ftcs_safe[i] + right);
        }
        u_ftcs_safe = nxt;
    }
    let mut safe_err = 0.0f64;
    for i in 0..n {
        let x = ((i + 1) as f64) * dx;
        let exact = (-pi * pi * t_end).exp() * (pi * x).sin();
        safe_err = safe_err.max((u_ftcs_safe[i] - exact).abs());
    }
    println!(
        "[2] Explicit FTCS (r=0.25 <= 0.5, 1024 steps): max_err={:.3e} (16x more steps needed than Crank-Nicolson!)",
        safe_err
    );

    // 3. Honest Explicit FTCS von Neumann Instability Wall (r = 0.60 > 0.5):
    // Highest Fourier mode has amplification G = 1 - 4 r = -1.40 (|G| = 1.4 > 1) -> exponential checkerboard blowup!
    let r_bad = 0.60f64;
    let mut u_bad: Vec<f64> = (1..m).map(|i| {
        let x = (i as f64) * dx;
        (pi * x).sin() + 1e-6 * if i % 2 == 0 { 1.0 } else { -1.0 }
    }).collect();
    for _ in 0..100 {
        let mut nxt = vec![0.0f64; n];
        for i in 0..n {
            let left = if i > 0 { u_bad[i - 1] } else { 0.0 };
            let right = if i + 1 < n { u_bad[i + 1] } else { 0.0 };
            nxt[i] = u_bad[i] + r_bad * (left - 2.0 * u_bad[i] + right);
        }
        u_bad = nxt;
    }
    let max_bad = u_bad.iter().map(|v| v.abs()).fold(0.0f64, f64::max);
    println!(
        "[3] Honest Explicit FTCS Wall (r=0.60 > 0.5, 100 steps): peak |u|={:.3e} (catastrophic von Neumann blowup!)",
        max_bad
    );
}
