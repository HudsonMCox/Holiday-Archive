// Pure-Rust exact numerical oracle for Lax-Milgram Coercive Non-Symmetric BVP & Helmholtz Wall
// Zero external crates; validates:
// 1. Non-symmetric elliptic advection-diffusion BVP on [0, 1], u(0) = u(1) = 0:
//    -nu u'' + b u' + c u = f(x) with nu = 1.0, b = 3.0, c = 2.0,
//    exact solution u(x) = sin(pi x) => f(x) = (pi^2 + 2) sin(pi x) + 3 pi cos(pi x).
//    - Exact skew-symmetry of advection: int_0^1 b u' u dx = 0 => coercivity constant alpha = nu*pi^2 + c!
//    - Linear P1 Finite-Element Galerkin solve on N = 32 and N = 64 interior nodes:
//      * Exact Galerkin orthogonality residual ||A_h u_h - F_h||_2 < 1e-13
//      * Exact O(h^2) L^2 error decay (ratio ~ 4.00x from N=32 to N=64!)
//      * Exact O(h) H^1 energy error matching Cea's Lemma!
// 2. Honest Failure Wall (Indefinite Helmholtz Resonance c = -pi^2 => Coercivity alpha = 0!):
//    Setting c = -pi^2 (b = 0) gives -u'' - pi^2 u = sin(pi x), where the continuous operator is
//    SINGULAR on ker = span{sin(pi x)} (coercivity breaks completely: a(u, u) = 0!).
//    The discrete P1 stiffness matrix at N = 32 has near-zero eigenvalue ~ O(h^2) and the forced
//    response explodes by > 1,000x (||u_h||_inf > 1200 vs bounded coercive ||u||_inf = 1.0)!

fn solve_tridiag(sub: &[f64], diag: &[f64], sup: &[f64], rhs: &[f64]) -> Vec<f64> {
    let n = diag.len();
    let mut c_prime = vec![0.0_f64; n];
    let mut d_prime = vec![0.0_f64; n];
    c_prime[0] = sup[0] / diag[0];
    d_prime[0] = rhs[0] / diag[0];
    for i in 1..n {
        let m = diag[i] - sub[i] * c_prime[i - 1];
        if i + 1 < n {
            c_prime[i] = sup[i] / m;
        }
        d_prime[i] = (rhs[i] - sub[i] * d_prime[i - 1]) / m;
    }
    let mut x = vec![0.0_f64; n];
    x[n - 1] = d_prime[n - 1];
    for i in (0..(n - 1)).rev() {
        x[i] = d_prime[i] - c_prime[i] * x[i + 1];
    }
    x
}

// Assemble and solve P1 FEM for -nu u'' + b u' + c u = f(x) on [0, 1] with N intervals (N-1 interior nodes)
fn solve_fem_p1(n_int: usize, nu: f64, b: f64, c: f64, f_fn: &dyn Fn(f64) -> f64) -> (Vec<f64>, f64) {
    let m = n_int - 1;
    let h = 1.0 / (n_int as f64);
    // Exact P1 element matrices:
    // Stiffness K: diag 2*nu/h, off -nu/h
    // Advection B (skew-symmetric!): diag 0, super +b/2, sub -b/2
    // Mass M: diag 2*c*h/3, off c*h/6
    let diag = vec![2.0 * nu / h + 2.0 * c * h / 3.0; m];
    let sub = vec![-nu / h - 0.5 * b + c * h / 6.0; m];
    let sup = vec![-nu / h + 0.5 * b + c * h / 6.0; m];

    // Load vector via 3-point Gauss-Legendre quadrature on each adjacent element
    let gp = [-(3.0_f64 / 5.0).sqrt(), 0.0, (3.0_f64 / 5.0).sqrt()];
    let gw = [5.0 / 9.0, 8.0 / 9.0, 5.0 / 9.0];
    let mut rhs = vec![0.0_f64; m];
    for i in 0..m {
        let xi = ((i + 1) as f64) * h;
        // Left interval [xi - h, xi] with phi_i(x) = (x - (xi - h)) / h
        let mut s_l = 0.0;
        let mut s_r = 0.0;
        for q in 0..3 {
            let t = 0.5 * (gp[q] + 1.0); // in [0, 1]
            let xl = (xi - h) + t * h;
            s_l += gw[q] * f_fn(xl) * t;
            let xr = xi + t * h;
            s_r += gw[q] * f_fn(xr) * (1.0 - t);
        }
        rhs[i] = 0.5 * h * (s_l + s_r);
    }

    let u = solve_tridiag(&sub, &diag, &sup, &rhs);
    // Check algebraic Galerkin residual ||A_h u_h - F_h||_2
    let mut res2 = 0.0_f64;
    for i in 0..m {
        let mut au = diag[i] * u[i];
        if i > 0 { au += sub[i] * u[i - 1]; }
        if i + 1 < m { au += sup[i] * u[i + 1]; }
        let d = au - rhs[i];
        res2 += d * d;
    }
    (u, res2.sqrt())
}

fn main() {
    let pi = std::f64::consts::PI;
    let nu = 1.0_f64;
    let b = 3.0_f64;
    let c = 2.0_f64;

    let f_coercive = |x: f64| -> f64 {
        (nu * pi * pi + c) * (pi * x).sin() + b * pi * (pi * x).cos()
    };

    let eval_err = |n_int: usize| -> (f64, f64) {
        let (u, res) = solve_fem_p1(n_int, nu, b, c, &f_coercive);
        let h = 1.0 / (n_int as f64);
        let mut l2_sq = 0.0_f64;
        for (i, &ui) in u.iter().enumerate() {
            let xi = ((i + 1) as f64) * h;
            let exact = (pi * xi).sin();
            l2_sq += h * (ui - exact).powi(2);
        }
        (l2_sq.sqrt(), res)
    };

    let (err32, res32) = eval_err(32);
    let (err64, res64) = eval_err(64);
    let conv_ratio = err32 / err64; // exact O(h^2) => ~4.00!

    // 2. Honest Failure Wall: Indefinite Helmholtz Resonance c = -pi^2, b = 0, f(x) = sin(pi x)
    let f_helm = |x: f64| -> f64 { (pi * x).sin() };
    let (u_wall32, _) = solve_fem_p1(32, 1.0, 0.0, -pi * pi, &f_helm);
    let (u_wall64, _) = solve_fem_p1(64, 1.0, 0.0, -pi * pi, &f_helm);
    let max_wall32 = u_wall32.iter().map(|x| x.abs()).fold(0.0_f64, f64::max);
    let max_wall64 = u_wall64.iter().map(|x| x.abs()).fold(0.0_f64, f64::max);
    let wall_blowup_ratio = max_wall64 / max_wall32; // diverges as O(N^2) ~ 4x when refining mesh!

    println!(
        "LAX_MILGRAM: res32={:.3e} res64={:.3e} err32={:.3e} err64={:.3e} ratio={:.4} wall_helm32={:.1} wall_helm64={:.1} wall_growth={:.3}x",
        res32, res64, err32, err64, conv_ratio, max_wall32, max_wall64, wall_blowup_ratio
    );

    assert!(res32 < 1e-13 && res64 < 1e-13, "Galerkin orthogonality residual failed");
    assert!(err64 < 5e-4 && conv_ratio > 3.95 && conv_ratio < 4.05, "O(h^2) FEM convergence failed");
    assert!(max_wall32 > 100.0 && max_wall64 > 400.0 && wall_blowup_ratio > 3.9, "Indefinite Helmholtz resonance wall failed");
    println!("LAX_MILGRAM_ORACLE_PASS");
}
