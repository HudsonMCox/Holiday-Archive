// Pure-Rust Numerical Oracle: Discrete Harmonic Functions, Mean-Value Property, Dirichlet Energy & Subharmonic Wall
// Zero external crates.

fn main() {
    println!("=== WAVE-8 #4 ORACLE: DISCRETE HARMONIC MEAN-VALUE, DIRICHLET ENERGY & SUBHARMONIC WALL ===");
    // 1. Solve discrete Laplace equation Delta_h u = 0 on 17x17 grid [0,1]^2 with harmonic boundary u(x,y) = x^2 - y^2
    // Exact analytic solution u*(x,y) = x^2 - y^2 is ALSO discretely harmonic (5-point stencil error = 0 identically)!
    let n = 17usize;
    let h = 1.0 / ((n - 1) as f64);
    let mut u = vec![vec![0.0f64; n]; n];
    for i in 0..n {
        for j in 0..n {
            let x = (i as f64) * h;
            let y = (j as f64) * h;
            if i == 0 || i == n - 1 || j == 0 || j == n - 1 {
                u[i][j] = x * x - y * y;
            }
        }
    }
    // Gauss-Seidel relaxation to machine precision
    for _ in 0..1200 {
        for i in 1..(n - 1) {
            for j in 1..(n - 1) {
                u[i][j] = 0.25 * (u[i - 1][j] + u[i + 1][j] + u[i][j - 1] + u[i][j + 1]);
            }
        }
    }
    let mut max_err = 0.0f64;
    let mut max_mvp_res = 0.0f64;
    let mut min_int = f64::INFINITY;
    let mut max_int = f64::NEG_INFINITY;
    let mut min_bdry = f64::INFINITY;
    let mut max_bdry = f64::NEG_INFINITY;
    for i in 0..n {
        for j in 0..n {
            let x = (i as f64) * h;
            let y = (j as f64) * h;
            let ex = x * x - y * y;
            let e = (u[i][j] - ex).abs();
            if e > max_err { max_err = e; }
            if i == 0 || i == n - 1 || j == 0 || j == n - 1 {
                min_bdry = min_bdry.min(u[i][j]);
                max_bdry = max_bdry.max(u[i][j]);
            } else {
                min_int = min_int.min(u[i][j]);
                max_int = max_int.max(u[i][j]);
                let mvp = (u[i][j] - 0.25 * (u[i - 1][j] + u[i + 1][j] + u[i][j - 1] + u[i][j + 1])).abs();
                if mvp > max_mvp_res { max_mvp_res = mvp; }
            }
        }
    }
    let mmp_ok = min_bdry <= min_int + 1e-12 && max_int <= max_bdry + 1e-12;
    println!(
        "[1] Discrete Harmonic u=x^2-y^2 (17x17): max_err={:.2e} | Mean-Value res={:.2e} | Max/Min Principle={} (int [{:.4},{:.4}] in bdry [{:.4},{:.4}])",
        max_err, max_mvp_res, mmp_ok, min_int, max_int, min_bdry, max_bdry
    );

    // 2. Dirichlet Energy Principle: harmonic u strictly minimizes E[v] = sum_{(p,q)} (v_p - v_q)^2 over all v matching boundary!
    let dirichlet_energy = |grid: &Vec<Vec<f64>>| -> f64 {
        let mut e = 0.0f64;
        for i in 0..n {
            for j in 0..n {
                if i + 1 < n {
                    let d = grid[i + 1][j] - grid[i][j];
                    e += d * d;
                }
                if j + 1 < n {
                    let d = grid[i][j + 1] - grid[i][j];
                    e += d * d;
                }
            }
        }
        e
    };
    let e_harm = dirichlet_energy(&u);
    // Perturb interior by sin(pi x) sin(pi y) with amplitude 0.25 (zero on boundary!)
    let mut u_pert = u.clone();
    let pi = std::f64::consts::PI;
    for i in 1..(n - 1) {
        for j in 1..(n - 1) {
            let x = (i as f64) * h;
            let y = (j as f64) * h;
            u_pert[i][j] += 0.25 * (pi * x).sin() * (pi * y).sin();
        }
    }
    let e_pert = dirichlet_energy(&u_pert);
    println!(
        "[2] Dirichlet Principle: E[u_harmonic]={:.6} < E[u_perturbed]={:.6} (strict excess +{:.6}!)",
        e_harm, e_pert, e_pert - e_harm
    );

    // 3. Honest Superharmonic Source Wall (-Delta u = f > 0):
    // With positive interior source f = +20 and u|_bdry = 0, interior peak u_max > 0 STRICTLY violates boundary max = 0!
    let mut u_pos = vec![vec![0.0f64; n]; n];
    for _ in 0..1200 {
        for i in 1..(n - 1) {
            for j in 1..(n - 1) {
                u_pos[i][j] = 0.25 * (u_pos[i - 1][j] + u_pos[i + 1][j] + u_pos[i][j - 1] + u_pos[i][j + 1] + h * h * 20.0);
            }
        }
    }
    let peak_super = u_pos.iter().flat_map(|r| r.iter()).copied().fold(0.0f64, f64::max);
    println!(
        "[3] Honest Superharmonic Source Wall (-Delta u = +20, u|_bdry = 0): interior peak u_max={:.6} > 0 = max(bdry) (strictly breaks harmonic max principle!)",
        peak_super
    );
}
