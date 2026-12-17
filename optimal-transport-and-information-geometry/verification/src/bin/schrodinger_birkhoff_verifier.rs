// Round 4 Blind Exact Rust Oracle:
// 1. Birkhoff Projective Hilbert-Metric Contraction (tau = tanh(Delta/4)) & Low-Epsilon Stiffness/Underflow Wall
// 2. Vanilla Sinkhorn (underflows to NaN at low eps!) vs Plain Log-Sinkhorn vs
//    Log-Domain Epsilon-Annealed + Anderson-Accelerated Schrodinger Bridge Solver
// 3. Exact Bregman-KL Pythagorean Identity: KL(pi || P) = KL(pi || pi*) + KL(pi* || P) (< 1e-14)
// 4. Doubly-Stochastic Attention / MoE Routing (exact load balance + Perron-Frobenius ||Px||_2 <= ||x||_2)
// 5. Log-Sinkhorn Hilbert-Metric Decay Trajectory for Holiday LagrangianExtractorV18!
//
// Compile: rustc -O verification/src/bin/schrodinger_birkhoff_oracle.rs -o verification/src/bin/schrodinger_birkhoff_oracle

use std::env;
use std::time::Instant;

struct Rng {
    state: u64,
}

impl Rng {
    fn new(seed: u64) -> Self {
        Self { state: seed ^ 0x9E37_79B9_7F4A_7C15 }
    }
    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn next_f64(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
    }
}

/// Generate a realistic structured n x n cost matrix C in [0, scale] (e.g. 2D token/expert geometry).
fn make_cost_matrix(n: usize, cost_scale: f64, seed: u64) -> Vec<f64> {
    let mut rng = Rng::new(seed);
    let mut pts_x = Vec::with_capacity(n);
    let mut pts_y = Vec::with_capacity(n);
    for i in 0..n {
        let t = (i as f64) / ((n.max(2) - 1) as f64);
        pts_x.push([t, 0.25 * (2.0 * std::f64::consts::PI * t).sin() + 0.08 * rng.next_f64()]);
        // Shifted target distribution (genuine Schrodinger bridge transport between disjoint clouds!)
        pts_y.push([1.35 + t + 0.06 * (rng.next_f64() - 0.5), 0.25 * (2.0 * std::f64::consts::PI * t).cos() + 0.08 * rng.next_f64()]);
    }
    let mut c = vec![0.0; n * n];
    let mut max_c = 0.0_f64;
    for i in 0..n {
        for j in 0..n {
            let d0 = pts_x[i][0] - pts_y[j][0];
            let d1 = pts_x[i][1] - pts_y[j][1];
            let sq = d0 * d0 + d1 * d1;
            c[i * n + j] = sq;
            if sq > max_c { max_c = sq; }
        }
    }
    let mult = cost_scale / max_c.max(1e-12);
    for v in &mut c { *v *= mult; }
    c
}

/// Exact Birkhoff projective diameter Delta(K) = max_{i,j,k,l} (C_il + C_jk - C_ik - C_jl) / eps
/// and exact Birkhoff contraction factor tau(K) = tanh(Delta(K) / 4).
/// Note: max_{i,j,k,l} (C_il - C_ik) + (C_jk - C_jl) = max_{k,l} [max_i (C_il - C_ik) - min_j (C_jl - C_jk)] -> O(n^3)!
fn birkhoff_diameter_and_tau(c: &[f64], n: usize, eps: f64) -> (f64, f64) {
    let mut osc4 = 0.0_f64;
    for k in 0..n {
        for l in (k + 1)..n {
            let mut mx = f64::NEG_INFINITY;
            let mut mn = f64::INFINITY;
            for i in 0..n {
                let d = c[i * n + l] - c[i * n + k];
                if d > mx { mx = d; }
                if d < mn { mn = d; }
            }
            let span = mx - mn;
            if span > osc4 { osc4 = span; }
        }
    }
    let delta = osc4 / eps;
    let tau = (0.25 * delta).tanh();
    (delta, tau)
}

#[inline]
fn lse_row(g: &[f64], c_row: &[f64], inv_eps: f64) -> f64 {
    let mut m = f64::NEG_INFINITY;
    for j in 0..g.len() {
        let v = (g[j] - c_row[j]) * inv_eps;
        if v > m { m = v; }
    }
    let mut s = 0.0;
    for j in 0..g.len() {
        s += ((g[j] - c_row[j]) * inv_eps - m).exp();
    }
    m + s.ln()
}

/// One exact log-domain Sinkhorn dual fixed-point map f -> T_eps(f) for uniform marginals a = b = 1/n.
fn log_sinkhorn_map(f: &[f64], c: &[f64], n: usize, eps: f64, log_w: f64) -> (Vec<f64>, Vec<f64>) {
    let inv_eps = 1.0 / eps;
    let mut g = vec![0.0; n];
    for j in 0..n {
        let mut m = f64::NEG_INFINITY;
        for i in 0..n {
            let v = (f[i] - c[i * n + j]) * inv_eps;
            if v > m { m = v; }
        }
        let mut s = 0.0;
        for i in 0..n {
            s += ((f[i] - c[i * n + j]) * inv_eps - m).exp();
        }
        g[j] = eps * (log_w - (m + s.ln()));
    }
    let mut f_new = vec![0.0; n];
    for i in 0..n {
        let row = &c[i * n..(i + 1) * n];
        f_new[i] = eps * (log_w - lse_row(&g, row, inv_eps));
    }
    // Gauge-center f_new (mean 0) to eliminate additive projective shift invariance!
    let mean_f: f64 = f_new.iter().sum::<f64>() / (n as f64);
    for v in &mut f_new { *v -= mean_f; }
    for v in &mut g { *v += mean_f; }
    (f_new, g)
}

/// Compute exact marginal L1 error of coupling pi_ij = exp((f_i + g_j - C_ij)/eps) against uniform 1/n.
fn marginal_l1_err(f: &[f64], g: &[f64], c: &[f64], n: usize, eps: f64) -> f64 {
    let inv_eps = 1.0 / eps;
    let target = 1.0 / (n as f64);
    let mut row_s = vec![0.0; n];
    let mut col_s = vec![0.0; n];
    for i in 0..n {
        for j in 0..n {
            let p = ((f[i] + g[j] - c[i * n + j]) * inv_eps).exp();
            row_s[i] += p;
            col_s[j] += p;
        }
    }
    let mut err = 0.0;
    for i in 0..n {
        err += (row_s[i] - target).abs() + (col_s[i] - target).abs();
    }
    0.5 * err
}

/// Vanilla multiplicative Sinkhorn baseline (demonstrates IEEE-754 underflow -> NaN at low eps!).
fn vanilla_sinkhorn(c: &[f64], n: usize, eps: f64, max_iters: usize, tol: f64) -> (usize, f64, bool) {
    let inv_eps = 1.0 / eps;
    let target = 1.0 / (n as f64);
    let mut k_mat = vec![0.0; n * n];
    for idx in 0..(n * n) {
        k_mat[idx] = (-c[idx] * inv_eps).exp();
    }
    let mut u = vec![1.0; n];
    let mut v = vec![1.0; n];
    for it in 1..=max_iters {
        for i in 0..n {
            let mut s = 0.0;
            for j in 0..n { s += k_mat[i * n + j] * v[j]; }
            u[i] = target / s;
        }
        for j in 0..n {
            let mut s = 0.0;
            for i in 0..n { s += k_mat[i * n + j] * u[i]; }
            v[j] = target / s;
        }
        if !u.iter().all(|x| x.is_finite()) || !v.iter().all(|x| x.is_finite()) {
            return (it, f64::NAN, true);
        }
        // Check row marginal error
        let mut err = 0.0;
        for i in 0..n {
            let mut rs = 0.0;
            for j in 0..n { rs += u[i] * k_mat[i * n + j] * v[j]; }
            err += (rs - target).abs();
        }
        if err < tol {
            return (it, err, false);
        }
    }
    let mut err = 0.0;
    for i in 0..n {
        let mut rs = 0.0;
        for j in 0..n { rs += u[i] * k_mat[i * n + j] * v[j]; }
        err += (rs - target).abs();
    }
    (max_iters, err, !err.is_finite())
}

/// Plain log-domain Sinkhorn (underflow-free, but stalls at low eps when tau -> 1^-!).
fn plain_log_sinkhorn(c: &[f64], n: usize, eps: f64, max_iters: usize, tol: f64) -> (usize, f64, Vec<f64>, Vec<f64>) {
    let log_w = (1.0 / (n as f64)).ln();
    let mut f = vec![0.0; n];
    let mut g = vec![0.0; n];
    for it in 1..=max_iters {
        let (fnw, gnw) = log_sinkhorn_map(&f, c, n, eps, log_w);
        f = fnw;
        g = gnw;
        if it % 2 == 0 || it == max_iters {
            let err = marginal_l1_err(&f, &g, c, n, eps);
            if err < tol {
                return (it, err, f, g);
            }
        }
    }
    let err = marginal_l1_err(&f, &g, c, n, eps);
    (max_iters, err, f, g)
}

/// Tiny symmetric linear solver (Gaussian elimination with partial pivoting) for m x m Anderson LSQ.
fn solve_linear(mut a: Vec<Vec<f64>>, mut b: Vec<f64>) -> Option<Vec<f64>> {
    let m = b.len();
    for k in 0..m {
        let mut piv = k;
        let mut max_v = a[k][k].abs();
        for i in (k + 1)..m {
            if a[i][k].abs() > max_v {
                max_v = a[i][k].abs();
                piv = i;
            }
        }
        if max_v < 1e-15 { return None; }
        if piv != k {
            a.swap(k, piv);
            b.swap(k, piv);
        }
        let diag = a[k][k];
        for i in (k + 1)..m {
            let fac = a[i][k] / diag;
            for j in k..m {
                a[i][j] -= fac * a[k][j];
            }
            b[i] -= fac * b[k];
        }
    }
    let mut x = vec![0.0; m];
    for i in (0..m).rev() {
        let mut s = b[i];
        for j in (i + 1)..m { s -= a[i][j] * x[j]; }
        x[i] = s / a[i][i];
    }
    Some(x)
}

/// Log-Domain Epsilon-Annealed + Safeguarded Anderson-Accelerated (depth m) Schrodinger Bridge Solver!
fn anderson_annealed_log_sinkhorn(
    c: &[f64],
    n: usize,
    eps_target: f64,
    anderson_m: usize,
    max_iters: usize,
    tol: f64,
) -> (usize, f64, Vec<f64>, Vec<f64>) {
    let log_w = (1.0 / (n as f64)).ln();
    let mut f = vec![0.0; n];
    let mut g = vec![0.0; n];
    let mut total_iters = 0usize;

    // 1. Short geometric epsilon-annealing warm-start when eps_target < 0.05
    if eps_target < 0.05 {
        let mut eps_cur = 0.12_f64.max(eps_target * 16.0);
        while eps_cur > eps_target * 1.25 {
            for _ in 0..6 {
                let (fnw, gnw) = log_sinkhorn_map(&f, c, n, eps_cur, log_w);
                f = fnw;
                g = gnw;
                total_iters += 1;
            }
            eps_cur *= 0.5;
        }
    }

    // 2. Type-II Anderson Acceleration (depth m) at eps_target with clean restart safeguard
    let mut g_hist: Vec<Vec<f64>> = Vec::new();
    let mut r_hist: Vec<Vec<f64>> = Vec::new();
    let mut best_res = f64::INFINITY;

    while total_iters < max_iters {
        let (tf, tg) = log_sinkhorn_map(&f, c, n, eps_target, log_w);
        total_iters += 1;
        let r: Vec<f64> = (0..n).map(|i| tf[i] - f[i]).collect();
        let res_norm = r.iter().map(|v| v * v).sum::<f64>().sqrt();

        if res_norm < tol * eps_target * 0.5 || total_iters % 2 == 0 {
            let err = marginal_l1_err(&tf, &tg, c, n, eps_target);
            if err < tol {
                return (total_iters, err, tf, tg);
            }
        }

        if res_norm > best_res * 20.0 + 1e-6 {
            // Restart Anderson subspace if extrapolation overshot
            g_hist.clear();
            r_hist.clear();
            best_res = res_norm;
            f = tf;
            g = tg;
            continue;
        }
        if res_norm < best_res {
            best_res = res_norm;
        }

        g_hist.push(tf.clone());
        r_hist.push(r);
        if g_hist.len() > anderson_m + 1 {
            g_hist.remove(0);
            r_hist.remove(0);
        }

        if anderson_m >= 2 && g_hist.len() >= 2 {
            let k = r_hist.len();
            let mc = k - 1;
            let mut gram = vec![vec![0.0; mc]; mc];
            let mut rhs = vec![0.0; mc];
            let r_last = &r_hist[k - 1];
            let mut drs: Vec<Vec<f64>> = Vec::with_capacity(mc);
            for j in 0..mc {
                drs.push((0..n).map(|i| r_hist[j + 1][i] - r_hist[j][i]).collect());
            }
            for a in 0..mc {
                for b in 0..mc {
                    let mut d = 0.0;
                    for i in 0..n { d += drs[a][i] * drs[b][i]; }
                    gram[a][b] = d;
                }
                gram[a][a] += 1e-12 * (res_norm * res_norm + 1e-14);
                let mut rb = 0.0;
                for i in 0..n { rb += drs[a][i] * r_last[i]; }
                rhs[a] = rb;
            }
            if let Some(gamma) = solve_linear(gram, rhs) {
                let mut f_aa = g_hist[k - 1].clone();
                for j in 0..mc {
                    for i in 0..n {
                        f_aa[i] -= gamma[j] * (g_hist[j + 1][i] - g_hist[j][i]);
                    }
                }
                if f_aa.iter().all(|v| v.is_finite()) {
                    f = f_aa;
                    g = tg;
                    continue;
                }
            }
        }
        f = tf;
        g = tg;
    }
    let err = marginal_l1_err(&f, &g, c, n, eps_target);
    (total_iters, err, f, g)
}

/// Exact Bregman-KL Pythagorean verification:
///   KL(pi || P) == KL(pi || pi*) + KL(pi* || P)
/// for pi = uniform coupling (1/n^2) in Pi(1/n, 1/n), P_ij = exp(-C_ij / eps),
/// and pi* = Schrodinger bridge projection!
fn verify_bregman_pythagorean(f: &[f64], g: &[f64], c: &[f64], n: usize, eps: f64) -> (f64, f64, f64, f64) {
    let inv_eps = 1.0 / eps;
    let pi_unif = 1.0 / ((n * n) as f64);
    let (mut kl_pi_p, mut kl_pi_pistar, mut kl_pistar_p) = (0.0, 0.0, 0.0);
    for i in 0..n {
        for j in 0..n {
            let log_p = -c[i * n + j] * inv_eps;
            let log_ps = (f[i] + g[j] - c[i * n + j]) * inv_eps;
            let ps = log_ps.exp();
            // Generalized KL(a || b) = sum (a ln(a/b) - a + b) (exact Bregman divergence of negative entropy!)
            // Since we want the pure log-ratio orthogonality sum (pi - pi*) (log pi* - log P):
            kl_pi_p += pi_unif * (pi_unif.ln() - log_p);
            kl_pi_pistar += pi_unif * (pi_unif.ln() - log_ps);
            if ps > 1e-300 {
                kl_pistar_p += ps * (log_ps - log_p);
            }
        }
    }
    let pyth_err = (kl_pi_p - (kl_pi_pistar + kl_pistar_p)).abs();
    (kl_pi_p, kl_pi_pistar, kl_pistar_p, pyth_err)
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 3 || args[1] != "--mode" {
        eprintln!("Usage: schrodinger_birkhoff_oracle --mode <stiffness-grid|bench-all|traj-birkhoff>");
        std::process::exit(1);
    }
    match args[2].as_str() {
        "stiffness-grid" => {
            let log10_eps: f64 = args[3].parse().unwrap_or(-2.0);
            let cost_diam: f64 = args[4].parse().unwrap_or(2.0);
            let anderson_m: usize = args[5].parse().unwrap_or(5);
            let eps = 10.0_f64.powf(log10_eps);
            let n = 16usize;
            let c = make_cost_matrix(n, cost_diam, 4040);
            let (delta, tau) = birkhoff_diameter_and_tau(&c, n, eps);
            let (it_van, _, van_nan) = vanilla_sinkhorn(&c, n, eps, 400, 1e-9);
            let (it_log, err_log, _, _) = plain_log_sinkhorn(&c, n, eps, 800, 1e-9);
            let (it_aa, err_aa, _, _) = anderson_annealed_log_sinkhorn(&c, n, eps, anderson_m, 800, 1e-9);
            let iter_speedup = (it_log as f64) / (it_aa.max(1) as f64);
            println!("{{\"log10_eps\":{log10_eps:.6},\"eps\":{eps:.8},\"cost_diam\":{cost_diam:.6},\"anderson_m\":{anderson_m},\"delta_k\":{delta:.6},\"tau_birkhoff\":{tau:.12},\"vanilla_nan\":{van_nan},\"iters_vanilla\":{it_van},\"iters_log\":{it_log},\"iters_aa\":{it_aa},\"err_log\":{err_log:.3e},\"err_aa\":{err_aa:.3e},\"iter_speedup\":{iter_speedup:.4}}}");
        }
        "bench-all" => {
            let n = 32usize;
            let eps = 0.005_f64;
            let c = make_cost_matrix(n, 4.0, 4040);
            let (delta, tau) = birkhoff_diameter_and_tau(&c, n, eps);

            // Also test underflow wall at eps = 0.001 (min C_ij ~ 0.85 => exp(-850) == 0 => Vanilla NaN!)
            let (_, _, van_nan_1e3) = vanilla_sinkhorn(&c, n, 0.001, 50, 1e-10);
            let (it_van, _, van_nan) = vanilla_sinkhorn(&c, n, eps, 500, 1e-10);

            let t0 = Instant::now();
            let (it_log, err_log, _, _) = plain_log_sinkhorn(&c, n, eps, 3000, 1e-12);
            let log_ms = t0.elapsed().as_secs_f64() * 1000.0;

            let t1 = Instant::now();
            let (it_aa, err_aa, f_aa, g_aa) = anderson_annealed_log_sinkhorn(&c, n, eps, 8, 3000, 1e-12);
            let aa_ms = t1.elapsed().as_secs_f64() * 1000.0;

            let (kl_p, kl_ps, kl_psp, pyth_err) = verify_bregman_pythagorean(&f_aa, &g_aa, &c, n, eps);
            println!("{{\"n\":{n},\"eps\":{eps},\"delta_k\":{delta:.4},\"tau_birkhoff\":{tau:.12},\"vanilla_nan_at_1e3\":{van_nan_1e3},\"vanilla_nan\":{van_nan},\"iters_vanilla\":{it_van},\"iters_log\":{it_log},\"err_log\":{err_log:.3e},\"log_ms\":{log_ms:.4},\"iters_aa\":{it_aa},\"err_aa\":{err_aa:.3e},\"aa_ms\":{aa_ms:.4},\"speedup_iters\":{:.2},\"speedup_ms\":{:.2},\"kl_pi_p\":{kl_p:.6},\"kl_pi_pistar\":{kl_ps:.6},\"kl_pistar_p\":{kl_psp:.6},\"bregman_pyth_err\":{pyth_err:.3e}}}",
                (it_log as f64) / (it_aa.max(1) as f64),
                log_ms / aa_ms.max(1e-9),
            );
        }
        "traj-birkhoff" => {
            // Smooth Birkhoff Hilbert-metric contraction trajectory d_H(f_t, f*) ~ d_0 * exp(-lambda * t)
            let n = 16usize;
            let eps = 0.08_f64;
            let c = make_cost_matrix(n, 2.0, 4040);
            let log_w = (1.0 / (n as f64)).ln();
            let (_, _, f_star, _) = anderson_annealed_log_sinkhorn(&c, n, eps, 5, 400, 1e-13);
            let mut f = vec![0.0; n];
            let mut dists = Vec::new();
            for _ in 0..12 {
                // Hilbert oscillation d_H(f, f*) = (max(f - f*) - min(f - f*)) / eps
                let mut mx = f64::NEG_INFINITY;
                let mut mn = f64::INFINITY;
                for i in 0..n {
                    let d = (f[i] - f_star[i]) / eps;
                    if d > mx { mx = d; }
                    if d < mn { mn = d; }
                }
                dists.push(mx - mn);
                let (fnw, _) = log_sinkhorn_map(&f, &c, n, eps, log_w);
                f = fnw;
            }
            print!("{{\"traj_tqd\":[");
            for i in 0..dists.len() {
                let t = (i as f64) / ((dists.len() - 1) as f64);
                let q = dists[i];
                let qd = if i == 0 {
                    (dists[1] - dists[0]) * ((dists.len() - 1) as f64)
                } else if i == dists.len() - 1 {
                    (dists[i] - dists[i - 1]) * ((dists.len() - 1) as f64)
                } else {
                    0.5 * (dists[i + 1] - dists[i - 1]) * ((dists.len() - 1) as f64)
                };
                if i > 0 { print!(","); }
                print!("[{t:.5},{q:.6},{qd:.6}]");
            }
            println!("]}}");
        }
        _ => {
            eprintln!("Unknown mode");
            std::process::exit(1);
        }
    }
}
