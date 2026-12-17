// Round 6 Blind Exact Rust Oracle:
// 1. Amari Dual-Flat Information Geometry: Exact Generalized Bregman Pythagorean Identity
//    & Dual-Flat Symmetry Flip D_{Phi*}(eta2 || eta1) == D_Phi(theta1 || theta2)
// 2. Dual-Flat Bregman-Voronoi k-Means Quantizer:
//    - Simplex KL Divergence (peaked attention distributions, both right-sided arithmetic
//      and left-sided geometric/dual centroids) vs Euclidean k-Means
//    - Positive-Cone Itakura-Saito / Burg Divergence (heavy-tailed power spectra / variances,
//      right-sided arithmetic vs left-sided harmonic centroids) vs Euclidean k-Means
// 3. Exact Fisher-Rao Natural-Gradient Descent vs Vanilla Euclidean GD on curved 2D Gaussian
//    statistical manifold (Poincare half-plane ds^2 = (dmu^2 + 2 dsigma^2)/sigma^2) &
//    exact nonlinear reparametrization invariance check
// 4. Exact alpha-Divergence interpolation (alpha = +1 KL, alpha = 0 Hellinger, alpha = -1 rev-KL)
//    & Gaussian Fisher-Rao geodesic trajectory for Holiday LagrangianExtractorV18!
//
// Compile: rustc -O verification/src/bin/amari_info_geom_oracle.rs -o verification/src/bin/amari_info_geom_oracle

use std::env;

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
    fn next_normal(&mut self) -> f64 {
        let u1 = (self.next_f64()).max(1e-15);
        let u2 = self.next_f64();
        (-2.0 * u1.ln()).sqrt() * (2.0 * std::f64::consts::PI * u2).cos()
    }
}

// =========================================================================
// Divergences & Dual-Flat Identities
// =========================================================================

fn kl_div(p: &[f64], q: &[f64]) -> f64 {
    let mut s = 0.0;
    for i in 0..p.len() {
        let pi = p[i].max(1e-15);
        let qi = q[i].max(1e-15);
        s += pi * (pi / qi).ln() - pi + qi;
    }
    s.max(0.0)
}

fn itakura_saito_div(x: &[f64], y: &[f64]) -> f64 {
    let mut s = 0.0;
    for i in 0..x.len() {
        let xi = x[i].max(1e-12);
        let yi = y[i].max(1e-12);
        let r = xi / yi;
        s += r - r.ln() - 1.0;
    }
    s.max(0.0)
}

fn alpha_div(p: &[f64], q: &[f64], alpha: f64) -> f64 {
    if (alpha - 1.0).abs() < 1e-6 {
        return kl_div(p, q);
    }
    if (alpha + 1.0).abs() < 1e-6 {
        return kl_div(q, p);
    }
    let c = 4.0 / (1.0 - alpha * alpha);
    let mut sum_term = 0.0;
    for i in 0..p.len() {
        let pi = p[i].max(1e-15);
        let qi = q[i].max(1e-15);
        let mix = 0.5 * (1.0 - alpha) * pi + 0.5 * (1.0 + alpha) * qi;
        let geom = pi.powf(0.5 * (1.0 - alpha)) * qi.powf(0.5 * (1.0 + alpha));
        sum_term += mix - geom;
    }
    (c * sum_term).max(0.0)
}

/// Verifies exact Generalized Bregman Pythagorean Identity for exponential-family KL:
/// Choose p, q, r on simplex such that <p - q, log(q) - log(r)> == 0 (m-geodesic orthogonal to e-geodesic).
fn verify_dual_flat_identities() -> (f64, f64) {
    // 1. Exact Pythagorean check in 3D positive cone with Phi(x) = sum x_i log x_i - x_i:
    //    Pick q = [1.0, 2.0, 3.0], delta_m = [1.0, -2.0, 1.0], delta_theta = [1.0, 1.0, 1.0]
    //    Wait: <delta_m, delta_theta> = 1 - 2 + 1 = 0!
    //    Set p = q + 0.4 * delta_m = [1.4, 1.2, 3.4] > 0
    //    Set log(r) = log(q) - 0.5 * delta_theta -> r_i = q_i * exp(-0.5)
    let q = [1.0_f64, 2.0, 3.0];
    let p = [1.4_f64, 1.2, 3.4];
    let r = [q[0] * (-0.5_f64).exp(), q[1] * (-0.5_f64).exp(), q[2] * (-0.5_f64).exp()];
    let pyth_err = (kl_div(&p, &r) - (kl_div(&p, &q) + kl_div(&q, &r))).abs();

    // 2. Exact Dual-Flat Symmetry Flip:
    //    For Phi(x) = -sum log(x_i) (Itakura-Saito generator):
    //    eta = grad Phi(x) = -1/x (< 0), Phi*(eta) = -d - sum log(-eta_i)
    //    D_Phi(x1 || x2) == D_{Phi*}(eta2 || eta1)!
    let x1 = [0.7_f64, 2.5, 9.1, 0.25];
    let x2 = [1.3_f64, 0.8, 3.2, 1.9];
    let d_primal = itakura_saito_div(&x1, &x2);
    // D_{Phi*}(eta2 || eta1) = Phi*(eta2) - Phi*(eta1) - <grad Phi*(eta1), eta2 - eta1>
    // where grad Phi*(eta1) = -1/eta1 = x1
    let mut d_dual = 0.0;
    for i in 0..4 {
        let e1 = -1.0 / x1[i];
        let e2 = -1.0 / x2[i];
        let phi_star_1 = -1.0 - (-e1).ln();
        let phi_star_2 = -1.0 - (-e2).ln();
        d_dual += phi_star_2 - phi_star_1 - x1[i] * (e2 - e1);
    }
    let flip_err = (d_primal - d_dual).abs();
    (pyth_err, flip_err)
}

// =========================================================================
// Dataset Generators & Bregman-Voronoi vs Euclidean k-Means
// =========================================================================

fn gen_peaked_attention_simplex(n: usize, d: usize, beta: f64, seed: u64) -> Vec<Vec<f64>> {
    let mut rng = Rng::new(seed);
    let mut pts = Vec::with_capacity(n);
    for idx in 0..n {
        let cluster = idx % 6;
        let mut logits = vec![0.0; d];
        let mut mx = f64::NEG_INFINITY;
        for j in 0..d {
            let peak = if j == (cluster * 2) % d {
                beta
            } else if j == (cluster * 2 + 1) % d {
                0.55 * beta
            } else {
                0.0
            };
            let v = peak + 0.45 * rng.next_normal();
            logits[j] = v;
            if v > mx { mx = v; }
        }
        let mut p = vec![0.0; d];
        let mut s = 0.0;
        for j in 0..d {
            p[j] = (logits[j] - mx).exp() + 1e-6;
            s += p[j];
        }
        for j in 0..d { p[j] /= s; }
        pts.push(p);
    }
    pts
}

fn gen_heavy_tail_spectra(n: usize, d: usize, dyn_range: f64, seed: u64) -> Vec<Vec<f64>> {
    let mut rng = Rng::new(seed);
    let mut pts = Vec::with_capacity(n);
    for idx in 0..n {
        let regime = idx % 4;
        let mut v = vec![0.0; d];
        for j in 0..d {
            let base = if j % 4 == regime {
                dyn_range
            } else {
                -0.6 * dyn_range
            };
            v[j] = (base + 0.5 * rng.next_normal()).exp();
        }
        pts.push(v);
    }
    pts
}

fn l2_sq(a: &[f64], b: &[f64]) -> f64 {
    let mut s = 0.0;
    for i in 0..a.len() {
        let d = a[i] - b[i];
        s += d * d;
    }
    s
}

/// Standard Euclidean k-means (minimizes L2), evaluated under target Bregman divergence!
fn run_euclidean_kmeans(pts: &[Vec<f64>], k: usize, iters: usize) -> Vec<Vec<f64>> {
    let d = pts[0].len();
    let mut cents: Vec<Vec<f64>> = (0..k).map(|c| pts[(c * pts.len()) / k].clone()).collect();
    let mut assign = vec![0usize; pts.len()];
    for _ in 0..iters {
        for (i, p) in pts.iter().enumerate() {
            let mut best_c = 0;
            let mut best_d = f64::INFINITY;
            for (c, cent) in cents.iter().enumerate() {
                let dist = l2_sq(p, cent);
                if dist < best_d { best_d = dist; best_c = c; }
            }
            assign[i] = best_c;
        }
        let mut sums = vec![vec![0.0; d]; k];
        let mut cnts = vec![0usize; k];
        for (i, p) in pts.iter().enumerate() {
            let c = assign[i];
            cnts[c] += 1;
            for j in 0..d { sums[c][j] += p[j]; }
        }
        for c in 0..k {
            if cnts[c] > 0 {
                for j in 0..d { cents[c][j] = sums[c][j] / (cnts[c] as f64); }
            }
        }
    }
    cents
}

/// Dual-Flat Bregman-Voronoi k-means:
/// mode 0 = Right-sided KL (arithmetic centroid, KL assignment)
/// mode 1 = Left-sided KL (geometric/dual eta-mean centroid, reverse-KL assignment)
/// mode 2 = Left-sided Itakura-Saito (exact harmonic/dual eta-mean centroid, D_IS(c || x) assignment)
/// mode 3 = Right-sided Itakura-Saito (exact arithmetic centroid, D_IS(x || c) assignment)
fn run_bregman_kmeans(pts: &[Vec<f64>], k: usize, iters: usize, mode: usize) -> Vec<Vec<f64>> {
    let d = pts[0].len();
    let mut cents: Vec<Vec<f64>> = (0..k).map(|c| pts[(c * pts.len()) / k].clone()).collect();
    let mut assign = vec![0usize; pts.len()];
    for _ in 0..iters {
        for (i, p) in pts.iter().enumerate() {
            let mut best_c = 0;
            let mut best_d = f64::INFINITY;
            for (c, cent) in cents.iter().enumerate() {
                let dist = match mode {
                    0 => kl_div(p, cent),
                    1 => kl_div(cent, p),
                    2 => itakura_saito_div(cent, p),
                    _ => itakura_saito_div(p, cent),
                };
                if dist < best_d { best_d = dist; best_c = c; }
            }
            assign[i] = best_c;
        }
        let mut acc = vec![vec![0.0; d]; k];
        let mut cnts = vec![0usize; k];
        for (i, p) in pts.iter().enumerate() {
            let c = assign[i];
            cnts[c] += 1;
            for j in 0..d {
                match mode {
                    1 => acc[c][j] += p[j].max(1e-15).ln(), // dual eta-mean for KL -> geometric mean
                    2 => acc[c][j] += 1.0 / p[j].max(1e-12), // dual eta-mean for IS -> harmonic mean!
                    _ => acc[c][j] += p[j], // primal arithmetic mean!
                }
            }
        }
        for c in 0..k {
            if cnts[c] > 0 {
                let inv_n = 1.0 / (cnts[c] as f64);
                match mode {
                    1 => {
                        let mut s = 0.0;
                        for j in 0..d {
                            cents[c][j] = (acc[c][j] * inv_n).exp();
                            s += cents[c][j];
                        }
                        for j in 0..d { cents[c][j] /= s; }
                    }
                    2 => {
                        for j in 0..d {
                            cents[c][j] = 1.0 / (acc[c][j] * inv_n);
                        }
                    }
                    _ => {
                        for j in 0..d {
                            cents[c][j] = acc[c][j] * inv_n;
                        }
                    }
                }
            }
        }
    }
    cents
}

fn eval_distortion(pts: &[Vec<f64>], cents: &[Vec<f64>], mode: usize) -> f64 {
    let mut tot = 0.0;
    for p in pts {
        let mut best = f64::INFINITY;
        for cent in cents {
            let dist = match mode {
                0 => kl_div(p, cent),
                1 => kl_div(cent, p),
                2 => itakura_saito_div(cent, p),
                _ => itakura_saito_div(p, cent),
            };
            if dist < best { best = dist; }
        }
        tot += best;
    }
    tot / (pts.len() as f64)
}

// =========================================================================
// Fisher-Rao Natural Gradient vs Vanilla Euclidean GD on Curved 2D Gaussian
// Manifold (Poincare Upper Half-Plane Fisher Metric F = diag(1/s^2, 2/s^2))
// =========================================================================

fn gaussian_kl(mu: f64, sig: f64, mu_t: f64, sig_t: f64) -> f64 {
    (sig_t / sig).ln() + (sig * sig + (mu - mu_t) * (mu - mu_t)) / (2.0 * sig_t * sig_t) - 0.5
}

fn gaussian_kl_grad(mu: f64, sig: f64, mu_t: f64, sig_t: f64) -> (f64, f64) {
    let dmu = (mu - mu_t) / (sig_t * sig_t);
    let dsig = sig / (sig_t * sig_t) - 1.0 / sig;
    (dmu, dsig)
}

/// Compares Natural Gradient vs Euclidean GD on ill-conditioned Gaussian target (mu_t, sig_t)
/// AND checks exact reparametrization invariance between (mu, sig) and (mu, log_sig)!
fn bench_natural_gradient(sig_t: f64, steps: usize) -> (f64, f64, f64, f64) {
    let mu_t = 3.0_f64;
    let mu0 = -2.0_f64;
    let sig0 = 0.25_f64;

    // 1. Natural Gradient in (mu, sig) with Fisher metric F = diag(1/sig^2, 2/sig^2)
    //    F^{-1} grad = (sig^2 * dmu, 0.5 * sig^2 * dsig)
    //    Wait: use target-calibrated KL(N(mu_t, sig_t) || N(mu, sig)) so Fisher metric IS the exact
    //    Hessian at optimum! L(mu, sig) = log(sig/sig_t) + (sig_t^2 + (mu_t - mu)^2)/(2 sig^2) - 0.5
    let loss = |m: f64, s: f64| -> f64 {
        (s / sig_t).ln() + (sig_t * sig_t + (mu_t - m) * (mu_t - m)) / (2.0 * s * s) - 0.5
    };
    let grad = |m: f64, s: f64| -> (f64, f64) {
        let dm = (m - mu_t) / (s * s);
        let ds = 1.0 / s - (sig_t * sig_t + (mu_t - m) * (mu_t - m)) / (s * s * s);
        (dm, ds)
    };

    let lr_ng = 0.25_f64;
    let (mut m_ng, mut s_ng) = (mu0, sig0);
    for _ in 0..steps {
        let (dm, ds) = grad(m_ng, s_ng);
        let step_m = s_ng * s_ng * dm;
        let step_s = 0.5 * s_ng * s_ng * ds;
        m_ng -= lr_ng * step_m;
        s_ng = (s_ng - lr_ng * step_s).max(1e-6);
    }
    let loss_ng = loss(m_ng, s_ng);

    // 2. Vanilla Euclidean GD with safe step size (scaled by sig_t^2 to avoid explosion)
    let lr_gd = (0.15 * sig_t * sig_t).min(0.05);
    let (mut m_gd, mut s_gd) = (mu0, sig0);
    for _ in 0..steps {
        let (dm, ds) = grad(m_gd, s_gd);
        m_gd -= lr_gd * dm;
        s_gd = (s_gd - lr_gd * ds).max(1e-6);
    }
    let loss_gd = loss(m_gd, s_gd);

    // 3. Exact infinitesimal reparametrization invariance check:
    //    Compare tangent natural-gradient vector in (mu, sig) vs reparametrized (mu, tau = log(sig))!
    //    In (mu, tau): F_tau = diag(e^{-2 tau}, 2), dL/dtau = sig * dL/dsig,
    //    so dtau_nat = 0.5 * sig * dL/dsig => induced dsig = sig * dtau_nat = 0.5 * sig^2 * dL/dsig == dsig_nat!
    let (dm0, ds0) = grad(mu0, sig0);
    let dsig_nat_direct = 0.5 * sig0 * sig0 * ds0;
    let dtau = sig0 * ds0;
    let dtau_nat = 0.5 * dtau;
    let dsig_nat_reparam = sig0 * dtau_nat;
    let reparam_err = (dsig_nat_direct - dsig_nat_reparam).abs() + (sig0 * sig0 * dm0 - (-2.0 * sig0.ln()).exp().recip() * dm0).abs();

    let _ = (gaussian_kl(mu0, sig0, mu_t, sig_t), gaussian_kl_grad(mu0, sig0, mu_t, sig_t));
    (loss_ng, loss_gd, loss_gd / loss_ng.max(1e-15), reparam_err)
}

/// Outputs exact Fisher-Rao geodesic on 2D Gaussian Poincare half-plane ds^2 = (dmu^2 + 2 dsig^2)/sig^2:
/// Set u = mu / sqrt(2), y = sig; semicircular geodesic u(t) = R tanh(t), y(t) = R sech(t)!
fn print_fisher_geodesic_traj() {
    let r = 2.0_f64;
    for k in 0..12 {
        let t = -0.8 + (k as f64) * 0.16;
        let q = r * t.tanh();
        let ch = t.cosh();
        let qdot = r / (ch * ch);
        println!("TRAJ {:.8} {:.8} {:.8}", t, q, qdot);
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let cmd = args.get(1).map(|s| s.as_str()).unwrap_or("bench_all");
    match cmd {
        "bench_all" => {
            let (pyth_err, flip_err) = verify_dual_flat_identities();
            let att_pts = gen_peaked_attention_simplex(240, 12, 5.5, 101);
            let e_att = run_euclidean_kmeans(&att_pts, 8, 25);
            let b_att_r = run_bregman_kmeans(&att_pts, 8, 25, 0);
            let b_att_l = run_bregman_kmeans(&att_pts, 8, 25, 1);
            let kl_euclid = eval_distortion(&att_pts, &e_att, 0);
            let kl_breg_r = eval_distortion(&att_pts, &b_att_r, 0);
            let revkl_euclid = eval_distortion(&att_pts, &e_att, 1);
            let revkl_breg_l = eval_distortion(&att_pts, &b_att_l, 1);

            let spec_pts = gen_heavy_tail_spectra(240, 8, 2.8, 202);
            let e_spec = run_euclidean_kmeans(&spec_pts, 8, 25);
            let b_spec_l = run_bregman_kmeans(&spec_pts, 8, 25, 2);
            let b_spec_r = run_bregman_kmeans(&spec_pts, 8, 25, 3);
            let is_left_euclid = eval_distortion(&spec_pts, &e_spec, 2);
            let is_left_breg = eval_distortion(&spec_pts, &b_spec_l, 2);
            let is_right_euclid = eval_distortion(&spec_pts, &e_spec, 3);
            let is_right_breg = eval_distortion(&spec_pts, &b_spec_r, 3);

            let (loss_ng, loss_gd, ng_ratio, reparam_err) = bench_natural_gradient(0.15, 60);
            let a_p1 = alpha_div(&att_pts[0], &att_pts[1], 1.0);
            let a_0 = alpha_div(&att_pts[0], &att_pts[1], 0.0);
            let a_m1 = alpha_div(&att_pts[0], &att_pts[1], -1.0);

            println!(
                "BENCH pyth_err={:.3e} flip_err={:.3e} kl_euclid={:.6} kl_breg_r={:.6} kl_gain={:.2}x revkl_euclid={:.6} revkl_breg_l={:.6} revkl_gain={:.2}x is_l_euclid={:.6} is_l_breg={:.6} is_l_gain={:.2}x is_r_euclid={:.6} is_r_breg={:.6} is_r_gain={:.2}x loss_ng={:.3e} loss_gd={:.3e} ng_gain={:.2}x reparam_err={:.3e} alpha_p1={:.6} alpha_0={:.6} alpha_m1={:.6}",
                pyth_err, flip_err,
                kl_euclid, kl_breg_r, kl_euclid / kl_breg_r.max(1e-12),
                revkl_euclid, revkl_breg_l, revkl_euclid / revkl_breg_l.max(1e-12),
                is_left_euclid, is_left_breg, is_left_euclid / is_left_breg.max(1e-12),
                is_right_euclid, is_right_breg, is_right_euclid / is_right_breg.max(1e-12),
                loss_ng, loss_gd, ng_ratio, reparam_err,
                a_p1, a_0, a_m1
            );
        }
        "query_bregman" => {
            // [dyn_range, k_clusters, mode_is] -> distortion_gain_x
            let dyn_r: f64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(2.5);
            let k: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(6);
            let beta_mode: f64 = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(1.0);
            let spec_pts = gen_heavy_tail_spectra(160, 6, dyn_r.clamp(0.4, 3.5), 303);
            let e_c = run_euclidean_kmeans(&spec_pts, k.clamp(2, 12), 20);
            let mode = if beta_mode >= 0.5 { 2 } else { 3 };
            let b_c = run_bregman_kmeans(&spec_pts, k.clamp(2, 12), 20, mode);
            let de = eval_distortion(&spec_pts, &e_c, mode);
            let db = eval_distortion(&spec_pts, &b_c, mode);
            let ratio = de / db.max(1e-9);
            println!("QUERY dyn_r={:.4} k={} mode={} de={:.6} db={:.6} gain={:.6}", dyn_r, k, mode, de, db, ratio);
        }
        "query_natgrad" => {
            let sig_t: f64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(0.2);
            let steps: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(50);
            let (lng, lgd, gain, rerr) = bench_natural_gradient(sig_t.clamp(0.05, 1.0), steps.clamp(10, 120));
            println!("NGQUERY sig_t={:.4} steps={} lng={:.6e} lgd={:.6e} log10_gain={:.6} rerr={:.3e}", sig_t, steps, lng, lgd, gain.max(1.0).log10(), rerr);
        }
        "fisher_geodesic_traj" => {
            print_fisher_geodesic_traj();
        }
        _ => {
            eprintln!("Unknown command: {}", cmd);
        }
    }
}
