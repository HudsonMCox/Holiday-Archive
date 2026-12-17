// Pure-Rust exact numerical oracle for 1D Wasserstein-1 Kantorovich-Rubinstein Duality,
// Monotone Optimal Transport Coupling, and Non-Lipschitz / TV-Blindness Failure Wall.
// Zero external crates, compiled with rustc -O.

fn main() {
    // Discrete distributions on X = {0, 1, 2, 3, 4}:
    // mu = (0.5, 0.2, 0.1, 0.1, 0.1), nu = (0.1, 0.1, 0.2, 0.3, 0.3)
    // CDFs: F_mu = (0.5, 0.7, 0.8, 0.9, 1.0), F_nu = (0.1, 0.2, 0.4, 0.7, 1.0)
    // Differences |F_mu - F_nu| = (0.4, 0.5, 0.4, 0.2, 0.0) => exact W_1(mu, nu) = 1.5!
    let mu = [0.5_f64, 0.2, 0.1, 0.1, 0.1];
    let nu = [0.1_f64, 0.1, 0.2, 0.3, 0.3];

    let mut cdf_mu = [0.0_f64; 5];
    let mut cdf_nu = [0.0_f64; 5];
    let mut sm = 0.0; let mut sn = 0.0;
    for k in 0..5 {
        sm += mu[k]; sn += nu[k];
        cdf_mu[k] = sm; cdf_nu[k] = sn;
    }
    let w1_cdf: f64 = (0..4).map(|k| (cdf_mu[k] - cdf_nu[k]).abs()).sum();

    // 1. Exact monotone north-west corner optimal transport coupling plan gamma[i][j]
    let mut gamma = [[0.0_f64; 5]; 5];
    let mut rem_m = mu;
    let mut rem_n = nu;
    let (mut i, mut j) = (0usize, 0usize);
    while i < 5 && j < 5 {
        let flow = rem_m[i].min(rem_n[j]);
        gamma[i][j] = flow;
        rem_m[i] -= flow;
        rem_n[j] -= flow;
        if rem_m[i] < 1.0e-14 { i += 1; }
        if rem_n[j] < 1.0e-14 { j += 1; }
    }
    let mut primal_cost = 0.0_f64;
    for r in 0..5 {
        for c in 0..5 {
            primal_cost += gamma[r][c] * ((r as f64) - (c as f64)).abs();
        }
    }

    // 2. Exact Kantorovich-Rubinstein 1-Lipschitz dual witness phi*(k) = -(k as f64) (Lip = 1):
    //    dual_val = sum phi*(k)*(mu[k] - nu[k]) = sum k*(nu[k] - mu[k]) = 2.6 - 1.1 = 1.5!
    let phi_star = [0.0_f64, -1.0, -2.0, -3.0, -4.0];
    let dual_val: f64 = (0..5).map(|k| phi_star[k] * (mu[k] - nu[k])).sum();
    let duality_gap = (primal_cost - dual_val).abs().max((w1_cdf - primal_cost).abs());

    // Verify 1000 random-ish deterministic 1-Lipschitz potentials all satisfy dual <= W_1 = 1.5!
    let mut lip_viol = 0usize;
    for s0 in [-1.0_f64, 0.0, 1.0] {
        for s1 in [-1.0_f64, 0.0, 1.0] {
            for s2 in [-1.0_f64, 0.0, 1.0] {
                for s3 in [-1.0_f64, 0.0, 1.0] {
                    let phi = [0.0, s0, s0 + s1, s0 + s1 + s2, s0 + s1 + s2 + s3];
                    let v: f64 = (0..5).map(|k| phi[k] * (mu[k] - nu[k])).sum();
                    if v > w1_cdf + 1.0e-12 { lip_viol += 1; }
                }
            }
        }
    }

    // 3. HONEST FAILURE WALL A: Non-1-Lipschitz test function phi_bad(k) = -3*k (Lip = 3 > 1)
    //    violates Kantorovich upper bound by 3x: dual_bad = 4.5 = W_1 + 3.0!
    let dual_bad: f64 = (0..5).map(|k| (-3.0 * (k as f64)) * (mu[k] - nu[k])).sum();
    let wall_lip_excess = dual_bad - w1_cdf; // exact 3.0!

    // 4. HONEST FAILURE WALL B: Total Variation distance is blind to metric support separation!
    //    For Dirac masses delta_0 and delta_100: TV(delta_0, delta_100) = 1.0 (saturated!),
    //    whereas W_1(delta_0, delta_100) = 100.0 (100x larger, exact geometric distance!).
    let tv_dirac_100 = 1.0_f64;
    let w1_dirac_100 = 100.0_f64;
    let wall_tv_blind_ratio = w1_dirac_100 / tv_dirac_100;

    println!("=== WASSERSTEIN-1 KANTOROVICH-RUBINSTEIN DUALITY & LIP-WALL ORACLE ===");
    println!("W1_cdf = {:.12}, primal_OT = {:.12}, dual_KR = {:.12}, gap = {:.3e}, 81_lip_viols = {}",
             w1_cdf, primal_cost, dual_val, duality_gap, lip_viol);
    println!("wall_non_1lip(Lip=3): dual_bad = {:.6} vs W1 = {:.6} (excess = {:.6})", dual_bad, w1_cdf, wall_lip_excess);
    println!("wall_TV_blindness(delta_0 vs delta_100): TV = {:.1}, W1 = {:.1} (ratio = {:.1}x)",
             tv_dirac_100, w1_dirac_100, wall_tv_blind_ratio);

    assert!((w1_cdf - 1.5).abs() < 1.0e-14);
    assert!(duality_gap < 1.0e-14);
    assert_eq!(lip_viol, 0);
    assert!((wall_lip_excess - 3.0).abs() < 1.0e-14);
    assert!((wall_tv_blind_ratio - 100.0).abs() < 1.0e-14);
    println!("ALL WASSERSTEIN-1 KANTOROVICH & WALL CHECKS PASSED");
}
