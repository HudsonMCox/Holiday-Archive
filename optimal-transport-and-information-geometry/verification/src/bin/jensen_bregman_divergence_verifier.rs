// Pure-Rust exact numerical oracle for Wave-14 Batch 2 (Suite 161):
// Jensen-Bregman Gap Identity, Generalized Pythagorean Theorem & Concave/Asymmetry Failure Wall
// Zero external crates; compiles with `rustc -O`.

fn kl_gen(p: &[f64]) -> f64 {
    p.iter().map(|&x| x * x.ln() - x).sum()
}

fn kl_grad(p: &[f64]) -> Vec<f64> {
    p.iter().map(|&x| x.ln()).collect()
}

fn bregman_kl(p: &[f64], q: &[f64]) -> f64 {
    let gp = kl_gen(p);
    let gq = kl_gen(q);
    let dq = kl_grad(q);
    let ip: f64 = p.iter().zip(q.iter()).zip(dq.iter()).map(|((&pi, &qi), &dqi)| (pi - qi) * dqi).sum();
    gp - gq - ip
}

// Itakura-Saito generator f(x) = -ln(x) on R_{>0}
fn bregman_is(x: f64, y: f64) -> f64 {
    (x / y) - (x / y).ln() - 1.0
}

fn main() {
    // 1. Exact Jensen-Bregman identity: E[f(X)] - f(E[X]) == E[D_f(X || E[X])]
    // Test on negative entropy f(x) = x ln x - x and Itakura-Saito f(x) = -ln(x)
    let weights = [0.20, 0.35, 0.30, 0.15];
    let xs = [0.5_f64, 1.5, 3.0, 6.0];
    let mu: f64 = weights.iter().zip(xs.iter()).map(|(w, x)| w * x).sum(); // 2.425

    // Negative entropy
    let ef_kl: f64 = weights.iter().zip(xs.iter()).map(|(w, x)| w * (x * x.ln() - x)).sum();
    let f_mu_kl = mu * mu.ln() - mu;
    let jensen_gap_kl = ef_kl - f_mu_kl;
    let mean_breg_kl: f64 = weights
        .iter()
        .zip(xs.iter())
        .map(|(w, x)| w * (x * (x / mu).ln() - x + mu))
        .sum();
    let jb_err_kl = (jensen_gap_kl - mean_breg_kl).abs();

    // Itakura-Saito
    let ef_is: f64 = weights.iter().zip(xs.iter()).map(|(w, x)| w * (-x.ln())).sum();
    let f_mu_is = -mu.ln();
    let jensen_gap_is = ef_is - f_mu_is;
    let mean_breg_is: f64 = weights.iter().zip(xs.iter()).map(|(w, x)| w * bregman_is(*x, mu)).sum();
    let jb_err_is = (jensen_gap_is - mean_breg_is).abs();

    // 2. Banerjee Universal Bregman Centroid Optimality:
    // For ANY perturbation delta != 0, E[D_f(X || mu + delta)] - E[D_f(X || mu)] == D_f(mu || mu + delta) > 0!
    let mu_pert = mu + 0.45;
    let cost_opt_is = mean_breg_is;
    let cost_pert_is: f64 = weights.iter().zip(xs.iter()).map(|(w, x)| w * bregman_is(*x, mu_pert)).sum();
    let centroid_excess_err = ((cost_pert_is - cost_opt_is) - bregman_is(mu, mu_pert)).abs();

    // 3. Generalized Bregman Three-Point Identity on 3D simplex:
    // D_f(p || q) = D_f(p || r) + D_f(r || q) + <p - r, grad f(r) - grad f(q)>
    let p = [0.60, 0.30, 0.10];
    let r = [0.40, 0.35, 0.25];
    let q = [0.15, 0.25, 0.60];
    let lhs_3pt = bregman_kl(&p, &q);
    let gr = kl_grad(&r);
    let gq = kl_grad(&q);
    let cross: f64 = (0..3).map(|i| (p[i] - r[i]) * (gr[i] - gq[i])).sum();
    let rhs_3pt = bregman_kl(&p, &r) + bregman_kl(&r, &q) + cross;
    let three_pt_err = (lhs_3pt - rhs_3pt).abs();

    // 4. Honest Failure Wall A: Concave Jensen Inversion on f(x) = sqrt(x)
    // E[sqrt(X)] - sqrt(E[X]) < 0 (strictly negative!)
    let ef_sqrt: f64 = weights.iter().zip(xs.iter()).map(|(w, x)| w * x.sqrt()).sum();
    let concave_gap = ef_sqrt - mu.sqrt();

    // 5. Honest Failure Wall B: Bregman Asymmetry & Triangle Inequality Violation
    // D_KL(p || q) != D_KL(q || p), and D_KL(p || q) > D_KL(p || r) + D_KL(r || q)!
    let d_pq = bregman_kl(&p, &q);
    let d_qp = bregman_kl(&q, &p);
    let asym_gap = (d_pq - d_qp).abs();
    let tri_violation = d_pq - (bregman_kl(&p, &r) + bregman_kl(&r, &q));

    assert!(jb_err_kl < 1e-14, "jb_err_kl={}", jb_err_kl);
    assert!(jb_err_is < 1e-14, "jb_err_is={}", jb_err_is);
    assert!(centroid_excess_err < 1e-14, "centroid_excess_err={}", centroid_excess_err);
    assert!(three_pt_err < 1e-14, "three_pt_err={}", three_pt_err);
    assert!(concave_gap < -0.1, "concave inversion wall failed: {}", concave_gap);
    assert!(asym_gap > 0.1, "asymmetry wall failed: {}", asym_gap);
    assert!(tri_violation > 0.1, "triangle violation wall failed: {}", tri_violation);

    println!(
        "JENSEN_BREGMAN_DIVERGENCE_ORACLE PASS | mu={:.4} jensen_kl={:.6} jb_err_kl={:.3e} jensen_is={:.6} jb_err_is={:.3e} centroid_excess_err={:.3e} three_pt_err={:.3e} | WALL_CONCAVE_ASYM concave_gap={:.6} d_pq={:.6} d_qp={:.6} asym_gap={:.6} tri_violation={:.6}",
        mu, jensen_gap_kl, jb_err_kl, jensen_gap_is, jb_err_is, centroid_excess_err, three_pt_err,
        concave_gap, d_pq, d_qp, asym_gap, tri_violation
    );
}
