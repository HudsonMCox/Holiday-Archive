// Pure-Rust exact numerical oracle for Renyi Alpha-Divergence Monotonicity,
// Exact Bhattacharyya (alpha=1/2), Chi-Squared (alpha=2), KL Limit (alpha->1),
// and Worst-Case Tail Sensitivity (alpha=inf) / Asymmetry Failure Wall.
// Zero external crates, compiled with rustc -O.

fn renyi_div(p: &[f64], q: &[f64], alpha: f64) -> f64 {
    if (alpha - 1.0).abs() < 1e-12 {
        return p.iter().zip(q.iter()).map(|(&pi, &qi)| if pi > 0.0 { pi * (pi / qi).ln() } else { 0.0 }).sum();
    }
    let s: f64 = p.iter().zip(q.iter()).map(|(&pi, &qi)| pi.powf(alpha) * qi.powf(1.0 - alpha)).sum();
    s.ln() / (alpha - 1.0)
}

fn main() {
    // 1. Discrete distributions on 4 states:
    //    P = (0.50, 0.25, 0.20, 0.05), Q = (0.25, 0.25, 0.25, 0.25)
    let p = [0.50_f64, 0.25, 0.20, 0.05];
    let q = [0.25_f64, 0.25, 0.25, 0.25];

    let d_025 = renyi_div(&p, &q, 0.25);
    let d_050 = renyi_div(&p, &q, 0.50);
    let d_kl  = renyi_div(&p, &q, 1.0);
    let d_lim = renyi_div(&p, &q, 1.0 + 1.0e-7);
    let d_200 = renyi_div(&p, &q, 2.0);
    let d_400 = renyi_div(&p, &q, 4.0);
    let d_inf = p.iter().zip(q.iter()).map(|(&pi, &qi)| (pi / qi).ln()).fold(f64::NEG_INFINITY, f64::max);

    // Exact alpha = 1/2 identity: D_{1/2}(P || Q) == -2 * ln(BC(P, Q))
    let bc: f64 = p.iter().zip(q.iter()).map(|(&pi, &qi)| (pi * qi).sqrt()).sum();
    let d_050_bc = -2.0 * bc.ln();
    let bc_id_err = (d_050 - d_050_bc).abs();

    // Exact alpha = 2 identity: D_2(P || Q) == ln(1 + chi^2(P || Q))
    // For Q = uniform(1/4): sum p_i^2 / (1/4) = 4*(0.25 + 0.0625 + 0.04 + 0.0025) = 4*0.355 = 1.42 EXACT!
    let chi2: f64 = p.iter().zip(q.iter()).map(|(&pi, &qi)| (pi - qi).powi(2) / qi).sum();
    let d_200_chi2 = (1.0 + chi2).ln();
    let chi2_id_err = (d_200 - d_200_chi2).abs();
    let kl_lim_err = (d_lim - d_kl).abs();

    // Exact D_inf(P || Q) = ln(0.50 / 0.25) = ln(2) = 0.693147180560
    let d_inf_err = (d_inf - 2.0_f64.ln()).abs();

    // 2. HONEST FAILURE WALL A: Asymmetry of Renyi divergence (D_2(P || Q) != D_2(Q || P))!
    //    D_2(Q || P) = ln(sum q_i^2 / p_i) = ln(0.0625*(2 + 4 + 5 + 20)) = ln(31/16) = 0.661398
    //    vs D_2(P || Q) = ln(1.42) = 0.350657 (gap = 0.310742!)
    let d_200_rev = renyi_div(&q, &p, 2.0);
    let wall_asym_gap = (d_200_rev - d_200).abs();

    // 3. HONEST FAILURE WALL B: Alpha -> infinity worst-case tail blowup!
    //    Tiny tail perturbation Q_tail = (0.50, 0.25, 0.2499, 0.0001) vs P = (0.50, 0.25, 0.20, 0.05):
    //    D_{1/2}(P || Q_tail) stays modest (~0.095), yet D_inf = ln(0.05 / 0.0001) = ln(500) = 6.2146 (>60x larger!)
    let q_tail = [0.50_f64, 0.25, 0.2499, 0.0001];
    let wall_d05_tail = renyi_div(&p, &q_tail, 0.5);
    let wall_dinf_tail = p.iter().zip(q_tail.iter()).map(|(&pi, &qi)| (pi / qi).ln()).fold(f64::NEG_INFINITY, f64::max);
    let wall_tail_ratio = wall_dinf_tail / wall_d05_tail;

    println!("=== RENYI ALPHA-DIVERGENCE MONOTONICITY & TAIL-BLOWUP WALL ORACLE ===");
    println!("Monotone ladder: D_0.25={:.6} < D_0.5={:.6} < KL={:.6} < D_2={:.6} < D_4={:.6} < D_inf={:.6}",
             d_025, d_050, d_kl, d_200, d_400, d_inf);
    println!("Exact identities: BC_err={:.3e}, chi2_err={:.3e} (1+chi2={:.6}), KL_lim_err={:.3e}, D_inf_err={:.3e}",
             bc_id_err, chi2_id_err, 1.0 + chi2, kl_lim_err, d_inf_err);
    println!("wall_asym_D2: D_2(P||Q)={:.6} vs D_2(Q||P)={:.6} (gap={:.6}); wall_tail_Dinf={:.6} vs D_0.5={:.6} (ratio={:.2}x)",
             d_200, d_200_rev, wall_asym_gap, wall_dinf_tail, wall_d05_tail, wall_tail_ratio);

    assert!(d_025 < d_050 && d_050 < d_kl && d_kl < d_200 && d_200 < d_400 && d_400 < d_inf);
    assert!(bc_id_err < 1.0e-15);
    assert!(chi2_id_err < 1.0e-15 && ((1.0 + chi2) - 1.42).abs() < 1.0e-14);
    assert!(kl_lim_err < 1.0e-7);
    assert!(d_inf_err < 1.0e-15);
    assert!(wall_asym_gap > 0.31);
    assert!(wall_dinf_tail > 6.21 && wall_tail_ratio > 60.0);
    println!("ALL RENYI ALPHA-DIVERGENCE & TAIL-BLOWUP WALL CHECKS PASSED");
}
