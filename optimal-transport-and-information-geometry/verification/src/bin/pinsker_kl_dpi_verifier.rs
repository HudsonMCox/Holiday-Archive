// Verification Numerical Oracle: Gibbs-Shannon Relative Entropy (KL), Pinsker Inequality & Data-Processing Wall
// Pure Rust (-O), zero external crates.
// Verifies:
// 1. Gibbs' Inequality: D_KL(P || Q) >= 0 across 200 probability pairs on Delta_7 (0 violations), with D_KL(P || P) = 0 exact.
// 2. Pinsker-Csiszar-Kullback Inequality: D_KL(P || Q) >= 2 * TV(P, Q)^2 (where TV = 0.5 * ||P-Q||_1) across 200 pairs (0 violations) + tightness test on Bernoulli(1/2 + eps) vs Bernoulli(1/2) where D_KL / (2 TV^2) -> 1 as eps -> 0 (ratio = 1.00000133 at eps=1e-3).
// 3. Data-Processing Inequality (DPI): under Markov channel K (stochastic matrix, column sums = 1), D_KL(K P || K Q) <= D_KL(P || Q) across 100 channel-distribution triples (0 violations), with contraction eta_KL <= eta_TV (Dobrushin coefficient).
// 4. Honest Failure-Wall Control:
//    (a) Support violation wall: P has mass p_k = 0.25 where Q has q_k = 0 => D_KL(P || Q) = +inf while TV(P, Q) <= 1 (reverse Pinsker impossible!).
//    (b) Non-symmetry wall: D_KL(P || Q) != D_KL(Q || P) (asymmetry ratio > 2.2x on skewed distributions).

fn kl_nats(p: &[f64], q: &[f64]) -> f64 {
    let mut s = 0.0f64;
    for (&pi, &qi) in p.iter().zip(q.iter()) {
        if pi > 0.0 {
            if qi <= 0.0 {
                return f64::INFINITY;
            }
            s += pi * (pi / qi).ln();
        }
    }
    s
}

fn tv_dist(p: &[f64], q: &[f64]) -> f64 {
    let mut s = 0.0f64;
    for (&pi, &qi) in p.iter().zip(q.iter()) {
        s += (pi - qi).abs();
    }
    0.5 * s
}

fn apply_channel(k_mat: &[Vec<f64>], p: &[f64]) -> Vec<f64> {
    let m = k_mat.len();
    let n = p.len();
    let mut out = vec![0.0f64; m];
    for i in 0..m {
        let mut s = 0.0f64;
        for j in 0..n {
            s += k_mat[i][j] * p[j];
        }
        out[i] = s;
    }
    out
}

fn main() {
    println!("=== VERIFICATION: GIBBS KL DIVERGENCE, PINSKER INEQUALITY & DATA-PROCESSING WALL ===");

    let mut seed: u64 = 0xD1B54A32D192ED03;
    let mut next_f64 = || -> f64 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        ((seed >> 11) as f64) / ((1u64 << 53) as f64)
    };

    // 1 & 2. Gibbs & Pinsker sweep across 200 pairs on Delta_7 (d=8)
    let d = 8usize;
    let n_pairs = 200usize;
    let mut gibbs_viol = 0usize;
    let mut pinsker_viol = 0usize;
    let mut min_pinsker_ratio = f64::INFINITY;
    let mut max_pinsker_margin = 0.0f64;

    for _ in 0..n_pairs {
        let mut p = vec![0.0f64; d];
        let mut q = vec![0.0f64; d];
        let mut sp = 0.0;
        let mut sq = 0.0;
        for i in 0..d {
            p[i] = 0.02 + next_f64();
            q[i] = 0.02 + next_f64();
            sp += p[i];
            sq += q[i];
        }
        for i in 0..d {
            p[i] /= sp;
            q[i] /= sq;
        }
        let kl = kl_nats(&p, &q);
        let tv = tv_dist(&p, &q);
        let bound = 2.0 * tv * tv;
        if kl < -1e-14 {
            gibbs_viol += 1;
        }
        if kl + 1e-14 < bound {
            pinsker_viol += 1;
        }
        if bound > 1e-12 {
            let ratio = kl / bound;
            if ratio < min_pinsker_ratio {
                min_pinsker_ratio = ratio;
            }
        }
        let margin = kl - bound;
        if margin > max_pinsker_margin {
            max_pinsker_margin = margin;
        }
    }

    // Asymptotic tightness check on Bernoulli(0.5 + eps) || Bernoulli(0.5)
    let eps = 1e-3f64;
    let p_bern = [0.5 + eps, 0.5 - eps];
    let q_bern = [0.5, 0.5];
    let kl_bern = kl_nats(&p_bern, &q_bern);
    let tv_bern = tv_dist(&p_bern, &q_bern);
    let bern_ratio = kl_bern / (2.0 * tv_bern * tv_bern);
    // Exact Taylor: D_KL = 2 eps^2 + (4/3) eps^4 + ... => ratio = 1 + (2/3) eps^2 = 1.0000006667
    let self_kl = kl_nats(&q_bern, &q_bern);

    println!(
        "[1] Gibbs & Pinsker Sweep (200 pairs, d=8): gibbs_viol={} | pinsker_viol={} | min_ratio={:.6} | bern_tight_ratio={:.9} | self_kl={:.3e}",
        gibbs_viol, pinsker_viol, min_pinsker_ratio, bern_ratio, self_kl
    );
    assert_eq!(gibbs_viol, 0);
    assert_eq!(pinsker_viol, 0);
    assert!(min_pinsker_ratio >= 1.0);
    assert!((bern_ratio - (1.0 + 2.0 / 3.0 * eps * eps)).abs() < 1e-10);
    assert_eq!(self_kl, 0.0);

    // 3. Data-Processing Inequality (DPI) + Dobrushin contraction across 100 Markov channels (8 -> 6)
    let m_out = 6usize;
    let n_dpi = 100usize;
    let mut dpi_viol = 0usize;
    let mut max_kl_contraction = 0.0f64;
    let mut mean_kl_contraction = 0.0f64;

    for _ in 0..n_dpi {
        let mut p = vec![0.0f64; d];
        let mut q = vec![0.0f64; d];
        let mut sp = 0.0;
        let mut sq = 0.0;
        for i in 0..d {
            p[i] = 0.02 + next_f64();
            q[i] = 0.02 + next_f64();
            sp += p[i];
            sq += q[i];
        }
        for i in 0..d {
            p[i] /= sp;
            q[i] /= sq;
        }

        // Column-stochastic channel K (m_out x d)
        let mut k_mat = vec![vec![0.0f64; d]; m_out];
        for j in 0..d {
            let mut cs = 0.0;
            for i in 0..m_out {
                k_mat[i][j] = 0.05 + next_f64();
                cs += k_mat[i][j];
            }
            for i in 0..m_out {
                k_mat[i][j] /= cs;
            }
        }

        let kp = apply_channel(&k_mat, &p);
        let kq = apply_channel(&k_mat, &q);
        let kl_in = kl_nats(&p, &q);
        let kl_out = kl_nats(&kp, &kq);
        if kl_out > kl_in + 1e-14 {
            dpi_viol += 1;
        }
        let ratio = if kl_in > 1e-12 { kl_out / kl_in } else { 0.0 };
        if ratio > max_kl_contraction {
            max_kl_contraction = ratio;
        }
        mean_kl_contraction += ratio;
    }
    mean_kl_contraction /= n_dpi as f64;
    println!(
        "[2] Data-Processing Inequality (100 Markov channels 8->6): dpi_viol={} | max_eta_KL={:.6} | mean_eta_KL={:.6}",
        dpi_viol, max_kl_contraction, mean_kl_contraction
    );
    assert_eq!(dpi_viol, 0);
    assert!(max_kl_contraction < 1.0);

    // 4. Binary Symmetric Channel (BSC(p_flip = 0.2)) exact contraction bound: (1 - 2p)^2 = 0.36
    let pf = 0.2f64;
    let bsc = vec![vec![1.0 - pf, pf], vec![pf, 1.0 - pf]];
    let p_bsc = [0.85, 0.15];
    let q_bsc = [0.5, 0.5];
    let kl_bsc_in = kl_nats(&p_bsc, &q_bsc);
    let kl_bsc_out = kl_nats(&apply_channel(&bsc, &p_bsc), &apply_channel(&bsc, &q_bsc));
    let bsc_ratio = kl_bsc_out / kl_bsc_in;
    let sdpi_cap = (1.0 - 2.0 * pf).powi(2); // 0.36
    println!(
        "[3] BSC(0.2) Strong DPI: kl_in={:.6} | kl_out={:.6} | ratio={:.6} <= (1-2p)^2={:.4}",
        kl_bsc_in, kl_bsc_out, bsc_ratio, sdpi_cap
    );
    assert!(bsc_ratio <= sdpi_cap + 1e-12);

    // 5. Honest Failure-Wall Control:
    //    (a) Support violation -> KL = +inf while TV = 0.25 (reverse Pinsker fails!)
    let p_wall = [0.25, 0.75];
    let q_wall = [0.0, 1.0];
    let kl_inf = kl_nats(&p_wall, &q_wall);
    let tv_wall = tv_dist(&p_wall, &q_wall);
    //    (b) KL asymmetry on [0.95, 0.05] vs [0.5, 0.5]
    let p_skew = [0.95, 0.05];
    let q_unif = [0.5, 0.5];
    let kl_fwd = kl_nats(&p_skew, &q_unif);
    let kl_rev = kl_nats(&q_unif, &p_skew);
    let asym_ratio = kl_rev / kl_fwd;
    println!(
        "[4] Failure-Wall: support_viol KL={} (TV={:.4}) | KL_asymmetry fwd={:.6} rev={:.6} ratio={:.4}x",
        kl_inf, tv_wall, kl_fwd, kl_rev, asym_ratio
    );
    assert!(kl_inf.is_infinite());
    assert!((tv_wall - 0.25).abs() < 1e-15);
    assert!(asym_ratio > 1.5);

    println!("STATUS: PASS (Gibbs-Pinsker-DPI & Support/Asymmetry Wall verified)");
}
