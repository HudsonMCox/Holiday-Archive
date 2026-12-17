// Pure-Rust Numerical Oracle: 1D Ising Transfer Matrix, Exact Onsager 2D Critical Point & 1D No-Phase-Transition Wall
// Zero external crates.

fn main() {
    println!("=== WAVE-9 #5 ORACLE: ISING TRANSFER MATRIX, ONSAGER 2D CRITICALITY & 1D WALL ===");
    // 1. 1D Ising ring of N = 16 spins with zero external field (J = 1, beta = 0.8 -> K = 0.8):
    // Exact brute-force partition function over ALL 2^16 = 65,536 spin states vs exact 2x2 transfer matrix
    // Z_N = lam_+^N + lam_-^N = (2 cosh K)^N + (2 sinh K)^N!
    let n = 16usize;
    let k = 0.8f64;
    let mut z_bf = 0.0f64;
    let mut corr1_num = 0.0f64;
    let mut corr4_num = 0.0f64;
    for mask in 0u32..(1u32 << n) {
        let mut energy_sum = 0i32;
        for i in 0..n {
            let s_i = if ((mask >> i) & 1) == 1 { 1 } else { -1 };
            let s_next = if ((mask >> ((i + 1) % n)) & 1) == 1 { 1 } else { -1 };
            energy_sum += s_i * s_next;
        }
        let w = (k * (energy_sum as f64)).exp();
        z_bf += w;
        let s0 = if (mask & 1) == 1 { 1.0 } else { -1.0 };
        let s1 = if ((mask >> 1) & 1) == 1 { 1.0 } else { -1.0 };
        let s4 = if ((mask >> 4) & 1) == 1 { 1.0 } else { -1.0 };
        corr1_num += w * s0 * s1;
        corr4_num += w * s0 * s4;
    }
    let lam_p = 2.0 * k.cosh();
    let lam_m = 2.0 * k.sinh();
    let z_tm = lam_p.powi(n as i32) + lam_m.powi(n as i32);
    let z_rel_err = (z_bf - z_tm).abs() / z_tm;
    // Exact finite-ring correlation <s_0 s_r> = (lam_p^{N-r} lam_m^r + lam_m^{N-r} lam_p^r) / Z_N
    let corr_exact = |r: i32| {
        (lam_p.powi(n as i32 - r) * lam_m.powi(r) + lam_m.powi(n as i32 - r) * lam_p.powi(r)) / z_tm
    };
    let c1_err = (corr1_num / z_bf - corr_exact(1)).abs();
    let c4_err = (corr4_num / z_bf - corr_exact(4)).abs();
    println!(
        "[1] 1D Ising N=16 (all 65,536 states vs 2x2 Transfer Matrix, K=0.8): Z_rel_err={:.2e} | <s0 s1> err={:.2e} | <s0 s4> err={:.2e}",
        z_rel_err, c1_err, c4_err
    );

    // 2. Exact Kramers-Wannier / Onsager 2D Square-Lattice Critical Point:
    // sinh(2 K_c) == 1  <=>  K_c = 0.5 * ln(1 + sqrt(2)) = 0.44068679350977147, T_c = 2 / ln(1 + sqrt(2)) = 2.269185314213022
    let kc = 0.5 * (1.0 + 2.0f64.sqrt()).ln();
    let tc = 1.0 / kc;
    let kw_err = ((2.0 * kc).sinh() - 1.0).abs();
    // Mean-field 2D square lattice (z = 4) overestimates T_c^MF = 4.0 vs exact Onsager 2.2692 (+76.3% error!)
    let tc_mf = 4.0f64;
    println!(
        "[2] Exact Onsager 2D Critical Point: K_c={:.12}, T_c={:.12} (|sinh(2 K_c)-1|={:.2e}) | Naive Mean-Field T_c=4.0000 off by +{:.2}%!",
        kc, tc, kw_err, 100.0 * (tc_mf - tc) / tc
    );

    // 3. Honest 1D No-Phase-Transition Wall (Perron-Frobenius spectral gap):
    // For ANY finite K > 0, lam_m / lam_p = tanh(K) < 1 strictly => correlation length xi = -1/ln(tanh K) < infty,
    // so long-range magnetization vanishes identically at ALL T > 0 (e.g., at K=2.0, tanh(2) = 0.964028 < 1, xi = 27.3)!
    let k_cold = 2.0f64;
    let ratio_cold = k_cold.tanh();
    let xi_cold = -1.0 / ratio_cold.ln();
    println!(
        "[3] Honest 1D No-Phase-Transition Wall (K=2.0): lam_-/lam_+ = tanh(2) = {:.6} < 1 strictly => finite xi={:.2} (NO 1D ferromagnetic phase at T > 0!)",
        ratio_cold, xi_cold
    );
}
