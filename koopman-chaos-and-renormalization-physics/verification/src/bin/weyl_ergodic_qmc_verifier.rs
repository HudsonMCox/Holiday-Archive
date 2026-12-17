// Pure-Rust (-O, zero external crates) exact numerical oracle for:
// Wave-6 #4: Weyl Equidistribution, Birkhoff Ergodic Theorem, Koksma-Hlawka Star Discrepancy
// (Golden-Ratio Low-Discrepancy O((log N)/N) vs Monte Carlo O(1/sqrt(N))) &
// Honest Rational Rotation Periodic-Trap Non-Ergodic Wall!

fn star_discrepancy(pts: &[f64]) -> f64 {
    let mut s = pts.to_vec();
    s.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let n = s.len() as f64;
    let mut d = 0.0f64;
    for (i, &x) in s.iter().enumerate() {
        let f_hi = ((i + 1) as f64) / n;
        let f_lo = (i as f64) / n;
        d = d.max((f_hi - x).abs()).max((x - f_lo).abs());
    }
    d
}

fn lcg(state: &mut u64) -> f64 {
    *state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    ((*state >> 11) as f64) / ((1u64 << 53) as f64)
}

fn main() {
    println!("=== WAVE-6 #4 ORACLE: WEYL EQUIDISTRIBUTION, GOLDEN QUASI-MONTE CARLO & RATIONAL TRAP ===");
    let n = 4096usize;
    let phi_frac = 0.5 * (5.0f64.sqrt() - 1.0); // {phi} = 0.618033988749895

    // 1. Golden-Ratio Kronecker Sequence x_k = {k * phi} vs Pseudo-Random Monte Carlo (N = 4096):
    let kronecker: Vec<f64> = (1..=n).map(|k| ((k as f64) * phi_frac).fract()).collect();
    let mut seed = 0xE860_2026_u64;
    let mc: Vec<f64> = (0..n).map(|_| lcg(&mut seed)).collect();

    let d_kron = star_discrepancy(&kronecker);
    let d_mc = star_discrepancy(&mc);

    // Integrate smooth test function f(x) = exp(x) on [0, 1] (exact = e - 1 = 1.718281828459045):
    let exact_int = 1.0f64.exp() - 1.0;
    let qmc_est: f64 = kronecker.iter().map(|&x| x.exp()).sum::<f64>() / (n as f64);
    let mc_est: f64 = mc.iter().map(|&x| x.exp()).sum::<f64>() / (n as f64);
    let qmc_err = (qmc_est - exact_int).abs();
    let mc_err = (mc_est - exact_int).abs();
    let tv_f = exact_int; // V(exp) on [0,1] = e - 1
    let kh_bound = tv_f * d_kron;
    println!(
        "[1] Golden Kronecker vs Monte Carlo (N=4096): D*_QMC={:.6e} vs D*_MC={:.6e} ({:.1}x lower discrepancy!)",
        d_kron, d_mc, d_mc / d_kron
    );
    println!(
        "[2] Koksma-Hlawka Integration of exp(x): QMC err={:.3e} <= V(f)*D*={:.3e} vs MC err={:.3e} ({:.1}x sharper!)",
        qmc_err, kh_bound, mc_err, mc_err / qmc_err.max(1e-16)
    );

    // 3. Honest Rational Rotation Periodic-Trap Non-Ergodic Wall (alpha = 3/7 -> only 7 points visited forever!):
    let rat: Vec<f64> = (1..=n).map(|k| ((k as f64) * (3.0 / 7.0)).fract()).collect();
    let d_rat = star_discrepancy(&rat);
    println!(
        "[3] Honest Rational Rotation Wall (alpha=3/7, N=4096): D*_rat={:.4} (stuck >= 1/7 = 0.1429 forever -> {:.0}x worse than Golden QMC!)",
        d_rat, d_rat / d_kron
    );
}
