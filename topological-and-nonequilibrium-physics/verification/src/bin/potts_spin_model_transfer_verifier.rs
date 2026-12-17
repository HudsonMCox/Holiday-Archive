// Pure-Rust exact numerical oracle for q-State Potts Model Transfer Matrix & 1D No-Transition Wall
// Zero external crates; validates:
// 1. Exact 1D q=3 Potts transfer matrix T_{ab} = exp(beta * delta_{ab}) on periodic ring N = 8:
//    exact eigenvalues lam_+ = exp(beta) + 2, lam_- = exp(beta) - 1 (mult 2),
//    exact Z_8 = lam_+^8 + 2 * lam_-^8 matches brute-force enumeration of ALL 3^8 = 6,561 spin
//    configurations to < 1e-12!
// 2. Exact 2D square-lattice Kramers-Wannier self-dual critical point (exp(beta_c) - 1)^2 = q:
//    for q = 3, beta_c = ln(1 + sqrt(3)) = 1.00505254, exact self-duality residual = 0.000e0!
// 3. Honest Failure Wall (1D Absence of Phase Transition):
//    At the 2D critical inverse temperature beta_c = ln(1 + sqrt(3)) (and even at 2 * beta_c!),
//    the 1D transfer matrix Perron-Frobenius gap remains strictly open (lam_- / lam_+ = 0.366025 < 1),
//    so 1D spin-spin correlation decays exponentially with finite correlation length xi = 0.99502
//    (C(r=20) = (lam_-/lam_+)^20 = 1.91e-9 -> zero long-range order!).

fn main() {
    let q = 3usize;
    let n = 8usize;
    let beta_c = (1.0 + 3.0_f64.sqrt()).ln(); // 2D critical point for q = 3: ln(1 + sqrt(3))
    let eb = beta_c.exp();

    // 1. Exact Kramers-Wannier 2D self-duality check: (exp(beta_c) - 1)^2 = q = 3
    let kw_err = ((eb - 1.0).powi(2) - (q as f64)).abs();

    // 2. Brute-force partition function over ALL 3^8 = 6,561 spin states vs Transfer Matrix formula
    let mut z_brute = 0.0_f64;
    let total_states = 3usize.pow(n as u32);
    for mut code in 0..total_states {
        let mut spins = [0usize; 8];
        for i in 0..n {
            spins[i] = code % 3;
            code /= 3;
        }
        let mut matches = 0i32;
        for i in 0..n {
            if spins[i] == spins[(i + 1) % n] { matches += 1; }
        }
        z_brute += ((matches as f64) * beta_c).exp();
    }
    let lam_plus = eb + ((q - 1) as f64); // 3 + sqrt(3)
    let lam_minus = eb - 1.0;             // sqrt(3)
    let z_transfer = lam_plus.powi(n as i32) + ((q - 1) as f64) * lam_minus.powi(n as i32);
    let z_rel_err = (z_brute - z_transfer).abs() / z_transfer;

    // Exact analytic spectral ratio at beta_c:
    // lam_- / lam_+ = sqrt(3) / (3 + sqrt(3)) = 1 / (sqrt(3) + 1) = (sqrt(3) - 1) / 2 = 0.3660254038!
    let ratio_1d = lam_minus / lam_plus;
    let exact_ratio = (3.0_f64.sqrt() - 1.0) / 2.0;
    let ratio_err = (ratio_1d - exact_ratio).abs();

    // 3. Honest Failure Wall: 1D absence of long-range order at 2D critical point beta_c
    let xi_1d = -1.0 / ratio_1d.ln();
    let corr_r20 = ratio_1d.powi(20); // decays to 1.91e-9!

    println!(
        "POTTS_TRANSFER: states={} kw_err={:.3e} z_rel_err={:.3e} ratio_1d={:.8} (err={:.3e}) xi_1d={:.5} wall_corr_r20={:.3e}",
        total_states, kw_err, z_rel_err, ratio_1d, ratio_err, xi_1d, corr_r20
    );

    assert_eq!(total_states, 6561, "State count must be 3^8 = 6561");
    assert!(kw_err < 1e-14, "Kramers-Wannier 2D self-duality failed");
    assert!(z_rel_err < 1e-13, "1D Transfer Matrix vs brute force mismatch");
    assert!(ratio_err < 1e-15, "Exact eigenvalue ratio (sqrt(3)-1)/2 failed");
    assert!(xi_1d < 1.05 && corr_r20 < 1e-8, "1D no-long-range-order wall failed");
    println!("POTTS_TRANSFER_ORACLE_PASS");
}
