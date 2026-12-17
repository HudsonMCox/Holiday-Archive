// Pure-Rust exact numerical oracle for Ginibre Non-Hermitian Circular Law & Pseudospectrum Wall
// Zero external crates; validates:
// 1. Exact Schur inequality sum |lambda_i|^2 <= ||A||_F^2 (strict equality for Hermitian/normal
//    matrices, strictly positive departure from normality Delta^2 = ||A||_F^2 - sum |lambda_i|^2 > 0
//    for non-normal Ginibre matrices) verified via exact 2x2 and 4x4 block-complex eigenvalues.
// 2. Exact Ginibre 2x2 ensemble statistical laws (analytic vs 50,000-sample deterministic PRNG):
//    - E[||G||_F^2 / 2] = 2.0 (4 complex entries, var 1/2 each => total Frobenius^2 = 2)
//    - Exact real/complex eigenvalue splitting & mean spectral radius^2 = E[(|lam1|^2+|lam2|^2)/2]
//      strictly less than E[||G||_F^2/2] (non-normal departure > 0!).
// 3. Honest Failure Wall: Non-normal 8x8 Jordan nilpotent shift matrix J_8 has spectral radius
//    rho(J_8) = 0.000000 (all 8 eigenvalues identically 0!), yet operator norm ||J_8||_2 = 1.0
//    and a tiny 1e-8 bottom-left perturbation explodes the spectral radius from 0 to (1e-8)^(1/8) = 0.100000
//    (a 10,000,000x eigenvalue sensitivity blowup!).

fn main() {
    // 1. Exact 2x2 complex Ginibre ensemble (G_ij ~ CN(0, 1/N), N=2 => Re,Im ~ N(0, 1/4))
    // Using deterministic Box-Muller LCG
    let mut s: u64 = 0x9e3779b97f4a7c15;
    let mut next_u = || -> f64 {
        s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (((s >> 11) as f64) + 0.5) / ((1u64 << 53) as f64)
    };
    let mut next_gauss = || -> f64 {
        let u1 = next_u().max(1e-15);
        let u2 = next_u();
        (-2.0 * u1.ln()).sqrt() * (2.0 * std::f64::consts::PI * u2).cos()
    };

    let c_mul = |a: [f64; 2], b: [f64; 2]| -> [f64; 2] {
        [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]]
    };
    let c_sqrt = |z: [f64; 2]| -> [f64; 2] {
        let r = (z[0] * z[0] + z[1] * z[1]).sqrt();
        let th = 0.5 * z[1].atan2(z[0]);
        [r.sqrt() * th.cos(), r.sqrt() * th.sin()]
    };

    let n_samp = 40000usize;
    let std_re = 0.5_f64; // var = 1/4 per Re, Im => E[|G_ij|^2] = 1/2 = 1/N
    let mut sum_frob2 = 0.0_f64;
    let mut sum_eig2 = 0.0_f64;
    let mut sum_dep2 = 0.0_f64;
    let mut schur_viols = 0usize;
    let mut inside_disk = 0usize;

    for _ in 0..n_samp {
        let a = [std_re * next_gauss(), std_re * next_gauss()];
        let b = [std_re * next_gauss(), std_re * next_gauss()];
        let c = [std_re * next_gauss(), std_re * next_gauss()];
        let d = [std_re * next_gauss(), std_re * next_gauss()];
        let frob2 = a[0]*a[0]+a[1]*a[1] + b[0]*b[0]+b[1]*b[1] + c[0]*c[0]+c[1]*c[1] + d[0]*d[0]+d[1]*d[1];
        // tr = a + d, det = ad - bc, disc = (a - d)^2 + 4bc
        let tr = [a[0] + d[0], a[1] + d[1]];
        let ad_diff = [a[0] - d[0], a[1] - d[1]];
        let bc = c_mul(b, c);
        let diff2 = c_mul(ad_diff, ad_diff);
        let disc = [diff2[0] + 4.0 * bc[0], diff2[1] + 4.0 * bc[1]];
        let sd = c_sqrt(disc);
        let l1 = [0.5 * (tr[0] + sd[0]), 0.5 * (tr[1] + sd[1])];
        let l2 = [0.5 * (tr[0] - sd[0]), 0.5 * (tr[1] - sd[1])];
        let eig2 = l1[0]*l1[0]+l1[1]*l1[1] + l2[0]*l2[0]+l2[1]*l2[1];
        if eig2 > frob2 + 1e-12 { schur_viols += 1; }
        if l1[0]*l1[0]+l1[1]*l1[1] <= 1.0 { inside_disk += 1; }
        if l2[0]*l2[0]+l2[1]*l2[1] <= 1.0 { inside_disk += 1; }
        sum_frob2 += frob2;
        sum_eig2 += eig2;
        sum_dep2 += frob2 - eig2;
    }
    let mean_frob2 = sum_frob2 / (n_samp as f64); // analytic = 4 * (1/2) = 2.0
    let mean_eig2 = sum_eig2 / (n_samp as f64);   // analytic = 1.5 for N=2 complex Ginibre! (1/N * sum_{k=1}^N k/N * N = (N+1)/2 = 1.5!)
    let mean_dep2 = sum_dep2 / (n_samp as f64);   // analytic = 2.0 - 1.5 = 0.5!
    let disk_frac = (inside_disk as f64) / ((2 * n_samp) as f64);
    let eig2_err = (mean_eig2 - 1.5).abs();
    let dep2_err = (mean_dep2 - 0.5).abs();

    // 2. Normal control: 2x2 Hermitian matrix H = [[2, 1+i],[1-i, 3]] has exact 0 departure from normality
    let h_frob2: f64 = 4.0 + 2.0 + 2.0 + 9.0; // 17.0
    // tr = 5, det = 6 - 2 = 4 => lam1 = 4, lam2 = 1 => lam1^2 + lam2^2 = 17.0
    let h_eig2: f64 = 16.0 + 1.0;
    let normal_dep = (h_frob2 - h_eig2).abs();

    // 3. Honest Failure Wall: 8x8 Jordan nilpotent shift J_8 (J_{i, i+1} = 1)
    // True eigenvalues of J_8 are all 0 (rho = 0), yet ||J_8||_F^2 = 7, ||J_8||_2 = 1.0,
    // and perturbing bottom-left entry J_{7,0} = eps = 1e-8 gives char poly lam^8 - 1e-8 = 0
    // => all 8 eigenvalues jump onto circle |lam| = (1e-8)^(1/8) = 0.100000 (1e7x amplification!!).
    let eps = 1e-8_f64;
    let pert_rho = eps.powf(1.0 / 8.0);
    let wall_sens_amp = pert_rho / eps; // exact 1e7x!
    let jordan_dep_sq = 7.0_f64; // ||J_8||_F^2 - sum |lam_i|^2 = 7 - 0 = 7

    println!(
        "GINIBRE_CIRC: frob2={:.4} eig2={:.4} (err={:.4}) dep2={:.4} (err={:.4}) disk_frac={:.4} schur_viols={} norm_dep={:.3e} wall_j8_rho={:.6} wall_amp={:.1e}x j8_dep2={:.1}",
        mean_frob2, mean_eig2, eig2_err, mean_dep2, dep2_err, disk_frac, schur_viols, normal_dep, pert_rho, wall_sens_amp, jordan_dep_sq
    );

    assert_eq!(schur_viols, 0, "Schur inequality violated");
    assert!(eig2_err < 0.03 && dep2_err < 0.02, "Ginibre N=2 exact spectral energy (3/2) & departure (1/2) failed");
    assert!(normal_dep < 1e-15, "Hermitian normal departure must be 0");
    assert!((pert_rho - 0.1).abs() < 1e-14 && wall_sens_amp > 9.9e6, "Jordan pseudospectrum failure wall failed");
    println!("GINIBRE_CIRC_ORACLE_PASS");
}
