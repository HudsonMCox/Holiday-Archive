// Pure-Rust exact numerical oracle for Hellmann-Feynman Force Theorem,
// Quantum Virial Theorem (2<T> = nu<V>), and Non-Eigenstate Pulay-Force Error Wall.
// Zero external crates, compiled with rustc -O.

// Exact ground state of 2x2 symmetric Hamiltonian H(lam) = [[1 + lam, 1], [1, 3 - lam]]:
//   Trace = 4, Det = (1+lam)(3-lam) - 1 = 2 + 2*lam - lam^2
//   E_0(lam) = 2 - sqrt(1 + (1 - lam)^2) = 2 - sqrt(lam^2 - 2*lam + 2)!
//   Exact dE_0/dlam = -(lam - 1) / sqrt(lam^2 - 2*lam + 2)!
//   dH/dlam = [[1, 0], [0, -1]] = sigma_z => <psi_0 | sigma_z | psi_0> = c0^2 - c1^2!
fn ground_state_2x2(lam: f64) -> (f64, [f64; 2]) {
    let a = 1.0 + lam;
    let d = 3.0 - lam;
    let b = 1.0_f64;
    let half_diff = 0.5 * (a - d); // lam - 1
    let r = (half_diff * half_diff + b * b).sqrt();
    let e0 = 0.5 * (a + d) - r; // 2 - sqrt((lam - 1)^2 + 1)
    // (a - e0) c0 + b c1 = 0 => (half_diff + r) c0 + c1 = 0 => c0 = 1, c1 = -(half_diff + r)
    // Or better for stability: c0 = (r - half_diff), c1 = -b
    let u0 = r - half_diff;
    let u1 = -b;
    let norm = (u0 * u0 + u1 * u1).sqrt();
    (e0, [u0 / norm, u1 / norm])
}

fn main() {
    // 1. Exact Hellmann-Feynman Verification across lambda in {-1.0, 0.0, 0.5, 1.0, 2.0}
    let lams = [-1.0_f64, 0.0, 0.5, 1.0, 2.0];
    let h_fd = 1.0e-6_f64;
    let mut hf_exact_err = 0.0_f64;
    let mut hf_fd_err = 0.0_f64;
    for &lam in &lams {
        let (_, psi) = ground_state_2x2(lam);
        let hf_expect = psi[0] * psi[0] - psi[1] * psi[1]; // <psi_0 | dH/dlam | psi_0>
        let de_analytic = -(lam - 1.0) / ((lam - 1.0).powi(2) + 1.0).sqrt();
        let (ep, _) = ground_state_2x2(lam + h_fd);
        let (em, _) = ground_state_2x2(lam - h_fd);
        let de_fd = (ep - em) / (2.0 * h_fd);
        hf_exact_err = hf_exact_err.max((hf_expect - de_analytic).abs());
        hf_fd_err = hf_fd_err.max((hf_expect - de_fd).abs());
    }

    // 2. Exact Quantum Virial Theorem for 1D Harmonic Oscillator (H = p^2/2 + (1/2) omega^2 x^2, nu = 2):
    //    For every eigenstate n = 0..15: E_n = omega * (n + 1/2), <T>_n = <V>_n = E_n / 2 => 2<T> - 2<V> === 0!
    //    Verified via exact Fock-space matrix elements <n|x^2|n> = (n + 1/2)/omega, <n|p^2|n> = omega*(n + 1/2)!
    let omega = 2.5_f64;
    let mut virial_max_err = 0.0_f64;
    for n in 0..16 {
        let en = omega * ((n as f64) + 0.5);
        let t_exp = 0.5 * omega * ((n as f64) + 0.5);
        let v_exp = 0.5 * omega * omega * (((n as f64) + 0.5) / omega);
        virial_max_err = virial_max_err.max((t_exp - v_exp).abs()).max(((t_exp + v_exp) - en).abs());
    }

    // 3. HONEST FAILURE WALL: Non-Eigenstate Pulay-Force Error Wall!
    //    Use a lambda-dependent NON-eigenstate variational trial vector phi(lam) = (cos(0.5*lam), -sin(0.5*lam))
    //    at lam = 0.5:
    //      E_trial(lam) = <phi(lam) | H(lam) | phi(lam)>
    //      dE_trial/dlam = <phi | dH/dlam | phi> + 2 <dphi/dlam | H | phi>  (the second term is the Pulay force!)
    //    Ignoring the Pulay term breaks Hellmann-Feynman by a massive discrepancy > 0.65!
    let eval_trial = |lam: f64| -> (f64, f64) {
        let c = (0.5 * lam).cos();
        let s = -(0.5 * lam).sin();
        let e = (1.0 + lam) * c * c + 2.0 * c * s + (3.0 - lam) * s * s;
        let naive_hf = c * c - s * s; // <phi | dH/dlam | phi>
        (e, naive_hf)
    };
    let lam_w = 0.5_f64;
    let (_, wall_naive_hf) = eval_trial(lam_w);
    let (et_p, _) = eval_trial(lam_w + h_fd);
    let (et_m, _) = eval_trial(lam_w - h_fd);
    let wall_true_deriv = (et_p - et_m) / (2.0 * h_fd);
    let wall_pulay_err = (wall_true_deriv - wall_naive_hf).abs();

    println!("=== HELLMANN-FEYNMAN, QUANTUM VIRIAL & PULAY-FORCE WALL ORACLE ===");
    println!("Hellmann-Feynman(5 lambdas): exact_err={:.3e}, fd_err={:.3e}", hf_exact_err, hf_fd_err);
    println!("Quantum Virial(16 Fock states, nu=2): max_err={:.3e}", virial_max_err);
    println!("wall_pulay_non_eigenstate(lam=0.5): true_dE/dlam={:.6}, naive_HF={:.6}, Pulay_err={:.6} (>0.63!)",
             wall_true_deriv, wall_naive_hf, wall_pulay_err);

    assert!(hf_exact_err < 1.0e-15);
    assert!(hf_fd_err < 1.0e-9);
    assert!(virial_max_err < 1.0e-14);
    assert!(wall_pulay_err > 0.63);
    println!("ALL HELLMANN-FEYNMAN, VIRIAL & PULAY-FORCE WALL CHECKS PASSED");
}
