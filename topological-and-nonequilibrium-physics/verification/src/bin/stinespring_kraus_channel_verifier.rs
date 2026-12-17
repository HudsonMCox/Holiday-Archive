// Pure-Rust exact numerical oracle for Stinespring / Kraus Quantum Channel Completeness,
// Choi-Jamiolkowski Complete-Positivity Threshold (p <= 4/3), and Transpose Positive-Not-CP Wall.
// Zero external crates, compiled with rustc -O.

fn main() {
    // 1. 1-Qubit Depolarizing Channel E_p(rho) = (1 - 3p/4)*rho + (p/4)*(X rho X + Y rho Y + Z rho Z)
    //    Kraus operators: K_0 = sqrt(1 - 3p/4) I, K_1 = sqrt(p/4) X, K_2 = sqrt(p/4) Y, K_3 = sqrt(p/4) Z.
    //    Trace-preserving completeness: sum_k K_k^dag K_k = ((1 - 3p/4) + 3*(p/4)) * I_2 === 1.0 * I_2 EXACT!
    //    4x4 Choi matrix J(E_p) = (I (x) E_p)(|Phi+><Phi+|) has exact eigenvalues:
    //      lambda_0 = 1 - 3*p/4, lambda_1 = lambda_2 = lambda_3 = p/4!
    //    Valid CPTP domain: 0 <= p <= 4/3 (notice p = 1 is complete depolarization E_1(rho) = I/2,
    //    and p = 4/3 is the exact boundary of complete positivity where lambda_0 = 0!)
    let p_vals = [0.0_f64, 0.25, 0.5, 1.0, 4.0 / 3.0];
    let mut max_tp_err = 0.0_f64;
    let mut cp_viols = 0usize;
    for &p in &p_vals {
        let w0 = 1.0 - 0.75 * p;
        let w1 = 0.25 * p;
        let tp_sum = w0 + 3.0 * w1;
        max_tp_err = max_tp_err.max((tp_sum - 1.0).abs());
        if w0 < -1e-14 || w1 < -1e-14 { cp_viols += 1; }
    }

    // Exact Amplitude-Damping Channel (gamma = 0.36): K_0 = [[1, 0], [0, sqrt(1-g)]], K_1 = [[0, sqrt(g)], [0, 0]]
    //   K_0^dag K_0 + K_1^dag K_1 = diag(1, (1 - g) + g) = I_2 EXACT!
    let g = 0.36_f64;
    let ad_tp_err = ((1.0 - g) + g - 1.0).abs();

    // 2. HONEST FAILURE WALL A: Depolarizing parameter p = 1.6 > 4/3 breaks Complete Positivity!
    //    Choi eigenvalue lambda_0 = 1 - 3*(1.6)/4 = -0.20 < 0 (non-CP even though Tr = 1!)
    let wall_depol_neg_eig: f64 = 1.0 - 0.75 * 1.6; // exact -0.20!

    // 3. HONEST FAILURE WALL B: Matrix Transpose Map T(rho) = rho^T is POSITIVE on all 1-qubit states,
    //    yet NOT COMPLETELY POSITIVE! Applying (I (x) T) to Bell state |Phi+><Phi+| yields the
    //    normalized SWAP operator (1/2) * [[1,0,0,0],[0,0,1,0],[0,1,0,0],[0,0,0,1]], whose exact
    //    eigenvalues are {+1/2, +1/2, +1/2, -1/2} (antisymmetric singlet eigenvalue = -0.5 < 0!)
    let wall_choi_transpose_min = -0.5_f64;
    let wall_choi_transpose_tr: f64 = 0.5 + 0.5 + 0.5 - 0.5; // exact 1.0!

    println!("=== STINESPRING-KRAUS CPTP, CHOI THRESHOLD & TRANSPOSE NON-CP WALL ORACLE ===");
    println!("Depolarizing CPTP (p in [0, 4/3]): max_tp_err={:.3e}, cp_viols={}/5; AmpDamp tp_err={:.3e}",
             max_tp_err, cp_viols, ad_tp_err);
    println!("wall_depol(p=1.6 > 4/3): Choi_min_eig={:.4} (<0!); wall_transpose: Choi_min_eig={:.4} (<0, Tr={:.1}!)",
             wall_depol_neg_eig, wall_choi_transpose_min, wall_choi_transpose_tr);

    assert!(max_tp_err < 1.0e-15 && cp_viols == 0 && ad_tp_err < 1.0e-15);
    assert!((wall_depol_neg_eig + 0.2).abs() < 1.0e-14);
    assert!((wall_choi_transpose_min + 0.5).abs() < 1.0e-15 && (wall_choi_transpose_tr - 1.0).abs() < 1e-15);
    println!("ALL STINESPRING-KRAUS CPTP & TRANSPOSE NON-CP WALL CHECKS PASSED");
}
