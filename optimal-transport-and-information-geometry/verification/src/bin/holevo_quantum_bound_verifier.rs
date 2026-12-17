// Pure-Rust exact numerical oracle for Holevo Accessible Information Bound,
// Non-Orthogonal Helstrom Measurement Gap, and 1-Qubit Super-Holevo Compression Wall.
// Zero external crates, compiled with rustc -O.

fn h2(p: f64) -> f64 {
    if p <= 0.0 || p >= 1.0 { 0.0 } else { -p * p.ln() - (1.0 - p) * (1.0 - p).ln() }
}

fn main() {
    // 1. Orthogonal Qubit Ensemble {(|0>, 1/2), (|1>, 1/2)}:
    //    rho_bar = I/2 => S(rho_bar) = ln(2) = 0.693147180560; pure states S(rho_i) = 0!
    //    Exact Holevo chi = ln(2) === I_acc = ln(2) (EXACT SATURATION!)
    let ln2 = (2.0_f64).ln();
    let chi_ortho = h2(0.5);
    let ortho_err = (chi_ortho - ln2).abs();

    // 2. Non-Orthogonal Symmetric Pure-State Ensemble (theta = pi/6 => overlap <psi_+|psi_-> = cos(pi/3) = 1/2!):
    //    |psi_+> = (cos(pi/6), +sin(pi/6)), |psi_-> = (cos(pi/6), -sin(pi/6)), p_+ = p_- = 1/2!
    //    Average density matrix rho_bar = diag(cos^2(pi/6), sin^2(pi/6)) = diag(3/4, 1/4)!
    //    Exact Holevo quantity: chi = S(rho_bar) = H_2(3/4) = 0.562335144619 < ln(2)!
    //    Optimal Helstrom projective measurement succeeds with probability:
    //      P_succ = (1 + sqrt(1 - |<psi_+|psi_->|^2)) / 2 = (1 + sqrt(3)/2) / 2 = 0.933012702!
    //    Resulting symmetric binary-channel mutual information:
    //      I_Helstrom = ln(2) - H_2(P_succ) = 0.447561 < chi = 0.562335 < ln(2)!
    let chi_nonortho = h2(0.75);
    let p_helstrom = 0.5 * (1.0 + (3.0_f64).sqrt() / 2.0);
    let i_helstrom = ln2 - h2(p_helstrom);
    let holevo_gap = chi_nonortho - i_helstrom; // strictly > 0!

    // 3. HONEST FAILURE WALL: Super-Holevo Classical Packing Attempt (4 equiprobable symbols into 1 qubit)!
    //    Classical source entropy H(X) = ln(4) = 2 * ln(2) = 1.386294 nats (2 bits),
    //    YET Holevo's Theorem caps accessible information of ANY 1-qubit ensemble at S(rho_bar) <= ln(2) = 0.693147!
    //    At least 50.0% (exact ln(2) = 1 full bit) is IRREVERSIBLY LOST!
    let wall_h_source = (4.0_f64).ln();
    let wall_holevo_cap = ln2;
    let wall_loss_frac = (wall_h_source - wall_holevo_cap) / wall_h_source; // exact 0.50!

    println!("=== HOLEVO QUANTUM ACCESSIBLE INFORMATION & SUPER-HOLEVO WALL ORACLE ===");
    println!("Orthogonal qubit: chi={:.12} vs ln2={:.12} (err={:.3e})", chi_ortho, ln2, ortho_err);
    println!("Non-orthogonal(overlap=1/2): I_Helstrom={:.6} < chi=H_2(3/4)={:.6} < ln2={:.6} (gap={:.6})",
             i_helstrom, chi_nonortho, ln2, holevo_gap);
    println!("wall_super_holevo(4 states in 1 qubit): H(X)={:.6} vs cap ln2={:.6} (loss={:.1}% IRREVERSIBLE!)",
             wall_h_source, wall_holevo_cap, 100.0 * wall_loss_frac);

    assert!(ortho_err < 1.0e-15);
    assert!(i_helstrom < chi_nonortho && chi_nonortho < ln2 && holevo_gap > 0.11);
    assert!((wall_loss_frac - 0.5).abs() < 1.0e-15);
    println!("ALL HOLEVO QUANTUM BOUND & SUPER-HOLEVO WALL CHECKS PASSED");
}
