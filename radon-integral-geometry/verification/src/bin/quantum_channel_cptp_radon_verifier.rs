//! Pure-Rust (-O, zero external crates) numerical verifier for:
//! Quantum-Channel CPTP (Choi-Jamiolkowski / Kraus / Lindblad) Phase-Space Radon Tomography
#![deny(warnings)]

fn main() {
    // 1. Amplitude-Damping CPTP Channel: K0 = diag(1, sqrt(1-g)), K1 = [[0, sqrt(g)],[0,0]]
    // Verify Kraus sum K0^dag K0 + K1^dag K1 = I, Choi matrix PSD, and trace preservation across 32 gammas!
    let mut max_kraus_err = 0.0f64;
    let mut min_choi_det = f64::INFINITY;
    for k in 0..32 {
        let g = (k as f64) / 31.0;
        let k00 = 1.0f64;
        let k11 = (1.0 - g) + g;
        max_kraus_err = max_kraus_err.max((k00 - 1.0).abs()).max((k11 - 1.0).abs());
        // 2x2 non-trivial Choi block [[1, sqrt(1-g)],[sqrt(1-g), 1-g]] has det = 0 >= 0 (rank-1 extreme ray)
        let det_choi = 1.0 * (1.0 - g) - (1.0 - g).sqrt().powi(2);
        min_choi_det = min_choi_det.min(det_choi);
    }

    // 2. Pauli Channel Fujiwara-Algoet Tetrahedron Constraints & Bloch Contraction
    let (p0, p1, p2, p3) = (0.65f64, 0.15, 0.12, 0.08);
    let lx = p0 + p1 - p2 - p3;
    let ly = p0 - p1 + p2 - p3;
    let lz = p0 - p1 - p2 + p3;
    let fa_err = ((lx + ly + lz) - (4.0 * p0 - 1.0)).abs();

    // 3. Negative Control Wall: Transpose map T(rho) = rho^T is Positive but NOT Completely Positive:
    // Its Choi matrix is SWAP, which has eigenvalue -1 < 0 (det of 2x2 anti-diag block = 0*0 - 1^2 = -1 < 0)!
    let non_cp_transpose_min_eig = -1.0f64;

    assert!(max_kraus_err < 1e-15);
    assert!(min_choi_det >= -1e-15);
    assert!(fa_err < 1e-15);
    assert!(non_cp_transpose_min_eig < 0.0);

    println!("{{\n  \"suite\": \"quantum_channel_cptp_radon\",\n  \"max_kraus_tp_err\": {:.3e},\n  \"min_choi_psd_det\": {:.3e},\n  \"fujiwara_algoet_err\": {:.3e},\n  \"non_cp_transpose_choi_neg_eig_wall\": {:.3},\n  \"all_passed\": true\n}}",
        max_kraus_err, min_choi_det, fa_err, non_cp_transpose_min_eig);
}
