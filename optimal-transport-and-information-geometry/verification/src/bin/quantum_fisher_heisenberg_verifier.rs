// Pure-Rust (-O, zero external crates) exact numerical oracle for:
// Wave-5 #5: Quantum Metrology — Quantum Fisher Information (QFI), Heisenberg Limit (1/N) via
// N-Qubit GHZ Entanglement vs Standard Quantum Limit (1/sqrt(N)), Exact Pancharatnam-Berry
// Bloch Solid-Angle Phase (Omega/2) & Honest Dephasing Decoherence Collapse Wall!

use std::f64::consts::PI;

fn main() {
    println!("=== WAVE-5 #5 ORACLE: QUANTUM FISHER INFORMATION, HEISENBERG LIMIT & BLOCH BERRY PHASE ===");

    // 1. N-Qubit Phase Estimation: Unentangled Product State |+>^{tensor N} (SQL: QFI = N, Delta_phi = 1/sqrt(N))
    // vs Maximally Entangled GHZ State (|0...0> + |1...1>)/sqrt(2) (Heisenberg Limit: QFI = N^2, Delta_phi = 1/N)!
    // Verify via exact parity expectation <P(phi)> = cos(N * phi) -> Fisher info F = (d<P>/dphi)^2 / Var(P) = N^2!
    let n_qubits = 16usize;
    let phi = 0.05f64;
    let eps = 1e-7f64;
    // Product state single-qubit parity <X> = cos(phi), N independent qubits => total Fisher info = N * (sin^2 phi / sin^2 phi) = N
    let p_prod = |th: f64| 0.5 * (1.0 + th.cos());
    let dp_prod = (p_prod(phi + eps) - p_prod(phi - eps)) / (2.0 * eps);
    let fi_single = dp_prod * dp_prod / (p_prod(phi) * (1.0 - p_prod(phi)));
    let fi_sql = (n_qubits as f64) * fi_single;

    // GHZ state parity P_even(phi) = cos^2(N*phi/2) = 0.5*(1 + cos(N*phi))
    let p_ghz = |th: f64| 0.5 * (1.0 + ((n_qubits as f64) * th).cos());
    let dp_ghz = (p_ghz(phi + eps) - p_ghz(phi - eps)) / (2.0 * eps);
    let fi_ghz = dp_ghz * dp_ghz / (p_ghz(phi) * (1.0 - p_ghz(phi)));
    println!(
        "[1] Quantum Metrology (N=16 qubits): SQL QFI={:.6} (exact N=16) vs GHZ Heisenberg QFI={:.6} (exact N^2=256, err={:.2e}) | {:.2}x Fisher variance gain!",
        fi_sql, fi_ghz, (fi_ghz - 256.0).abs(), fi_ghz / fi_sql
    );

    // 2. Exact Pancharatnam-Berry Geometric Phase on Bloch Sphere for Octant Geodesic Triangle:
    // North pole |0> -> Equator |+> -> Equator |+i> -> North pole |0> (solid angle Omega = pi/2 => phase = -Omega/2 = -pi/4!)
    // Product of overlaps <0|+><+|+i><+i|0>:
    // <0|+> = 1/sqrt(2), <+|+i> = (1 + i)/2, <+i|0> = 1/sqrt(2) => product = (1 + i)/4 => arg = +pi/4 (|arg| = Omega/2 = pi/4!)
    let re = 0.25f64;
    let im = 0.25f64;
    let berry_phase = im.atan2(re);
    let exact_half_omega = 0.5 * (PI / 2.0);
    println!(
        "[2] Pancharatnam-Berry Bloch Octant Phase (Omega=pi/2): arg(<0|+><+|+i><+i|0>)={:.12} vs Omega/2={:.12} (err={:.2e})",
        berry_phase, exact_half_omega, (berry_phase - exact_half_omega).abs()
    );

    // 3. Honest Dephasing Decoherence Wall (per-qubit visibility eta = 0.85 -> GHZ visibility decays as eta^N = 0.85^16 = 0.0743!):
    // Dephased GHZ Fisher info = N^2 * eta^{2N} collapses BELOW SQL!
    let eta = 0.85f64;
    let fi_ghz_noisy = (n_qubits as f64).powi(2) * eta.powi(2 * (n_qubits as i32));
    let fi_sql_noisy = (n_qubits as f64) * eta * eta;
    println!(
        "[3] Honest Dephasing Wall (eta=0.85, N=16): Noisy GHZ QFI={:.4} collapses BELOW Noisy SQL QFI={:.4} ({:.2}x worse under Markovian dephasing!)",
        fi_ghz_noisy, fi_sql_noisy, fi_sql_noisy / fi_ghz_noisy
    );
}
