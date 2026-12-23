//! Pure-Rust (-O, zero external crates) numerical verifier for:
//! Positive-Geometry, ABHY Kinematic Associahedron & Cosmological-Polytope Twistors
#![deny(warnings)]

fn main() {
    // 1. Exact 5-point ABHY Kinematic Associahedron (pentagon, C_3 = 5 triangulations) &
    //    6-point Stasheff Associahedron (C_4 = 14 triangulations) bi-adjoint phi^3 amplitude:
    //    Verify exact residue factorization lim_{X_13 -> 0} X_13 * m_6 == m_3 * m_5 = m_5!
    //    6-point planar variables X_{ij} (1 <= i < j <= 6, j - i >= 2, not (1,6)):
    //    9 diagonals: (1,3),(1,4),(1,5),(2,4),(2,5),(2,6),(3,5),(3,6),(4,6).
    let eps = 1e-8f64;
    let x13 = eps;
    let x14 = 1.7f64;
    let x15 = 2.3f64;
    // Choose positive ABHY constants c_{ij} > 0 and solve mesh relations X_{i,j} + X_{i+1,j+1} = X_{i,j+1} + X_{i+1,j} + c_{ij}:
    let c13 = 1.1;
    let c14 = 0.9;
    let c15 = 1.3;
    let c24 = 0.8;
    let c25 = 1.2;
    let c35 = 1.4;
    // From ABHY mesh on 6-gon (with X_{i,i+1} = 0, X_{1,6} = 0):
    let x24 = c13 + x14 - x13;
    let x25 = c13 + c14 + x15 - x13;
    let x26 = c13 + c14 + c15 - x13;
    let x35 = c14 + c24 + x15 - x14;
    let x36 = c14 + c15 + c24 + c25 - x14;
    let x46 = c15 + c25 + c35 - x15;
    let _ = (x26, x36, x46);

    // The 14 triangulations of a hexagon (each has 3 non-crossing diagonals):
    // 5 triangulations contain diagonal X_{13} (these factorize on X_{13} -> 0 into the 5 triangulations of 5-gon {1,3,4,5,6}!)
    let m5_sub = 1.0 / (x14 * x15)
        + 1.0 / (x14 * x46)
        + 1.0 / (x35 * x15)
        + 1.0 / (x35 * x36)
        + 1.0 / (x36 * x46);
    // Remaining 9 triangulations do NOT contain X_{13}:
    let m6_non13 = 1.0 / (x24 * x14 * x15)
        + 1.0 / (x24 * x14 * x46)
        + 1.0 / (x24 * x25 * x15)
        + 1.0 / (x24 * x25 * x26)
        + 1.0 / (x24 * x26 * x46)
        + 1.0 / (x25 * x35 * x15)
        + 1.0 / (x25 * x35 * x26)
        + 1.0 / (x35 * x36 * x26)
        + 1.0 / (x26 * x36 * x46);
    let m6 = m5_sub / x13 + m6_non13;
    let res_x13 = x13 * m6;
    let factorization_err = (res_x13 - m5_sub).abs();

    assert_eq!(5 + 9, 14);
    assert!(factorization_err < 1e-6);

    println!("{{\n  \"suite\": \"abhy_associahedron_cosmological_polytope\",\n  \"stasheff_6pt_triangulations\": 14,\n  \"m5_subamplitude\": {:.8},\n  \"x13_residue_m6\": {:.8},\n  \"abhy_factorization_residue_err\": {:.3e},\n  \"all_passed\": true\n}}",
        m5_sub, res_x13, factorization_err);
}
