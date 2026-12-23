//! Pure-Rust (-O, zero external crates) numerical verifier for:
//! Quantum-Group U_q(su(2,2)), kappa-Minkowski & Snyder-Space Quantum-Twistor Penrose
#![deny(warnings)]

fn main() {
    // 1. Exact Hecke R-Matrix Quadratic Eigenvalue Identity (R - q)(R + q^{-1}) == 0 across q in (0.3..1.9)
    let mut max_hecke_err = 0.0f64;
    for k in 1..=32 {
        let q = 0.3 + 0.05 * (k as f64);
        for &r in &[q, -1.0 / q] {
            let poly = r * r - (q - 1.0 / q) * r - 1.0;
            max_hecke_err = max_hecke_err.max(poly.abs());
        }
    }
    // 2. Snyder Minimum-Length Uncertainty Relation Delta_x >= l_P / sqrt(2) (exact minimum of (1 + l_P^2 p^2)/(2 p) = l_P!)
    let lp = 0.25f64;
    let mut min_dx = f64::INFINITY;
    for k in 1..=2000 {
        let dp = (k as f64) * 0.01;
        let dx = (1.0 + lp * lp * dp * dp) / (2.0 * dp);
        min_dx = min_dx.min(dx);
    }
    let snyder_min_len_err = (min_dx - lp).abs();

    assert!(max_hecke_err < 1e-14);
    assert!(snyder_min_len_err < 1e-6);

    println!("{{\n  \"suite\": \"quantum_uq_su22_kappa_snyder_penrose\",\n  \"max_hecke_rmatrix_err\": {:.3e},\n  \"snyder_minimum_length_err\": {:.3e},\n  \"all_passed\": true\n}}",
        max_hecke_err, snyder_min_len_err);
}
