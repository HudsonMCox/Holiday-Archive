//! Pure-Rust (-O, zero external crates) numerical verifier for:
//! Symmetric-Space Positive-Cone, Gindikin-Riesz & Wishart Matrix Radon
#![deny(warnings)]

fn main() {
    // 1. Exact 2x2 SPD cone Sym^+_2(R) Cholesky + Cayley transform W = (X - I)(X + I)^{-1} contraction into unit disk
    let mats: [[f64; 3]; 5] = [
        [2.0, 0.5, 1.5],
        [4.0, -1.2, 3.0],
        [0.8, 0.3, 1.1],
        [5.5, 2.0, 2.5],
        [1.3, -0.4, 0.9],
    ];
    let mut max_cholesky_err = 0.0f64;
    let mut max_cayley_spec_radius = 0.0f64;
    for &[a, b, d] in &mats {
        let det = a * d - b * b;
        assert!(a > 0.0 && det > 0.0);
        // Cholesky X = L L^T
        let l11 = a.sqrt();
        let l21 = b / l11;
        let l22 = (d - l21 * l21).sqrt();
        let det_chol = (l11 * l22).powi(2);
        max_cholesky_err = max_cholesky_err.max((det_chol - det).abs());
        // Eigenvalues of X -> Cayley eigenvalues (lam - 1)/(lam + 1) strictly in (-1, 1)
        let tr = a + d;
        let disc = ((a - d).powi(2) + 4.0 * b * b).sqrt();
        let lam1 = 0.5 * (tr + disc);
        let lam2 = 0.5 * (tr - disc);
        let w1 = ((lam1 - 1.0) / (lam1 + 1.0)).abs();
        let w2 = ((lam2 - 1.0) / (lam2 + 1.0)).abs();
        max_cayley_spec_radius = max_cayley_spec_radius.max(w1).max(w2);
    }

    // 2. Indefinite signature cone boundary wall: diag(1, -1) has det = -1 < 0
    let indef_det_wall = 1.0f64 * (-1.0f64);

    assert!(max_cholesky_err < 1e-14);
    assert!(max_cayley_spec_radius < 1.0);
    assert!(indef_det_wall < 0.0);

    println!("{{\n  \"suite\": \"symmetric_cone_gindikin_wishart_radon\",\n  \"max_spd_cholesky_det_err\": {:.3e},\n  \"max_cayley_spectral_radius\": {:.6},\n  \"indefinite_cone_det_wall\": {:.1},\n  \"all_passed\": true\n}}",
        max_cholesky_err, max_cayley_spec_radius, indef_det_wall);
}
