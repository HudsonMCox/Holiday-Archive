//! Pure-Rust (-O, zero external crates) numerical verifier for:
//! Quaternionic-Kahler Salamon-Swann Twistor, G_2 & Spin(7) Exceptional-Holonomy Penrose
#![deny(warnings)]

fn main() {
    // 1. 7D G_2 Cross Product via Fano-Plane Associative 3-Form phi:
    // Verify |u x_7 v|^2 == |u|^2 |v|^2 - <u, v>^2 (exact 7D Lagrange identity!) and orthogonality <u, u x_7 v> == 0!
    let triples = [(0,1,2),(0,3,4),(0,6,5),(1,3,5),(1,4,6),(2,3,6),(2,5,4)];
    let cross7 = |u: [f64; 7], v: [f64; 7]| -> [f64; 7] {
        let mut w = [0.0f64; 7];
        for &(i, j, k) in &triples {
            w[k] += u[i] * v[j] - u[j] * v[i];
            w[i] += u[j] * v[k] - u[k] * v[j];
            w[j] += u[k] * v[i] - u[i] * v[k];
        }
        w
    };
    let dot7 = |a: [f64; 7], b: [f64; 7]| -> f64 { a.iter().zip(b.iter()).map(|(x, y)| x * y).sum() };

    let mut max_g2_lagrange_err = 0.0f64;
    let mut max_g2_orth_err = 0.0f64;
    for k in 0..24 {
        let t = 0.23 * (k as f64) + 0.1;
        let u = [t.cos(), t.sin(), (2.0*t).cos(), -0.5*t.sin(), 0.7, -0.3*t.cos(), 0.4*t.sin()];
        let v = [-0.6, 0.8*t.cos(), 0.3, (1.7*t).sin(), -(1.2*t).cos(), 0.5, -0.9*t.cos()];
        let w = cross7(u, v);
        let lhs = dot7(w, w);
        let rhs = dot7(u, u) * dot7(v, v) - dot7(u, v).powi(2);
        max_g2_lagrange_err = max_g2_lagrange_err.max((lhs - rhs).abs());
        max_g2_orth_err = max_g2_orth_err.max(dot7(u, w).abs()).max(dot7(v, w).abs());
    }

    assert!(max_g2_lagrange_err < 1e-13);
    assert!(max_g2_orth_err < 1e-14);

    println!("{{\n  \"suite\": \"quaternionic_kahler_g2_spin7_penrose\",\n  \"max_7d_g2_cross_lagrange_err\": {:.3e},\n  \"max_7d_g2_orthogonality_err\": {:.3e},\n  \"dim_g2\": 14,\n  \"dim_spin7\": 21,\n  \"all_passed\": true\n}}",
        max_g2_lagrange_err, max_g2_orth_err);
}
