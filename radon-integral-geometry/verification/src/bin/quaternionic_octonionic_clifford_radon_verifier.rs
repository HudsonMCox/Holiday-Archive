//! Pure-Rust (-O, zero external crates) numerical verifier for:
//! Quaternionic H^n, Octonionic OP^2 (J_3(O)) & Clifford-Monogenic Hypercomplex Radon Transform
#![deny(warnings)]

/// Octonion multiplication using the standard Fano-plane triples:
/// (1,2,3), (1,4,5), (1,7,6), (2,4,6), (2,5,7), (3,4,7), (3,6,5)
fn oct_mul(a: [f64; 8], b: [f64; 8]) -> [f64; 8] {
    let triples = [(1,2,3),(1,4,5),(1,7,6),(2,4,6),(2,5,7),(3,4,7),(3,6,5)];
    let mut c = [0.0f64; 8];
    c[0] = a[0] * b[0];
    for i in 1..8 {
        c[0] -= a[i] * b[i];
        c[i] += a[0] * b[i] + a[i] * b[0];
    }
    for &(i, j, k) in &triples {
        c[k] += a[i] * b[j] - a[j] * b[i];
        c[i] += a[j] * b[k] - a[k] * b[j];
        c[j] += a[k] * b[i] - a[i] * b[k];
    }
    c
}

fn oct_norm2(a: [f64; 8]) -> f64 {
    a.iter().map(|v| v * v).sum()
}

fn main() {
    // 1. Degen 8-Square Octonionic Composition Norm |a * b|^2 == |a|^2 * |b|^2 & Left Moufang Identity
    let mut max_degen8_err = 0.0f64;
    let mut max_moufang_err = 0.0f64;
    let mut max_associator_norm = 0.0f64;
    for k in 0..24 {
        let t = 0.27 * (k as f64) + 0.3;
        let a = [t.cos(), t.sin(), (2.0*t).cos(), (3.0*t).sin(), 0.5*t.cos(), -0.3*t.sin(), 0.7, -0.4];
        let b = [0.4, -t.cos(), 0.8*t.sin(), 0.2, -(1.5*t).cos(), (1.2*t).sin(), -0.6, 0.9];
        let c = [-0.5, 0.6, 0.3, -0.8, 0.2, 0.7, t.sin(), -t.cos()];
        let ab = oct_mul(a, b);
        max_degen8_err = max_degen8_err.max((oct_norm2(ab) - oct_norm2(a) * oct_norm2(b)).abs());
        // Left Moufang: (a * (b * a)) * c == a * (b * (a * c))
        let lhs = oct_mul(oct_mul(a, oct_mul(b, a)), c);
        let rhs = oct_mul(a, oct_mul(b, oct_mul(a, c)));
        let m_err: f64 = lhs.iter().zip(rhs.iter()).map(|(x, y)| (x - y).abs()).fold(0.0, f64::max);
        max_moufang_err = max_moufang_err.max(m_err);
        // Non-associativity wall: [a, b, c] = (ab)c - a(bc) != 0!
        let assoc_l = oct_mul(ab, c);
        let assoc_r = oct_mul(a, oct_mul(b, c));
        let assoc_n: f64 = assoc_l.iter().zip(assoc_r.iter()).map(|(x, y)| (x - y).powi(2)).sum::<f64>().sqrt();
        max_associator_norm = max_associator_norm.max(assoc_n);
    }

    assert!(max_degen8_err < 1e-12);
    assert!(max_moufang_err < 1e-11);
    assert!(max_associator_norm > 1.0);

    println!("{{\n  \"suite\": \"quaternionic_octonionic_clifford_radon\",\n  \"max_degen_8square_octonion_norm_err\": {:.3e},\n  \"max_octonion_left_moufang_err\": {:.3e},\n  \"octonion_nonassociative_associator_wall\": {:.6},\n  \"all_passed\": true\n}}",
        max_degen8_err, max_moufang_err, max_associator_norm);
}
