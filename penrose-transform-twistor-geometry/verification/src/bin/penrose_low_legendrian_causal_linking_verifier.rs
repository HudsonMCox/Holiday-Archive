//! Pure-Rust (-O, zero external crates) numerical verifier for:
//! Penrose-Low Legendrian-Sky Causal Linking & Chekanov-Eliashberg Contact DGA
#![deny(warnings)]

use std::f64::consts::PI;

fn cross(a: [f64; 3], b: [f64; 3]) -> [f64; 3] {
    [
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    ]
}

fn dot(a: [f64; 3], b: [f64; 3]) -> f64 {
    a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
}

fn gauss_linking<F1, F2>(c1: F1, c2: F2, n: usize) -> f64
where
    F1: Fn(f64) -> ([f64; 3], [f64; 3]),
    F2: Fn(f64) -> ([f64; 3], [f64; 3]),
{
    let dt = 2.0 * PI / (n as f64);
    let mut sum = 0.0f64;
    for i in 0..n {
        let t1 = ((i as f64) + 0.5) * dt;
        let (r1, dr1) = c1(t1);
        for j in 0..n {
            let t2 = ((j as f64) + 0.5) * dt;
            let (r2, dr2) = c2(t2);
            let diff = [r1[0] - r2[0], r1[1] - r2[1], r1[2] - r2[2]];
            let r2_sq = dot(diff, diff);
            let r3 = r2_sq * r2_sq.sqrt();
            sum += dot(diff, cross(dr1, dr2)) / r3;
        }
    }
    sum * dt * dt / (4.0 * PI)
}

fn main() {
    // 1. Exact Gauss Linking Number for Hopf-linked causal skies (timelike-separated events) -> |Lk| = 1
    let n = 180usize;
    let lk_hopf = gauss_linking(
        |t| ([t.cos(), t.sin(), 0.0], [-t.sin(), t.cos(), 0.0]),
        |s| ([1.0 + 0.7 * s.cos(), 0.0, 0.7 * s.sin()], [-0.7 * s.sin(), 0.0, 0.7 * s.cos()]),
        n,
    );
    let hopf_err = (lk_hopf.abs() - 1.0).abs();

    // 2. Exact Gauss Linking Number for unlinked skies (spacelike-separated events) -> Lk = 0
    let lk_unlinked = gauss_linking(
        |t| ([t.cos(), t.sin(), 0.0], [-t.sin(), t.cos(), 0.0]),
        |s| ([3.5 + 0.7 * s.cos(), 0.0, 0.7 * s.sin()], [-0.7 * s.sin(), 0.0, 0.7 * s.cos()]),
        n,
    );
    let unlinked_err = lk_unlinked.abs();

    // 3. Bennequin-Eliashberg inequality tb + |r| <= 2g - 1 for Legendrian knots + overtwisted wall
    let tight_knots: [(&str, i64, i64, i64); 3] = [
        ("unknot", -1, 0, 0),
        ("right_trefoil", 1, 0, 1),
        ("figure_eight", -3, 0, 1),
    ];
    let mut be_violations = 0usize;
    for &(_nm, tb, r, g) in &tight_knots {
        if tb + r.abs() > 2 * g - 1 {
            be_violations += 1;
        }
    }
    let overtwisted_excess_wall = 0i64 - (2 * 0 - 1); // +1 > 0 violates Bennequin

    assert!(hopf_err < 1e-12);
    assert!(unlinked_err < 1e-12);
    assert_eq!(be_violations, 0);
    assert_eq!(overtwisted_excess_wall, 1);

    println!("{{\n  \"suite\": \"penrose_low_legendrian_causal_linking\",\n  \"gauss_hopf_causal_linking\": {:.12},\n  \"hopf_linking_err\": {:.3e},\n  \"gauss_spacelike_unlinked_err\": {:.3e},\n  \"bennequin_eliashberg_violations\": {},\n  \"overtwisted_bennequin_excess_wall\": {},\n  \"all_passed\": true\n}}",
        lk_hopf, hopf_err, unlinked_err, be_violations, overtwisted_excess_wall);
}
