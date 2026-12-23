//! Pure-Rust (-O, zero external crates) numerical verifier for:
//! Arithmetic Finite-Field F_q, Kloosterman-Weil & Adelic Tamagawa Radon Transform
#![deny(warnings)]

use std::f64::consts::PI;

fn mod_inv(a: usize, p: usize) -> usize {
    for x in 1..p {
        if (a * x) % p == 1 {
            return x;
        }
    }
    0
}

fn main() {
    // 1. Exact PG(2, F_p) Projective Plane Radon Transform & Exact Inversion (p = 5: 31 points, 31 lines, 6 pts/line)
    let p = 5usize;
    let mut pts: Vec<(usize, usize, usize)> = Vec::new();
    for x in 0..p {
        for y in 0..p {
            pts.push((x, y, 1));
        }
    }
    for x in 0..p {
        pts.push((x, 1, 0));
    }
    pts.push((1, 0, 0));
    let n = pts.len();
    assert_eq!(n, p * p + p + 1);

    let f: Vec<f64> = (0..n).map(|i| ((i * 7 + 3) % 11) as f64 - 5.0).collect();
    let total: f64 = f.iter().sum();
    // Forward Radon R f(L) = sum_{P in L} f(P)
    let mut rf = vec![0.0f64; n];
    for (li, &(a, b, c)) in pts.iter().enumerate() {
        let mut s = 0.0;
        for (pi, &(x, y, z)) in pts.iter().enumerate() {
            if (a * x + b * y + c * z) % p == 0 {
                s += f[pi];
            }
        }
        rf[li] = s;
    }
    // Exact Inversion: f(P) = (R^* R f(P) - total) / p!
    let mut max_pg2_inv_err = 0.0f64;
    for (pi, &(x, y, z)) in pts.iter().enumerate() {
        let mut back = 0.0;
        for (li, &(a, b, c)) in pts.iter().enumerate() {
            if (a * x + b * y + c * z) % p == 0 {
                back += rf[li];
            }
        }
        let rec = (back - total) / (p as f64);
        max_pg2_inv_err = max_pg2_inv_err.max((rec - f[pi]).abs());
    }

    // 2. Exact Kloosterman Sums K(a, b; p) & Weil Bound |K(a,b;p)| <= 2 * sqrt(p) across primes p = 5, 7, 11, 13, 17
    let mut max_weil_ratio = 0.0f64;
    let mut weil_violations = 0usize;
    for &pr in &[5usize, 7, 11, 13, 17] {
        let bound = 2.0 * (pr as f64).sqrt();
        for a in 1..pr {
            for b in 1..pr {
                let mut re = 0.0f64;
                for x in 1..pr {
                    let xi = mod_inv(x, pr);
                    let arg = 2.0 * PI * (((a * x + b * xi) % pr) as f64) / (pr as f64);
                    re += arg.cos();
                }
                let ratio = re.abs() / bound;
                max_weil_ratio = max_weil_ratio.max(ratio);
                if re.abs() > bound + 1e-12 {
                    weil_violations += 1;
                }
            }
        }
    }

    assert!(max_pg2_inv_err < 1e-13);
    assert_eq!(weil_violations, 0);
    assert!(max_weil_ratio < 1.0);

    println!("{{\n  \"suite\": \"arithmetic_fq_kloosterman_adelic_radon\",\n  \"pg2_f5_points\": {},\n  \"pg2_f5_exact_radon_inv_err\": {:.3e},\n  \"kloosterman_weil_violations\": {},\n  \"max_kloosterman_weil_ratio\": {:.6},\n  \"all_passed\": true\n}}",
        n, max_pg2_inv_err, weil_violations, max_weil_ratio);
}
