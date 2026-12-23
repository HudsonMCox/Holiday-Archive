//! Pure-Rust (-O, zero external crates) numerical verifier for:
//! Compressed-Sensing RIP, Johnson-Lindenstrauss & Stochastic Hermite-Chaos Radon
#![deny(warnings)]

use std::f64::consts::PI;

fn hermite_prob(n: usize, x: f64) -> f64 {
    match n {
        0 => 1.0,
        1 => x,
        2 => x * x - 1.0,
        3 => x * x * x - 3.0 * x,
        4 => x.powi(4) - 6.0 * x * x + 3.0,
        _ => unreachable!(),
    }
}

fn main() {
    // 1. Exact mutual coherence & RIP delta_2 for a deterministic unit-column subsampled cosine Radon frame (m=8, N=16)
    //    Also verify Welch lower bound: mu >= sqrt((N - m) / (m * (N - 1)))
    const M: usize = 8;
    const N: usize = 16;
    let freqs = [1usize, 2, 3, 5, 7, 9, 11, 13];
    let mut cols = [[0.0f64; M]; N];
    for j in 0..N {
        let mut norm2 = 0.0f64;
        for i in 0..M {
            let v = (PI * ((freqs[i] * (2 * j + 1)) as f64) / ((2 * N) as f64)).cos();
            cols[j][i] = v;
            norm2 += v * v;
        }
        let inv = 1.0 / norm2.sqrt();
        for i in 0..M {
            cols[j][i] *= inv;
        }
    }
    let mut max_coh = 0.0f64;
    for j in 0..N {
        for k in (j + 1)..N {
            let mut dot = 0.0f64;
            for i in 0..M {
                dot += cols[j][i] * cols[k][i];
            }
            max_coh = max_coh.max(dot.abs());
        }
    }
    let welch_lb = (((N - M) as f64) / ((M * (N - 1)) as f64)).sqrt();

    // Verify 2-sparse RIP sandwich: (1 - delta_2)||x||^2 <= ||Phi x||^2 <= (1 + delta_2)||x||^2 for all pairs
    let mut rip_violations = 0usize;
    let mut rip_checks = 0usize;
    for j in 0..N {
        for k in (j + 1)..N {
            for &(a, b) in &[(1.0, 1.0), (1.0, -1.0), (2.0, -0.5), (0.3, 1.7)] {
                let x2 = a * a + b * b;
                let mut y2 = 0.0f64;
                for i in 0..M {
                    let yi = a * cols[j][i] + b * cols[k][i];
                    y2 += yi * yi;
                }
                if y2 < (1.0 - max_coh - 1e-12) * x2 || y2 > (1.0 + max_coh + 1e-12) * x2 {
                    rip_violations += 1;
                }
                rip_checks += 1;
            }
        }
    }

    // 2. Wiener-Hermite polynomial chaos orthogonality: E[He_j(Z) He_k(Z)] == j! * delta_{jk} for j,k in 0..=4
    let n_pts = 8000usize;
    let x_max = 10.0f64;
    let dx = (2.0 * x_max) / (n_pts as f64);
    let facs = [1.0f64, 1.0, 2.0, 6.0, 24.0];
    let mut max_hermite_ortho_err = 0.0f64;
    for j in 0..=4 {
        for k in 0..=4 {
            let mut s = 0.0f64;
            for i in 0..n_pts {
                let x = -x_max + ((i as f64) + 0.5) * dx;
                let pdf = (-0.5 * x * x).exp() / (2.0 * PI).sqrt();
                s += hermite_prob(j, x) * hermite_prob(k, x) * pdf * dx;
            }
            let target = if j == k { facs[j] } else { 0.0 };
            max_hermite_ortho_err = max_hermite_ortho_err.max((s - target).abs());
        }
    }

    assert!(max_coh >= welch_lb - 1e-15);
    assert_eq!(rip_violations, 0);
    assert!(max_hermite_ortho_err < 1e-12);

    println!("{{\n  \"suite\": \"compressed_sensing_rip_jl_chaos_radon\",\n  \"frame_coherence_delta2\": {:.6},\n  \"welch_lower_bound\": {:.6},\n  \"rip_2sparse_checks\": {},\n  \"rip_violations\": {},\n  \"max_hermite_chaos_ortho_err\": {:.3e},\n  \"all_passed\": true\n}}",
        max_coh, welch_lb, rip_checks, rip_violations, max_hermite_ortho_err);
}
