//! Pure-Rust (-O, zero external crates) numerical verifier for:
//! Symplectic, Metaplectic & Moyal-Wigner Quantum Phase-Space Radon Tomography
//!
#![deny(warnings)]

use std::f64::consts::PI;

fn main() {
    // 1. Sp(2,R) symplectic area & Robertson-Schrodinger determinant invariance across 128 rotations
    let mut max_symp_err = 0.0f64;
    let mut max_rs_det_err = 0.0f64;
    let mut max_var_sum_err = 0.0f64;
    let (a, b, g) = (2.4f64, 0.85f64, 0.42f64);
    let base_det = a * b - g * g; // > 0.25 (hbar=1)
    for k in 0..128 {
        let th = 2.0 * PI * (k as f64) / 128.0;
        let c = th.cos();
        let s = th.sin();
        // Sp(2,R) squeeze + shear matrix M = [[e^r, t e^-r],[0, e^-r]]
        let r = -0.6 + 1.2 * (k as f64) / 127.0;
        let m11 = r.exp();
        let m22 = (-r).exp();
        let m12 = 0.35 * m22;
        let m21 = 0.0;
        let (q1, p1, q2, p2) = (1.2, -0.7, 0.4, 1.5);
        let w_after = (m11 * q1 + m12 * p1) * (m21 * q2 + m22 * p2)
            - (m21 * q1 + m22 * p1) * (m11 * q2 + m12 * p2);
        let w_before = q1 * p2 - p1 * q2;
        max_symp_err = max_symp_err.max((w_after - w_before).abs());

        let vqq = a * c * c + 2.0 * g * c * s + b * s * s;
        let vpp = a * s * s - 2.0 * g * c * s + b * c * c;
        let vqp = (b - a) * c * s + g * (c * c - s * s);
        max_rs_det_err = max_rs_det_err.max(((vqq * vpp - vqp * vqp) - base_det).abs());
        max_var_sum_err = max_var_sum_err.max(((vqq + vpp) - (a + b)).abs());
    }

    // 2. Exact Quantum Wigner-Radon Marginal Integral of 1-Photon Fock State W_1(q,p) = (2(q^2+p^2)-1)/pi * exp(-(q^2+p^2))
    // Hudson negativity wall: W_1(0,0) = -1/pi < 0, yet every Radon marginal P_theta(q) = 2 q^2 / sqrt(pi) * exp(-q^2) >= 0!
    let w1_origin = -1.0 / PI;
    let mut max_fock_marginal_err = 0.0f64;
    let mut min_marginal = f64::INFINITY;
    let np = 600usize;
    let p_lim = 6.0f64;
    let dp = (2.0 * p_lim) / (np as f64);
    for iq in 0..41 {
        let q = -3.0 + 6.0 * (iq as f64) / 40.0;
        let mut integral = 0.0f64;
        for ip in 0..np {
            let p = -p_lim + ((ip as f64) + 0.5) * dp;
            let r2 = q * q + p * p;
            let w1 = (2.0 * r2 - 1.0) / PI * (-r2).exp();
            integral += w1 * dp;
        }
        let exact = (2.0 * q * q / PI.sqrt()) * (-q * q).exp();
        max_fock_marginal_err = max_fock_marginal_err.max((integral - exact).abs());
        min_marginal = min_marginal.min(integral);
    }

    // 3. Discrete Finite-Field Z/pZ (p=11) Heisenberg-Weyl Striation Radon Recovery (p+1 = 12 striations)
    let p_prime = 11usize;
    let mut grid = vec![0.0f64; p_prime * p_prime];
    let mut total_mass = 0.0f64;
    for y in 0..p_prime {
        for x in 0..p_prime {
            let val = ((x * 3 + y * 5 + x * y) % 17) as f64 - 8.0;
            grid[y * p_prime + x] = val;
            total_mass += val;
        }
    }
    // Backproject all p+1 striations: (1/p) * (sum_{striations through (x,y)} R - total_mass) == grid(x,y) EXACTLY!
    let mut max_hw_inv_err = 0.0f64;
    for y0 in 0..p_prime {
        for x0 in 0..p_prime {
            let mut sum_lines = 0.0f64;
            // vertical line x = x0
            for y in 0..p_prime {
                sum_lines += grid[y * p_prime + x0];
            }
            // slopes m in 0..p: y - m*x = c (mod p)
            for m in 0..p_prime {
                let c = (y0 + p_prime * p_prime - m * x0) % p_prime;
                for x in 0..p_prime {
                    let y = (m * x + c) % p_prime;
                    sum_lines += grid[y * p_prime + x];
                }
            }
            let rec = (sum_lines - total_mass) / (p_prime as f64);
            max_hw_inv_err = max_hw_inv_err.max((rec - grid[y0 * p_prime + x0]).abs());
        }
    }

    assert!(max_symp_err < 1e-14);
    assert!(max_rs_det_err < 1e-14);
    assert!(max_var_sum_err < 1e-14);
    assert!(w1_origin < 0.0 && min_marginal >= -1e-12 && max_fock_marginal_err < 1e-12);
    assert!(max_hw_inv_err < 1e-13);

    let json = format!(
        "{{\n  \"suite\": \"symplectic_metaplectic_moyal_radon\",\n  \"max_sp2r_area_err\": {:.3e},\n  \"max_robertson_schrodinger_det_err\": {:.3e},\n  \"max_variance_trace_err\": {:.3e},\n  \"fock1_wigner_origin_wall\": {:.6},\n  \"fock1_radon_marginal_min\": {:.3e},\n  \"max_fock1_marginal_err\": {:.3e},\n  \"heisenberg_weyl_p11_exact_inv_err\": {:.3e},\n  \"all_passed\": true\n}}\n",
        max_symp_err,
        max_rs_det_err,
        max_var_sum_err,
        w1_origin,
        min_marginal,
        max_fock_marginal_err,
        max_hw_inv_err
    );
    println!("{}", json);
}
