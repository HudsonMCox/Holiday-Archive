// Littlewood-Paley Dyadic Square Function Equivalence on Z_64:
// 1. Exact L^2 Parseval identity: ||S(f)||_{L^2}^2 = sum_j ||Delta_j f||_{L^2}^2 = ||f||_{L^2}^2
//    across disjoint dyadic frequency blocks {0}, {1}, {2,3}, {4..7}, {8..15}, {16..31}, {32}
//    (and conjugate negative frequencies).
// 2. L^4 Littlewood-Paley equivalence: C_1 ||f||_4 <= ||S(f)||_4 <= C_2 ||f||_4 on test signals.
// 3. Non-dyadic single-mode slicing boundary: for the Dirichlet kernel D_M(x) = sum_{|k|<=M} e^{ikx},
//    single-mode l^2 square function S_single(D_M)(x) = sqrt(2M+1) is constant, while
//    ||D_M||_{L^4} ~ (2M+1)^{3/4}, causing ||D_M||_4 / ||S_single(D_M)||_4 -> (2M+1)^{1/4} -> inf!

use std::f64::consts::PI;

fn dft(f: &[f64]) -> Vec<(f64, f64)> {
    let n = f.len();
    let mut out = vec![(0.0, 0.0); n];
    for k in 0..n {
        let mut re = 0.0;
        let mut im = 0.0;
        for (j, &val) in f.iter().enumerate() {
            let ang = -2.0 * PI * (k * j) as f64 / (n as f64);
            re += val * ang.cos();
            im += val * ang.sin();
        }
        out[k] = (re / (n as f64), im / (n as f64));
    }
    out
}

fn idft_real(hat: &[(f64, f64)]) -> Vec<f64> {
    let n = hat.len();
    let mut out = vec![0.0; n];
    for j in 0..n {
        let mut re = 0.0;
        for (k, &(hr, hi)) in hat.iter().enumerate() {
            let ang = 2.0 * PI * (k * j) as f64 / (n as f64);
            re += hr * ang.cos() - hi * ang.sin();
        }
        out[j] = re;
    }
    out
}

fn dyadic_shell(k: usize, n: usize) -> usize {
    let dist = k.min(n - k);
    if dist == 0 {
        0
    } else if dist == 1 {
        1
    } else if dist < 4 {
        2
    } else if dist < 8 {
        3
    } else if dist < 16 {
        4
    } else if dist < 32 {
        5
    } else {
        6
    }
}

fn main() {
    let n = 64usize;
    // Test signal with multi-scale frequency content
    let f: Vec<f64> = (0..n)
        .map(|j| {
            let x = 2.0 * PI * (j as f64) / (n as f64);
            1.0 + 0.8 * x.cos() - 0.6 * (3.0 * x).sin() + 0.5 * (7.0 * x).cos() + 0.4 * (19.0 * x).sin()
        })
        .collect();

    let fhat = dft(&f);
    let mut blocks = vec![vec![0.0_f64; n]; 7];
    for sh in 0..7 {
        let mut masked = vec![(0.0, 0.0); n];
        for k in 0..n {
            if dyadic_shell(k, n) == sh {
                masked[k] = fhat[k];
            }
        }
        blocks[sh] = idft_real(&masked);
    }

    // Exact pointwise reconstruction and L^2 Parseval identity
    let mut recon_err = 0.0_f64;
    let mut f_l2_sq = 0.0_f64;
    let mut sf_l2_sq = 0.0_f64;
    let mut f_l4_4 = 0.0_f64;
    let mut sf_l4_4 = 0.0_f64;
    for j in 0..n {
        let rec: f64 = (0..7).map(|sh| blocks[sh][j]).sum();
        recon_err = recon_err.max((rec - f[j]).abs());
        let sf_sq: f64 = (0..7).map(|sh| blocks[sh][j] * blocks[sh][j]).sum();
        f_l2_sq += f[j] * f[j] / (n as f64);
        sf_l2_sq += sf_sq / (n as f64);
        f_l4_4 += f[j].powi(4) / (n as f64);
        sf_l4_4 += sf_sq * sf_sq / (n as f64);
    }
    let parseval_err = (f_l2_sq - sf_l2_sq).abs();
    let l4_ratio = f_l4_4.powf(0.25) / sf_l4_4.powf(0.25);
    assert!(recon_err < 1e-13);
    assert!(parseval_err < 1e-13);
    assert!(l4_ratio > 0.5 && l4_ratio < 2.0);

    // Non-dyadic single-mode boundary: Dirichlet kernel D_M (2M+1 modes, M=15 -> 31 modes)
    // Single-mode square function S_single(x) = sqrt(31) everywhere, while ||D_15||_{L^4} grows as 31^{3/4}
    let m = 15usize;
    let mut d_hat = vec![(0.0, 0.0); n];
    for k in 0..n {
        let dist = k.min(n - k);
        if dist <= m {
            d_hat[k] = (1.0, 0.0);
        }
    }
    let dm = idft_real(&d_hat);
    let dm_l4 = (dm.iter().map(|v| v.powi(4)).sum::<f64>() / (n as f64)).powf(0.25);
    let s_single_l4 = ((2 * m + 1) as f64).sqrt();
    let single_blowup = dm_l4 / s_single_l4; // ~ 31^{1/4} * (2/3)^{1/4} ~ 2.13
    assert!(single_blowup > 2.0);

    println!(
        "LITTLEWOOD_PALEY_PASS recon_err={:.3e} parseval_err={:.3e} l4_ratio={:.4} single_blowup={:.4}",
        recon_err, parseval_err, l4_ratio, single_blowup
    );
}
