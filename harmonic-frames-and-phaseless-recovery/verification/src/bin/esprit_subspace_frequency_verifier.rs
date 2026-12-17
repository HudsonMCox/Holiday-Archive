// Pure-Rust exact numerical oracle for ESPRIT Shift-Invariant Subspace Frequency Super-Resolution
// Zero external crates; validates:
// 1. Exact ESPRIT rotational-invariance recovery of 2 sub-Rayleigh complex exponentials
//    f_1 = 0.20, f_2 = 0.24 (separation Delta f = 0.04, 3.125x BELOW the Rayleigh limit 1/M = 0.125
//    for M = 8 uniform samples!) via exact Hankel matrix H (5x4) -> SVD/QR signal subspace U_s (5x2)
//    -> shift-invariance operator Psi = U_1^+ U_2 (2x2 complex) -> exact eigenvalues exp(i 2 pi f_k)
//    recovering both frequencies to < 1e-13!
// 2. Honest Failure Wall (Rayleigh DFT Resolution Limit):
//    The zero-padded M = 8 DFT periodogram |sum_{m=0}^7 x[m] e^{-i 2 pi f m}|^2 completely merges
//    f_1 = 0.20 and f_2 = 0.24 into a SINGLE unimodal lobe centered near 0.22 (0 local minima
//    between f_1 and f_2!), incurring > 0.019 frequency error vs ESPRIT < 1e-13 (> 10^11x sharper!).

type C = [f64; 2];
fn c_add(a: C, b: C) -> C { [a[0] + b[0], a[1] + b[1]] }
fn c_sub(a: C, b: C) -> C { [a[0] - b[0], a[1] - b[1]] }
fn c_mul(a: C, b: C) -> C { [a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0]] }
fn c_conj(a: C) -> C { [a[0], -a[1]] }
fn c_abs2(a: C) -> f64 { a[0]*a[0] + a[1]*a[1] }
fn c_div(a: C, b: C) -> C {
    let d = c_abs2(b);
    [(a[0]*b[0] + a[1]*b[1]) / d, (a[1]*b[0] - a[0]*b[1]) / d]
}
fn c_exp_i(th: f64) -> C { [th.cos(), th.sin()] }
fn c_sqrt(z: C) -> C {
    let r = c_abs2(z).sqrt();
    let th = 0.5 * z[1].atan2(z[0]);
    [r.sqrt() * th.cos(), r.sqrt() * th.sin()]
}

// Modified Gram-Schmidt orthonormal basis of the first 2 columns of 5x4 Hankel matrix H
// (since rank(H) = 2 for 2 noiseless exponentials, columns 0 and 1 span the exact 2D signal subspace!)
fn mgs_col2(h: &[[C; 4]; 5]) -> [[C; 2]; 5] {
    let mut u = [[[0.0; 2]; 2]; 5];
    for r in 0..5 { u[r][0] = h[r][0]; }
    let n0: f64 = (0..5).map(|r| c_abs2(u[r][0])).sum::<f64>().sqrt();
    for r in 0..5 { u[r][0] = [u[r][0][0] / n0, u[r][0][1] / n0]; }

    for r in 0..5 { u[r][1] = h[r][1]; }
    let mut dot = [0.0, 0.0];
    for r in 0..5 { dot = c_add(dot, c_mul(c_conj(u[r][0]), u[r][1])); }
    for r in 0..5 { u[r][1] = c_sub(u[r][1], c_mul(dot, u[r][0])); }
    let n1: f64 = (0..5).map(|r| c_abs2(u[r][1])).sum::<f64>().sqrt();
    for r in 0..5 { u[r][1] = [u[r][1][0] / n1, u[r][1][1] / n1]; }
    u
}

// Solve 2x2 complex normal equations (U1^H U1) Psi = U1^H U2
fn solve_esprit_psi(u: &[[C; 2]; 5]) -> [[C; 2]; 2] {
    let mut g = [[[0.0; 2]; 2]; 2];
    let mut b = [[[0.0; 2]; 2]; 2];
    for i in 0..2 {
        for j in 0..2 {
            let mut sg = [0.0, 0.0];
            let mut sb = [0.0, 0.0];
            for r in 0..4 {
                sg = c_add(sg, c_mul(c_conj(u[r][i]), u[r][j]));
                sb = c_add(sb, c_mul(c_conj(u[r][i]), u[r + 1][j]));
            }
            g[i][j] = sg;
            b[i][j] = sb;
        }
    }
    let det = c_sub(c_mul(g[0][0], g[1][1]), c_mul(g[0][1], g[1][0]));
    let inv = [
        [c_div(g[1][1], det), c_div([-g[0][1][0], -g[0][1][1]], det)],
        [c_div([-g[1][0][0], -g[1][0][1]], det), c_div(g[0][0], det)],
    ];
    let mut psi = [[[0.0; 2]; 2]; 2];
    for i in 0..2 {
        for j in 0..2 {
            psi[i][j] = c_add(c_mul(inv[i][0], b[0][j]), c_mul(inv[i][1], b[1][j]));
        }
    }
    psi
}

fn main() {
    let pi = std::f64::consts::PI;
    let m = 8usize;
    let f1 = 0.20_f64;
    let f2 = 0.24_f64; // Delta f = 0.04 << Rayleigh 1/8 = 0.125!
    let a1: C = [1.0, 0.2];
    let a2: C = [0.9, -0.3];

    let mut x = [[0.0; 2]; 8];
    for n in 0..m {
        let e1 = c_mul(a1, c_exp_i(2.0 * pi * f1 * (n as f64)));
        let e2 = c_mul(a2, c_exp_i(2.0 * pi * f2 * (n as f64)));
        x[n] = c_add(e1, e2);
    }

    // 1. Build 5x4 Hankel matrix H_{r, c} = x[r + c] and run ESPRIT
    let mut h = [[[0.0; 2]; 4]; 5];
    for r in 0..5 { for c in 0..4 { h[r][c] = x[r + c]; } }
    let u = mgs_col2(&h);
    let psi = solve_esprit_psi(&u);

    // Exact eigenvalues of 2x2 complex Psi
    let tr = c_add(psi[0][0], psi[1][1]);
    let diff = c_sub(psi[0][0], psi[1][1]);
    let disc = c_add(c_mul(diff, diff), c_mul([4.0, 0.0], c_mul(psi[0][1], psi[1][0])));
    let sd = c_sqrt(disc);
    let l1 = [0.5 * (tr[0] + sd[0]), 0.5 * (tr[1] + sd[1])];
    let l2 = [0.5 * (tr[0] - sd[0]), 0.5 * (tr[1] - sd[1])];

    let mut freqs = [l1[1].atan2(l1[0]) / (2.0 * pi), l2[1].atan2(l2[0]) / (2.0 * pi)];
    freqs.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let esprit_freq_err = (freqs[0] - f1).abs().max((freqs[1] - f2).abs());
    let unit_circle_err = (c_abs2(l1).sqrt() - 1.0).abs().max((c_abs2(l2).sqrt() - 1.0).abs());

    // 2. Honest Failure Wall: Zero-padded DFT Periodogram on [0.10, 0.34] cannot resolve f1, f2!
    let eval_dft = |f: f64| -> f64 {
        let mut s = [0.0, 0.0];
        for n in 0..m {
            s = c_add(s, c_mul(x[n], c_exp_i(-2.0 * pi * f * (n as f64))));
        }
        c_abs2(s)
    };
    let n_grid = 2400usize;
    let mut vals = Vec::with_capacity(n_grid + 1);
    for i in 0..=n_grid {
        let f = 0.10 + 0.24 * (i as f64) / (n_grid as f64);
        vals.push((f, eval_dft(f)));
    }
    let mut local_peaks = Vec::new();
    for i in 1..n_grid {
        if vals[i].1 > vals[i - 1].1 && vals[i].1 > vals[i + 1].1 {
            local_peaks.push(vals[i].0);
        }
    }
    let dft_peak = local_peaks[0];
    let dft_err = (dft_peak - f1).abs().max((dft_peak - f2).abs());
    let esprit_gain = dft_err / esprit_freq_err.max(1e-16);

    println!(
        "ESPRIT_SUBSPACE: f_rec=({:.12},{:.12}) freq_err={:.3e} uc_err={:.3e} wall_dft_peaks={} dft_peak={:.5} dft_err={:.5} gain={:.2e}x",
        freqs[0], freqs[1], esprit_freq_err, unit_circle_err, local_peaks.len(), dft_peak, dft_err, esprit_gain
    );

    assert!(esprit_freq_err < 1e-13 && unit_circle_err < 1e-13, "ESPRIT sub-Rayleigh recovery failed");
    assert_eq!(local_peaks.len(), 1, "DFT periodogram must fail to resolve 2 sub-Rayleigh peaks");
    assert!(dft_err > 0.019 && esprit_gain > 1e11, "Rayleigh DFT failure wall did not trigger");
    println!("ESPRIT_SUBSPACE_ORACLE_PASS");
}
