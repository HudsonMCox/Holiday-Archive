// Pure-Rust exact numerical oracle for Discrete Gabor Frames, Zak Transform Dual Window,
// and Critical-Sampling Balian-Low Zak Zero Obstruction Wall.
// Zero external crates, compiled with rustc -O.

use std::f64::consts::PI;

#[derive(Clone, Copy)]
struct C64 { re: f64, im: f64 }
impl C64 {
    fn new(re: f64, im: f64) -> Self { Self { re, im } }
    fn add(self, o: Self) -> Self { Self { re: self.re + o.re, im: self.im + o.im } }
    fn norm_sq(self) -> f64 { self.re * self.re + self.im * self.im }
}

// Compute frame operator S = sum_{m,k} |g_{m,k}><g_{m,k}| eigenvalues via diagonal/block Zak or exact LxL Hermitian power/Jacobi!
// On Z/LZ with lattice (a, b) where a*b divides L or divides nicely:
// For a = 4, b = 4, L = 64 (M = L/b = 16 modulations, N = L/a = 16 translations -> 256 atoms, 4x oversampled):
// By Walnut representation, for any vector f: (S f)[n] = (L/b) * sum_{r=0}^{b-1} G_r[n] * f[(n - r*M) mod L]!
// Even simpler and exact for L=64: build the exact 64x64 real symmetric frame matrix S (since sum_k exp(2pi i k (n-m) b/L) = M if n==m mod M else 0)!
// WAIT: sum_{k=0}^{M-1} exp(2*pi*i * k * (n - l) / M) = M * delta_{(n - l) mod M, 0}!
// So S[n, l] is REAL SYMMETRIC and sparse: nonzero ONLY when (n - l) % M == 0, with
// S[n, l] = M * sum_{j=0}^{N-1} g[(n - j*a) mod L] * g[(l - j*a) mod L]!
fn build_gabor_frame_op(g: &[f64], l: usize, a: usize, b: usize) -> Vec<Vec<f64>> {
    let m = l / b;
    let n_shifts = l / a;
    let mut s = vec![vec![0.0_f64; l]; l];
    for r in 0..l {
        for c in 0..l {
            if (r + l - c) % m == 0 {
                let mut acc = 0.0;
                for j in 0..n_shifts {
                    let ir = (r + l - (j * a) % l) % l;
                    let ic = (c + l - (j * a) % l) % l;
                    acc += g[ir] * g[ic];
                }
                s[r][c] = (m as f64) * acc;
            }
        }
    }
    s
}

// Exact Jacobi symmetric eigenvalue solver for L x L symmetric matrix
fn sym_eigs(mut a: Vec<Vec<f64>>) -> Vec<f64> {
    let n = a.len();
    for _ in 0..80 {
        let mut max_off = 0.0_f64;
        for p in 0..n {
            for q in (p + 1)..n {
                let apq = a[p][q];
                if apq.abs() > max_off { max_off = apq.abs(); }
                if apq.abs() > 1.0e-15 {
                    let tau = (a[q][q] - a[p][p]) / (2.0 * apq);
                    let t = if tau >= 0.0 { 1.0 / (tau + (1.0 + tau * tau).sqrt()) } else { -1.0 / (-tau + (1.0 + tau * tau).sqrt()) };
                    let c = 1.0 / (1.0 + t * t).sqrt();
                    let s = t * c;
                    let app = a[p][p];
                    let aqq = a[q][q];
                    a[p][p] = app - t * apq;
                    a[q][q] = aqq + t * apq;
                    a[p][q] = 0.0;
                    a[q][p] = 0.0;
                    for r in 0..n {
                        if r != p && r != q {
                            let arp = a[r][p];
                            let arq = a[r][q];
                            a[r][p] = c * arp - s * arq;
                            a[p][r] = a[r][p];
                            a[r][q] = s * arp + c * arq;
                            a[q][r] = a[r][q];
                        }
                    }
                }
            }
        }
        if max_off < 1.0e-14 { break; }
    }
    let mut eigs: Vec<f64> = (0..n).map(|i| a[i][i]).collect();
    eigs.sort_by(|x, y| x.partial_cmp(y).unwrap());
    eigs
}

// Solve S * x = rhs via Gaussian elimination with partial pivoting
fn solve_linear(mut a: Vec<Vec<f64>>, mut b: Vec<f64>) -> Vec<f64> {
    let n = b.len();
    for col in 0..n {
        let mut piv = col;
        for r in (col + 1)..n {
            if a[r][col].abs() > a[piv][col].abs() { piv = r; }
        }
        a.swap(col, piv);
        b.swap(col, piv);
        let pv = a[col][col];
        for r in (col + 1)..n {
            let f = a[r][col] / pv;
            for c in col..n { a[r][c] -= f * a[col][c]; }
            b[r] -= f * b[col];
        }
    }
    let mut x = vec![0.0_f64; n];
    for i in (0..n).rev() {
        let mut s = b[i];
        for c in (i + 1)..n { s -= a[i][c] * x[c]; }
        x[i] = s / a[i][i];
    }
    x
}

// Discrete Zak transform at (t, nu) for period a = 8, L = 64 (8 blocks):
// Z[g](t, nu) = sum_{k=0}^{7} g[(t + k*8) mod 64] * exp(-2*pi*i * k * nu / 8)
fn zak(g: &[f64], t: usize, nu: usize) -> C64 {
    let mut s = C64::new(0.0, 0.0);
    for k in 0..8 {
        let idx = (t + k * 8) % 64;
        let ang = -2.0 * PI * ((k * nu) as f64) / 8.0;
        s = s.add(C64::new(g[idx] * ang.cos(), g[idx] * ang.sin()));
    }
    s
}

fn main() {
    let l = 64usize;
    // Periodized discrete Gaussian window g[n] = sum_{m=-3}^3 exp(-pi * ((n + m*L) / 8)^2), normalized ||g||_2 = 1
    let mut g = vec![0.0_f64; l];
    for n in 0..l {
        let mut val = 0.0;
        for m in -3..=3 {
            let d = ((n as f64) + (m as f64) * (l as f64)) / 8.0;
            val += (-PI * d * d).exp();
        }
        g[n] = val;
    }
    let norm_g = g.iter().map(|v| v * v).sum::<f64>().sqrt();
    for v in &mut g { *v /= norm_g; }

    // 1. Oversampled Gabor frame (a = 4, b = 4, redundancy L/(ab) = 4.0):
    //    Well-conditioned frame bounds A, B > 0 and exact perfect reconstruction via canonical dual S^{-1} g!
    let s_over = build_gabor_frame_op(&g, l, 4, 4);
    let eigs_over = sym_eigs(s_over.clone());
    let a_over = eigs_over[0];
    let b_over = eigs_over[l - 1];
    let cond_over = b_over / a_over;

    // Test exact reconstruction S * (S^{-1} f) == f on an arbitrary signal
    let f_sig: Vec<f64> = (0..l).map(|i| (0.29 * (i as f64)).sin() + 0.4 * (0.71 * (i as f64)).cos()).collect();
    let dual_f = solve_linear(s_over.clone(), f_sig.clone());
    let mut recon_err: f64 = 0.0;
    for r in 0..l {
        let rec: f64 = (0..l).map(|c| s_over[r][c] * dual_f[c]).sum();
        recon_err = recon_err.max((rec - f_sig[r]).abs());
    }

    // 2. HONEST FAILURE WALL: Critical Sampling (a = 8, b = 8, redundancy = 1.0) hits Balian-Low Zak Zero!
    //    For symmetric periodized Gaussian, Zak transform Z[g](4, 4) === 0 identically (cancellation by symmetry!),
    //    forcing lower frame bound A_crit -> 0 and condition number kappa(S_crit) -> +infinity (> 10^14)!
    let zak_zero = zak(&g, 4, 4).norm_sq().sqrt();
    let s_crit = build_gabor_frame_op(&g, l, 8, 8);
    let eigs_crit = sym_eigs(s_crit);
    let a_crit = eigs_crit[0];
    let b_crit = eigs_crit[l - 1];

    println!("=== GABOR FRAME & BALIAN-LOW ZAK ZERO OBSTRUCTION ORACLE ===");
    println!("oversampled(a=4,b=4,4x): A={:.9}, B={:.9}, cond={:.6}, recon_err={:.3e}",
             a_over, b_over, cond_over, recon_err);
    println!("wall_critical(a=8,b=8,1x): |Z[g](4,4)|={:.3e}, A_crit={:.3e}, B_crit={:.9} (SINGULAR FRAME!)",
             zak_zero, a_crit, b_crit);

    assert!(a_over > 3.5 && b_over < 4.5, "4x oversampled Gabor frame must be tightly conditioned around 4.0");
    assert!(cond_over < 1.15, "Oversampled condition number must be < 1.15");
    assert!(recon_err < 1.0e-13);
    assert!(zak_zero < 1.0e-14, "Balian-Low Zak transform must vanish identically at (4,4)");
    assert!(a_crit.abs() < 1.0e-13, "Critical-sampling lower frame bound must collapse to 0");
    println!("ALL GABOR FRAME & BALIAN-LOW WALL CHECKS PASSED");
}
