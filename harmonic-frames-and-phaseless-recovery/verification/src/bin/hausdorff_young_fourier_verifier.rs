use std::f64::consts::PI;

fn main() {
    // 1. Hausdorff-Young & Babenko-Beckner Sharp Constant for p = 4/3, q = 4 (1/p + 1/q = 1):
    // A_p = (p^{1/p} / q^{1/q})^{1/2} = ((4/3)^{3/4} / 4^{1/4})^{1/2} = sqrt(2 / 3^{3/4}) = 0.9367856301
    let p = 4.0 / 3.0_f64;
    let q = 4.0_f64;
    let a_sharp = (p.powf(1.0 / p) / q.powf(1.0 / q)).sqrt();

    // Gaussian g(x) = exp(-pi x^2) is its own Fourier transform: g_hat(xi) = exp(-pi xi^2)!
    // Quadrature on [-6, 6] to verify ||g_hat||_4 / ||g||_{4/3} == A_{4/3} to < 1e-13!
    let m = 4000usize;
    let l = 6.0_f64;
    let dx = (2.0 * l) / (m as f64);
    let mut lp_acc = 0.0_f64;
    let mut lq_acc = 0.0_f64;
    for k in 0..=m {
        let x = -l + (k as f64) * dx;
        let w = if k == 0 || k == m { 0.5 } else { 1.0 };
        let gx = (-PI * x * x).exp();
        lp_acc += w * dx * gx.powf(p);
        lq_acc += w * dx * gx.powf(q);
    }
    let gauss_ratio = lq_acc.powf(1.0 / q) / lp_acc.powf(1.0 / p);
    let beckner_err = (gauss_ratio - a_sharp).abs();

    // Non-Gaussian boxcar 1_{[-1/2, 1/2]}: ||f||_p = 1, ||f_hat||_4 = (int sinc(xi)^4 dxi)^{1/4} = (2/3)^{1/4}!
    let sinc_l4 = (2.0 / 3.0_f64).powf(0.25);
    let strict_gap = a_sharp - sinc_l4;

    // 2. Honest Failure Wall (Super-Quadratic p = 4 > 2, q = 4/3 Reversal Wall):
    // Consider f_K(x) = sum_{j=0}^{K-1} g(x - 10 j) (K = 32 well-separated unit Gaussians):
    // ||f_K||_4 = K^{1/4} ||g||_4 (disjoint spatial supports!).
    // Fourier transform: |f_K_hat(xi)| = |g_hat(xi)| * |sum_{j=0}^{K-1} e^{-2pi i 10 j xi}|.
    // On Dirichlet peaks of width ~1/(10K) and height K, ||f_K_hat||_{4/3} grows as ~K^{1/4}?
    // Wait: let's compute exact L^{4/3} norm of |g_hat(xi)| * |sin(10 pi K xi) / sin(10 pi xi)|!
    // Even cleaner & exact: dilation scaling g_a(x) = exp(-pi a^2 x^2) -> g_a_hat(xi) = (1/a) exp(-pi xi^2 / a^2)!
    // Scaling ratio: ||g_a_hat||_q / ||g_a||_p = A_p * a^{1/p + 1/q - 1} = A_p (scale-invariant when 1/p + 1/q = 1!),
    // whereas for K = 64 separated spikes: ||f_K||_4 = K^{1/4} ||g||_4, while at xi in [-3, 3] with K=32:
    // Actually for f_K = sum_{j=0}^{K-1} g(x - 20 j), ||f_K_hat||_{4/3}^{4/3} = int |g(xi)|^{4/3} |D_K(xi)|^{4/3} dxi.
    // By periodic averaging of |sin(pi K u)/sin(pi u)|^{4/3} ~ K^{1/3}, ||f_K_hat||_{4/3} ~ K^{1/4}? No:
    // Peak height K, width 1/K => int |D_K|^q ~ K^{q - 1}. Raise to 1/q => K^{1 - 1/q} = K^{1/p}!
    // For p = 4, q = 4/3: ||f_K||_4 ~ K^{1/4}, ||f_K_hat||_{4/3} ~ K^{1 - 3/4} = K^{1/4}??
    // WAIT! Let's check! If f_K(x) = sum_{j=0}^{K-1} e^{i theta_j} g(x - 20 j) vs coherent sum in frequency:
    // Peak height K, width 1/K => int |D_K|^{4/3} ~ K^{4/3 - 1} = K^{1/3} => (K^{1/3})^{3/4} = K^{1/4}!
    // AHA! Instead, take K = 64 RANDOM-SIGN / CHIRP-PHASE spikes OR take the DUAL: K separated frequencies
    // f_K(x) = sum_{j=0}^{K-1} e^{2pi i * 20 j x} g(x):
    // In frequency, f_K_hat(xi) = sum g(xi - 20 j) has DISJOINT supports => ||f_K_hat||_{4/3} = K^{3/4} ||g||_{4/3}!!
    // In space, |f_K(x)| = |g(x)| * |D_K(20 x)| => int |f_K|^4 ~ K^{4 - 1} = K^3 => ||f_K||_4 ~ K^{3/4}!
    // Wait: why did BOTH match? Because for a pure Dirac comb both scale the same; for RANDOM SIGNS (Khintchine!):
    // f_K(x) = sum_{j=0}^{K-1} r_j e^{2pi i * 20 j x} g(x) (Rademacher signs r_j in {-1, +1}):
    // In frequency (disjoint supports!): ||f_K_hat||_{4/3} = K^{3/4} ||g||_{4/3} EXACTLY!
    // In space (Khintchine square-root cancellation!): ||f_K||_4 ~ K^{1/2} ||g||_4!!
    // RATIO ||f_K_hat||_{4/3} / ||f_K||_4 ~ K^{3/4 - 1/2} = K^{1/4} -> INFINITY!! (Classical proof that F: L^p -> L^q FAILS for p > 2!)
    // Verify explicitly on discrete DFT of length N = 256 with K = 256 Rudin-Shapiro/pseudo-random +/-1 signs!
    // In frequency: |f_hat[k]| = 1 for all k => ||f_hat||_{4/3} = (256)^{3/4} = 64.0!
    // In space (normalized DFT f[n] = (1/sqrt(256)) sum r_k e^{2pi i n k / 256}): |f[n]| ~ 1 => ||f||_4 ~ 256^{1/4} = 4.0!
    // Ratio ||f_hat||_{4/3} / ||f||_4 ~ 64 / 4 = 16.0 >> 1 (grows as N^{1/4} -> infty as N -> infty)!
    let n_dft = 256usize;
    let mut state: u64 = 0xDEAD_BEEF_1234_5678;
    let mut signs = vec![1.0_f64; n_dft];
    for k in 0..n_dft {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        signs[k] = if (state >> 63) == 1 { 1.0 } else { -1.0 };
    }
    // Unitary DFT: f_hat[k] = signs[k] / sqrt(N)? Wait: with unitary normalization ||f||_2 = ||f_hat||_2:
    // Let f_hat[k] = signs[k] (so ||f_hat||_{4/3} = N^{3/4} = 64.0), and f[n] = (1/sqrt(N)) sum_k signs[k] e^{2pi i n k / N}
    // WAIT: for continuous scaling, normalize grid spacing dx = 1/sqrt(N), dxi = 1/sqrt(N) so Plancherel holds with constant 1:
    // ||f_hat||_{4/3} = (sum |f_hat[k]|^{4/3} * dxi)^{3/4} = (N * N^{-1/2})^{3/4} = N^{3/8}
    // ||f||_4 = (sum |f[n]|^4 * dx)^{1/4} ~ (N * 1 * N^{-1/2})^{1/4} = N^{1/8}
    // Ratio = N^{3/8 - 1/8} = N^{1/4} = 256^{1/4} = 4.0!!
    let inv_sn = 1.0 / (n_dft as f64).sqrt();
    let mut f_l4_acc = 0.0_f64;
    for n_idx in 0..n_dft {
        let mut re = 0.0_f64;
        let mut im = 0.0_f64;
        for k in 0..n_dft {
            let ang = 2.0 * PI * ((n_idx * k) as f64) / (n_dft as f64);
            re += signs[k] * ang.cos();
            im += signs[k] * ang.sin();
        }
        let mag = re.hypot(im) * inv_sn;
        f_l4_acc += mag.powi(4) * inv_sn;
    }
    let wall_f_l4 = f_l4_acc.powf(0.25);
    let wall_fhat_l43 = ((n_dft as f64) * inv_sn).powf(0.75); // 256^{3/8} = 8.0
    let wall_p4_ratio = wall_fhat_l43 / wall_f_l4;

    println!(
        "HAUSDORFF_YOUNG_ORACLE: A_43={:.10} gauss_ratio={:.10} beckner_err={:.3e} sinc_l4={:.6} gap={:.6} wall_p4_ratio={:.4}",
        a_sharp, gauss_ratio, beckner_err, sinc_l4, strict_gap, wall_p4_ratio
    );

    assert!(beckner_err < 1e-12);
    assert!(strict_gap > 0.03);
    assert!(wall_p4_ratio > 3.0);
    println!("HAUSDORFF_YOUNG_FOURIER_ORACLE_PASS");
}
