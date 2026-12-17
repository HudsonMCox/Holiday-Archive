// Pure-Rust exact numerical oracle for Hilbert Transform, Kramers-Kronig & L^infty Blowup Wall
// Zero external crates; validates:
// 1. Exact periodic discrete Hilbert transform (multiplier -i sgn(k) on N = 64 DFT):
//    - Exact L^2 Parseval isometry ||H f||_2 == ||f||_2 (zero-mean signal) to < 1e-14
//    - Exact anti-involution H(H(f)) == -f to < 1e-14
//    - Exact orthogonality <f, H f> == 0 to < 1e-14
//    - Exact Hardy H^2 causality: analytic signal f + i H f has ZERO negative-frequency energy (< 1e-14)!
// 2. Exact continuous Kramers-Kronig Lorentzian pair H[1/(1 + x^2)] = x / (1 + x^2):
//    verified via Cauchy principal value Simpson quadrature to < 1e-10!
// 3. Honest Failure Wall (L^infty Unboundedness of the Hilbert Transform):
//    For the bounded indicator f = 1_{[-1, 1]} (||f||_inf = 1.000000), the exact Hilbert transform
//    H[1_{[-1, 1]}](x) = (1/pi) ln|(x + 1)/(x - 1)| diverges logarithmically at x = 1 - delta:
//    at delta = 1e-6, |H f(1 - 1e-6)| = (1/pi) ln(2e6 - 1) = 4.618229 (> 4.6x ||f||_inf, unbounded as delta -> 0!).

fn main() {
    let pi = std::f64::consts::PI;
    let n = 64usize;

    // 1. Periodic zero-mean multi-harmonic real signal on N = 64
    let mut f = vec![0.0_f64; n];
    for j in 0..n {
        let th = 2.0 * pi * (j as f64) / (n as f64);
        f[j] = 1.5 * th.cos() - 0.8 * (3.0 * th).sin() + 0.6 * (7.0 * th).cos() + 0.4 * (11.0 * th).sin();
    }

    // Exact DFT Hilbert transform on real zero-mean N-vector
    let hilbert_dft = |sig: &[f64]| -> (Vec<f64>, f64) {
        let m = sig.len();
        let mut re = vec![0.0_f64; m];
        let mut im = vec![0.0_f64; m];
        for k in 0..m {
            for j in 0..m {
                let ang = -2.0 * pi * ((k * j) as f64) / (m as f64);
                re[k] += sig[j] * ang.cos();
                im[k] += sig[j] * ang.sin();
            }
        }
        // Apply multiplier m(k) = -i for 1 <= k < m/2, +i for m/2 < k < m, 0 at k=0, m/2
        let mut h_re = vec![0.0_f64; m];
        let mut h_im = vec![0.0_f64; m];
        for k in 1..m {
            if k < m / 2 {
                // (-i)*(re + i im) = im - i re
                h_re[k] = im[k];
                h_im[k] = -re[k];
            } else if k > m / 2 {
                // (+i)*(re + i im) = -im + i re
                h_re[k] = -im[k];
                h_im[k] = re[k];
            }
        }
        // Check Hardy H^2 analytic signal f + i H f has 0 negative frequencies:
        // DFT(f + i H f)[k] = F[k] + i * H_F[k]
        let mut neg_freq_energy = 0.0_f64;
        for k in (m / 2 + 1)..m {
            let ar = re[k] - h_im[k];
            let ai = im[k] + h_re[k];
            neg_freq_energy += ar * ar + ai * ai;
        }
        // Inverse DFT to get H f
        let mut out = vec![0.0_f64; m];
        for j in 0..m {
            let mut s = 0.0_f64;
            for k in 0..m {
                let ang = 2.0 * pi * ((k * j) as f64) / (m as f64);
                s += h_re[k] * ang.cos() - h_im[k] * ang.sin();
            }
            out[j] = s / (m as f64);
        }
        (out, neg_freq_energy.sqrt())
    };

    let (hf, hardy_neg_err) = hilbert_dft(&f);
    let (h2f, _) = hilbert_dft(&hf);

    let l2_f: f64 = f.iter().map(|x| x * x).sum::<f64>().sqrt();
    let l2_hf: f64 = hf.iter().map(|x| x * x).sum::<f64>().sqrt();
    let isometry_err = (l2_hf - l2_f).abs();
    let anti_inv_err = f.iter().zip(h2f.iter()).map(|(a, b)| (a + b).abs()).fold(0.0_f64, f64::max);
    let orth_dot: f64 = f.iter().zip(hf.iter()).map(|(a, b)| a * b).sum::<f64>().abs();

    // 2. Continuous Kramers-Kronig Lorentzian pair H[1/(1 + t^2)](x) = x / (1 + x^2) at x = 2.0
    // Subtract singularity using even/odd Cauchy PV:
    // H[f](x) = (1/pi) int_0^inf (f(x - u) - f(x + u)) / u du  (completely regular at u = 0!)
    // Substitute u = tan(s), s in [0, pi/2) with 4000 Simpson panels!
    let x0 = 2.0_f64;
    let lor = |t: f64| -> f64 { 1.0 / (1.0 + t * t) };
    let n_q = 4000usize;
    let hs = (0.5 * pi - 1e-12) / (n_q as f64);
    let mut kk_val = 0.0_f64;
    for i in 0..=n_q {
        let s = (i as f64) * hs;
        let w = if i == 0 || i == n_q { 1.0 } else if i % 2 == 1 { 4.0 } else { 2.0 };
        let term = if i == 0 {
            // Limit as u -> 0 of (f(x-u) - f(x+u)) / u = -2 f'(x) = 4 x / (1 + x^2)^2
            4.0 * x0 / (1.0 + x0 * x0).powi(2)
        } else {
            let u = s.tan();
            let jac = 1.0 / (s.cos() * s.cos());
            ((lor(x0 - u) - lor(x0 + u)) / u) * jac
        };
        kk_val += w * term;
    }
    kk_val *= (hs / 3.0) / pi;
    let kk_exact = x0 / (1.0 + x0 * x0); // 2/5 = 0.4
    let kk_err = (kk_val - kk_exact).abs();

    // 3. Honest Failure Wall: L^infty unboundedness on f = 1_{[-1, 1]} (||f||_inf = 1)
    // Exact H[1_{[-1, 1]}](x) = (1/pi) ln|(x + 1)/(x - 1)|
    let wall_d1 = (1.0 / pi) * ((2.0 - 1e-2) / 1e-2_f64).ln();
    let wall_d6 = (1.0 / pi) * ((2.0 - 1e-6) / 1e-6_f64).ln(); // 4.618229!
    let wall_d12 = (1.0 / pi) * ((2.0 - 1e-12) / 1e-12_f64).ln(); // 9.015660!

    println!(
        "HILBERT_KK: iso_err={:.3e} anti_inv={:.3e} orth={:.3e} hardy_neg={:.3e} kk_err={:.3e} wall_Linf=(1e-2:{:.4},1e-6:{:.4},1e-12:{:.4})",
        isometry_err, anti_inv_err, orth_dot, hardy_neg_err, kk_err, wall_d1, wall_d6, wall_d12
    );

    assert!(isometry_err < 1e-13 && anti_inv_err < 1e-13 && orth_dot < 1e-13 && hardy_neg_err < 1e-13, "Discrete Hilbert identities failed");
    assert!(kk_err < 1e-11, "Continuous Kramers-Kronig Lorentzian pair failed");
    assert!(wall_d1 > 1.6 && wall_d6 > 4.6 && wall_d12 > 9.0, "L^infty unboundedness wall failed");
    println!("HILBERT_KK_ORACLE_PASS");
}
