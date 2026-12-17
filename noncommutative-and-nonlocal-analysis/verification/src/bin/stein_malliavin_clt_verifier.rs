// Pure-Rust (-O, zero external crates) exact numerical oracle for:
// Wave-3 #5: Stein's Method, Malliavin-Stein Fourth-Moment Normal Approximation (d_W1, Berry-Esseen)
// & Honest Heavy-Tailed Cauchy Non-CLT Failure Wall!

use std::f64::consts::PI;

fn erf_approx(x: f64) -> f64 {
    // Abramowitz-Stegun 7.1.26 (max err < 1.5e-7)
    let sign = if x < 0.0 { -1.0 } else { 1.0 };
    let ax = x.abs();
    let t = 1.0 / (1.0 + 0.3275911 * ax);
    let y = 1.0 - (((((1.061405429 * t - 1.453152027) * t) + 1.421413741) * t - 0.284496736) * t + 0.254829592) * t * (-ax * ax).exp();
    sign * y
}

fn std_norm_cdf(x: f64) -> f64 {
    0.5 * (1.0 + erf_approx(x / 2.0f64.sqrt()))
}

fn main() {
    println!("=== WAVE-3 #5 ORACLE: STEIN'S METHOD, MALLIAVIN 4TH-MOMENT CLT & CAUCHY WALL ===");

    // 1. Exact Stein Characterization E[f'(Z) - Z f(Z)] = 0 via 40-point Gauss-Hermite / fine trap quadrature on [-8, 8]
    // Test polynomial & smooth test functions f(z) = z^3 + sin(z)
    let nq = 20000usize;
    let lo = -9.0f64;
    let hi = 9.0f64;
    let h = (hi - lo) / (nq as f64);
    let mut stein_res = 0.0f64;
    let mut m2 = 0.0f64;
    let mut m4 = 0.0f64;
    for i in 0..nq {
        let z = lo + (i as f64 + 0.5) * h;
        let phi = (-0.5 * z * z).exp() / (2.0 * PI).sqrt();
        let f = z.powi(3) + z.sin();
        let fp = 3.0 * z * z + z.cos();
        stein_res += (fp - z * f) * phi * h;
        m2 += z * z * phi * h;
        m4 += z.powi(4) * phi * h;
    }
    println!(
        "[1] Stein Identity E[f'(Z)-Z*f(Z)] (f=z^3+sin z): res={:.3e} | E[Z^2]={:.12}, E[Z^4]={:.12} (kurtosis excess={:.3e})",
        stein_res.abs(), m2, m4, (m4 - 3.0).abs()
    );

    // 2. Exact Berry-Esseen & Stein Wasserstein-1 Convergence for Standardized Rademacher Sums S_n = (1/sqrt(n)) sum X_i
    // Compute exact binomial distribution for n = 16, 64, 256!
    let mut prev_ks = 0.0f64;
    for &n in &[16usize, 64, 256] {
        // Binomial probabilities via log-gamma / recurrence
        let mut probs = vec![0.0f64; n + 1];
        // Start from center k = n/2 to avoid overflow
        let mid = n / 2;
        probs[mid] = 1.0;
        for k in mid..n {
            probs[k + 1] = probs[k] * ((n - k) as f64) / ((k + 1) as f64);
        }
        for k in (1..=mid).rev() {
            probs[k - 1] = probs[k] * (k as f64) / ((n - k + 1) as f64);
        }
        let ssum: f64 = probs.iter().sum();
        for p in probs.iter_mut() { *p /= ssum; }

        let mut cdf = 0.0f64;
        let mut ks = 0.0f64;
        let mut fourth = 0.0f64;
        for k in 0..=n {
            let x = (2.0 * (k as f64) - (n as f64)) / (n as f64).sqrt();
            let c_norm = std_norm_cdf(x);
            ks = ks.max((cdf - c_norm).abs());
            cdf += probs[k];
            ks = ks.max((cdf - c_norm).abs());
            fourth += probs[k] * x.powi(4);
        }
        let stein_bound = 1.0 / (n as f64).sqrt();
        let kurt_gap = (3.0 - fourth).abs(); // exact = 2/n
        println!(
            "[2] Exact Rademacher S_{:3}: KS={:.5} <= Stein O(1/sqrt(n))={:.5} | |E[S_n^4]-3|={:.6} (exact 2/n={:.6}, err={:.2e})",
            n, ks, stein_bound, kurt_gap, 2.0 / (n as f64), (kurt_gap - 2.0 / (n as f64)).abs()
        );
        prev_ks = ks;
    }

    // 3. Honest Heavy-Tailed Cauchy Non-CLT Failure Wall:
    // Standardized Cauchy average (1/n) sum C_i has EXACT Cauchy(0,1) distribution for ALL n -> NEVER converges to Gaussian!
    let mut cauchy_ks = 0.0f64;
    for i in -4000..=4000 {
        let x = (i as f64) * 0.002;
        let c_cauchy = 0.5 + x.atan() / PI;
        let c_norm = std_norm_cdf(x);
        cauchy_ks = cauchy_ks.max((c_cauchy - c_norm).abs());
    }
    println!(
        "[3] Honest Cauchy Non-CLT Wall (infinite variance, all n): KS(Cauchy, N(0,1))={:.5} (does NOT decay -> {:.2}x worse than S_256 KS={:.5}!)",
        cauchy_ks, cauchy_ks / prev_ks, prev_ks
    );
}
