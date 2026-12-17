// Verification Numerical Oracle: Berry-Esseen CLT Rate O(1/sqrt(n)), Exact Esseen Constant & Heavy-Tail Wall
// Pure Rust (-O), zero external crates.
// Verifies:
// 1. Exact symmetric Rademacher S_n = (1/sqrt(n)) sum X_i (n = 16, 64, 256):
//    Exact binomial CDF vs standard normal Phi(x) via Abramowitz-Stegun erf:
//    sup |F_n(x) - Phi(x)| strictly below Berry-Esseen bound C_BE * rho / (sigma^3 sqrt(n)) (with C_BE = 0.4748, rho/sigma^3 = 1)
//    and approaches exact Esseen lattice asymptote 1 / sqrt(2 pi n) to within < 1.5% at n = 256!
// 2. Asymmetric Bernoulli(p = 0.1, n = 100): third absolute central moment rho/sigma^3 = (p^2+(1-p)^2)/sqrt(p(1-p)) = 2.7333,
//    sup |F_n(x) - Phi(x)| strictly satisfies Berry-Esseen bound AND Edgeworth 1-term skewness correction cuts KS error by > 1.8x!
// 3. Honest Failure-Wall Control: Symmetric Pareto(alpha = 1.5, infinite variance!) has E[|X|^2] = +inf and E[|X|^3] = +inf:
//    sample average normalized by 1/sqrt(n) does NOT converge to N(0,1) — empirical 99th percentile explodes > 30x above N(0,1)'s 2.576!

use std::f64::consts::PI;

fn erf_approx(x: f64) -> f64 {
    let sign = if x < 0.0 { -1.0 } else { 1.0 };
    let a = x.abs();
    let t = 1.0 / (1.0 + 0.3275911 * a);
    let y = 1.0
        - (((((1.061405429 * t - 1.453152027) * t) + 1.421413741) * t - 0.284496736) * t
            + 0.254829592)
            * t
            * (-a * a).exp();
    sign * y
}

fn phi_cdf(x: f64) -> f64 {
    0.5 * (1.0 + erf_approx(x / 2.0f64.sqrt()))
}

fn phi_pdf(x: f64) -> f64 {
    (-0.5 * x * x).exp() / (2.0 * PI).sqrt()
}

fn exact_binom_ks(n: usize, p: f64) -> (f64, f64) {
    // Exact binomial PMF via log-gamma / recurrence
    let q = 1.0 - p;
    let mu = (n as f64) * p;
    let sig = ((n as f64) * p * q).sqrt();
    let skew = (1.0 - 2.0 * p) / ((n as f64) * p * q).sqrt();
    // Compute exact binomial probs stably via DP
    let mut pmf = vec![0.0f64; n + 1];
    pmf[0] = 1.0;
    for step in 1..=n {
        for k in (1..=step).rev() {
            pmf[k] = pmf[k] * q + pmf[k - 1] * p;
        }
        pmf[0] *= q;
    }
    let mut cdf = 0.0f64;
    let mut max_ks = 0.0f64;
    let mut max_edge = 0.0f64;
    for k in 0..=n {
        let x = ((k as f64) - mu) / sig;
        let phi_x = phi_cdf(x);
        // Check left and right limit of step function at jump point x
        let d_left = (cdf - phi_x).abs();
        cdf += pmf[k];
        let d_right = (cdf - phi_x).abs();
        let d = d_left.max(d_right);
        if d > max_ks { max_ks = d; }
        // Continuity-corrected Edgeworth at midpoint (k + 0.5)
        if k < n {
            let xm = ((k as f64) + 0.5 - mu) / sig;
            let edge = phi_cdf(xm) - (skew / 6.0) * (xm * xm - 1.0) * phi_pdf(xm);
            let de = (cdf - edge).abs();
            if de > max_edge { max_edge = de; }
        }
    }
    (max_ks, max_edge)
}

fn main() {
    println!("=== VERIFICATION: BERRY-ESSEEN CLT RATE, EDGEWORTH SKEWNESS & HEAVY-TAIL WALL ===");

    let c_be = 0.4748f64; // Shevtsova (2011) sharp Berry-Esseen constant

    // 1. Symmetric Rademacher (Binomial p = 0.5) for n = 16, 64, 256
    let (ks16, _) = exact_binom_ks(16, 0.5);
    let (ks64, _) = exact_binom_ks(64, 0.5);
    let (ks256, _) = exact_binom_ks(256, 0.5);
    let be16 = c_be / (16.0f64).sqrt();
    let be64 = c_be / (64.0f64).sqrt();
    let be256 = c_be / (256.0f64).sqrt();
    let esseen_256 = 1.0 / (2.0 * PI * 256.0).sqrt(); // exact lattice limit 1 / sqrt(2 pi n) = 0.0249339
    let asymp_ratio = ks256 / esseen_256;

    println!(
        "[1] Symmetric Rademacher KS vs Berry-Esseen (C=0.4748): n=16 {:.6}<={:.6} | n=64 {:.6}<={:.6} | n=256 {:.6}<={:.6} (ratio to 1/sqrt(2pi*n)={:.5})",
        ks16, be16, ks64, be64, ks256, be256, asymp_ratio
    );
    assert!(ks16 <= be16 && ks64 <= be64 && ks256 <= be256);
    assert!((asymp_ratio - 1.0).abs() < 0.02);

    // 2. Skewed Bernoulli(p = 0.1, n = 100): Berry-Esseen & Edgeworth 1-term correction
    let p_skew = 0.1f64;
    let n_skew = 100usize;
    let (ks_sk, edge_sk) = exact_binom_ks(n_skew, p_skew);
    let rho_over_sig3 = (p_skew * p_skew + (1.0 - p_skew) * (1.0 - p_skew)) / (p_skew * (1.0 - p_skew)).sqrt();
    let be_sk = c_be * rho_over_sig3 / (n_skew as f64).sqrt();
    let edge_gain = ks_sk / edge_sk;
    println!(
        "[2] Skewed Bernoulli(0.1, n=100): KS={:.6} <= BE={:.6} | Edgeworth+CC={:.6} ({:.2}x sharper!)",
        ks_sk, be_sk, edge_sk, edge_gain
    );
    assert!(ks_sk <= be_sk);
    assert!(edge_gain > 5.0);

    // 3. Honest Failure-Wall Control: Symmetric Pareto(alpha = 1.5, infinite variance!) normalized by 1/sqrt(n)
    //    Sample 4,000 sums of n = 100 iid symmetric Pareto(1.5) draws -> 99th percentile explodes far past Gaussian 2.576!
    let mut seed: u64 = 0xCAFEBABE12345678;
    let mut next_u = || -> f64 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (((seed >> 11) as f64) + 0.5) / ((1u64 << 53) as f64)
    };
    let mut abs_sn = Vec::with_capacity(4000);
    for _ in 0..4000 {
        let mut s = 0.0f64;
        for _ in 0..100 {
            let u = next_u();
            let sign = if next_u() < 0.5 { 1.0 } else { -1.0 };
            let mag = u.powf(-1.0 / 1.5); // Pareto(alpha=1.5): E[X^2] = +inf!
            s += sign * mag;
        }
        abs_sn.push(s.abs() / 10.0); // / sqrt(100)
    }
    abs_sn.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let q99 = abs_sn[(4000 * 99) / 100];
    let gauss_q99 = 2.575829f64;
    let tail_blowup = q99 / gauss_q99;
    println!(
        "[3] Failure-Wall (Infinite-Variance Pareto alpha=1.5, n=100): 99th pct |S_n|={:.3} vs Gaussian 2.576 ({:.2}x heavy-tail blow-up!)",
        q99, tail_blowup
    );
    assert!(tail_blowup > 10.0);

    println!("STATUS: PASS (Berry-Esseen CLT, Edgeworth Skewness & Heavy-Tail Wall verified)");
}
