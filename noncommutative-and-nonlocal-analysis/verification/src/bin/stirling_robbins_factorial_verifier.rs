// Pure-Rust Numerical Oracle: Stirling's Asymptotic Formula, Exact Robbins Double-Sided Bounds & Naive Approximation Wall
// Zero external crates.

fn main() {
    println!("=== WAVE-9 #6 ORACLE: STIRLING ASYMPTOTIC FORMULA, ROBBINS BOUNDS & EXPONENTIAL WALL ===");
    let pi = std::f64::consts::PI;

    // 1. Exact Robbins Double-Sided Stirling Inequality across n = 1..=100 (in log-space for exact precision up to 100!):
    // sqrt(2 pi n) (n/e)^n exp(1/(12 n + 1)) < n! < sqrt(2 pi n) (n/e)^n exp(1/(12 n))
    let mut robbins_viol = 0usize;
    let mut log_fact = 0.0f64;
    let mut max_rel_err_stirling_100 = 0.0f64;
    let mut robbins_width_100 = 0.0f64;
    for n in 1..=100usize {
        let nf = n as f64;
        log_fact += nf.ln();
        let log_stirling = 0.5 * (2.0 * pi * nf).ln() + nf * nf.ln() - nf;
        let log_lo = log_stirling + 1.0 / (12.0 * nf + 1.0);
        let log_hi = log_stirling + 1.0 / (12.0 * nf);
        if !(log_lo < log_fact && log_fact < log_hi) {
            robbins_viol += 1;
        }
        if n == 100 {
            max_rel_err_stirling_100 = (log_fact - log_stirling).exp() - 1.0;
            robbins_width_100 = (log_hi - log_lo).exp() - 1.0;
        }
    }
    println!(
        "[1] Exact Robbins Double-Sided Bounds (n=1..100): violations={}/100 | at n=100: Stirling rel_err={:.3e} (1/1200=8.333e-4), Robbins bracket width={:.3e}!",
        robbins_viol, max_rel_err_stirling_100, robbins_width_100
    );

    // 2. Stirling Series 2-Term Correction exp(1/(12n) - 1/(360 n^3)) at n = 20 (20! = 2,432,902,008,176,640,000 exact in u64!)
    let fact20: f64 = 2_432_902_008_176_640_000.0;
    let nf20 = 20.0f64;
    let s0 = (2.0 * pi * nf20).sqrt() * (nf20 / std::f64::consts::E).powf(nf20);
    let s1 = s0 * (1.0 / (12.0 * nf20)).exp();
    let s2 = s0 * (1.0 / (12.0 * nf20) - 1.0 / (360.0 * nf20.powi(3))).exp();
    let e0 = (s0 - fact20).abs() / fact20;
    let e1 = (s1 - fact20).abs() / fact20;
    let e2 = (s2 - fact20).abs() / fact20;
    println!(
        "[2] Asymptotic Improvement at 20!: plain Stirling err={:.3e} -> 1-term err={:.3e} -> 2-term err={:.3e} ({:.0}x sharper!)",
        e0, e1, e2, e0 / e2
    );

    // 3. Honest Dropping-sqrt(2 pi n) Wall:
    // Naive entropy approximation n! ~ (n/e)^n misses the sqrt(2 pi n) prefactor by factor 25.07x at n=100!
    let log_naive_100 = 100.0 * 100.0f64.ln() - 100.0;
    let miss_factor_100 = (log_fact - log_naive_100).exp();
    println!(
        "[3] Honest Naive (n/e)^n Wall (n=100): dropping sqrt(2 pi n) underpredicts 100! by {:.4}x (vs exact sqrt(200 pi)={:.4}!)",
        miss_factor_100, (200.0 * pi).sqrt()
    );
}
