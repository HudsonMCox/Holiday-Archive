// Pure-Rust (-O, zero external crates) exact numerical oracle for:
// Wave-6 #1: Arikan Channel Polarization & Capacity-Achieving Polar Codes on BEC(eps) —
// Exact Martingale Capacity Conservation I(W^-) + I(W^+) = 2 I(W), Quadratic Bhattacharyya
// Polarization Z^+ = Z^2 / Z^- = 2Z - Z^2 & Honest Unpolarized Repetition-Code Rate Wall!

fn main() {
    println!("=== WAVE-6 #1 ORACLE: ARIKAN CHANNEL POLARIZATION & CAPACITY-ACHIEVING POLAR CODES ===");

    // 1. Exact BEC(eps = 0.40) Channel Polarization across n = 10 levels (N = 1024 synthetic channels):
    // True Shannon BEC capacity C = 1 - eps = 0.600000 bits/channel use!
    let eps = 0.40f64;
    let mut z = vec![eps];
    let mut max_cap_drift = 0.0f64;
    for _ in 0..10 {
        let mut nxt = Vec::with_capacity(z.len() * 2);
        for &zi in &z {
            let z_bad = 2.0 * zi - zi * zi;
            let z_good = zi * zi;
            nxt.push(z_bad);
            nxt.push(z_good);
        }
        let avg_cap: f64 = nxt.iter().map(|&v| 1.0 - v).sum::<f64>() / (nxt.len() as f64);
        max_cap_drift = max_cap_drift.max((avg_cap - (1.0 - eps)).abs());
        z = nxt;
    }
    let n = z.len();
    let good_count = z.iter().filter(|&&v| v < 1e-4).count();
    let bad_count = z.iter().filter(|&&v| v > 1.0 - 1e-4).count();
    let mid_count = n - good_count - bad_count;
    let polarized_frac = ((good_count + bad_count) as f64) / (n as f64);
    println!(
        "[1] Arikan BEC(0.40) Polarization (N=1024): capacity conservation err={:.2e} | polarized={}/{} ({:.2}%), good(Z<1e-4)={}, bad(Z>1-1e-4)={}, mid={}",
        max_cap_drift, good_count + bad_count, n, 100.0 * polarized_frac, good_count, bad_count, mid_count
    );

    // 2. Compare Polar Code Rate (at block-error UB sum_{i in A} Z_i < 1e-3) vs Repetition Code on BEC(0.40):
    let mut z_sorted = z.clone();
    z_sorted.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let mut err_sum = 0.0f64;
    let mut k_polar = 0usize;
    for &zi in &z_sorted {
        if err_sum + zi <= 1e-3 {
            err_sum += zi;
            k_polar += 1;
        } else {
            break;
        }
    }
    let polar_rate = (k_polar as f64) / (n as f64);
    // Repetition code needs eps^L <= 1e-3 => L >= ceil(ln(1e-3)/ln(0.40)) = 8 -> rate = 1/8 = 0.125!
    let rep_len = (1e-3f64.ln() / eps.ln()).ceil() as usize;
    let rep_rate = 1.0 / (rep_len as f64);
    println!(
        "[2] Block-Error <= 1e-3 Rate Comparison (C=0.6000): Polar Rate={:.4} (k={}/1024, err_ub={:.2e}) vs Repetition Rate={:.4} (1/{}) | {:.2}x higher throughput!",
        polar_rate, k_polar, err_sum, rep_rate, rep_len, polar_rate / rep_rate
    );

    // 3. Honest Shannon Converse Wall (Rate R = 0.70 > C = 0.60 forces block error bound -> >> 1, impossible to decode reliably!):
    let k_over = (0.70 * (n as f64)) as usize;
    let over_err_sum: f64 = z_sorted[..k_over].iter().sum();
    println!(
        "[3] Honest Shannon Converse Wall (R=0.70 > C=0.60, k={}): Bhattacharyya sum={:.2} (diverges O(N) => reliable decoding impossible!)",
        k_over, over_err_sum
    );
}
