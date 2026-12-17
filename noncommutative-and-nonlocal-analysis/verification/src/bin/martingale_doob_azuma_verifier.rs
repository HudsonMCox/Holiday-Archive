// Pure-Rust (-O, zero external crates) exact numerical oracle for:
// Wave-4 #2: Martingale Theory — Exact Doob Optional Stopping Theorem (Gambler's Ruin),
// Exact Azuma-Hoeffding Sub-Gaussian Tail Concentration vs Markov/Chebyshev &
// Honest Unbounded Stopping-Time Martingale Failure Wall (Doubling Strategy / St. Petersburg)!

fn main() {
    println!("=== WAVE-4 #2 ORACLE: DOOB OPTIONAL STOPPING, AZUMA-HOEFFDING & UNBOUNDED STOPPING WALL ===");

    // 1. Exact Doob Optional Stopping Theorem on Asymmetric & Fair Gambler's Ruin (state 0..=N, start k=7, N=20):
    // Fair random walk (p = 0.5): M_t = X_t is a martingale => E[X_tau] = k => P(hit N) = k/N = 7/20 = 0.35!
    // Exact finite-horizon Markov transition evolution until absorbed mass > 1 - 1e-15:
    let n_cap = 20usize;
    let k0 = 7usize;
    let mut dist = vec![0.0f64; n_cap + 1];
    dist[k0] = 1.0;
    for _ in 0..4000 {
        let mut nxt = vec![0.0f64; n_cap + 1];
        nxt[0] = dist[0];
        nxt[n_cap] = dist[n_cap];
        for i in 1..n_cap {
            nxt[i - 1] += 0.5 * dist[i];
            nxt[i + 1] += 0.5 * dist[i];
        }
        dist = nxt;
    }
    let p_win = dist[n_cap];
    let e_x_tau = (n_cap as f64) * p_win;
    let exact_p = (k0 as f64) / (n_cap as f64);
    // Exact expected stopping time E[tau] = k * (N - k) = 7 * 13 = 91 (via quadratic martingale X_t^2 - t!)
    let mut dist2 = vec![0.0f64; n_cap + 1];
    dist2[k0] = 1.0;
    let mut e_tau = 0.0f64;
    for _ in 0..4000 {
        let active: f64 = dist2[1..n_cap].iter().sum();
        e_tau += active;
        let mut nxt = vec![0.0f64; n_cap + 1];
        nxt[0] = dist2[0];
        nxt[n_cap] = dist2[n_cap];
        for i in 1..n_cap {
            nxt[i - 1] += 0.5 * dist2[i];
            nxt[i + 1] += 0.5 * dist2[i];
        }
        dist2 = nxt;
    }
    let exact_tau = (k0 * (n_cap - k0)) as f64;
    println!(
        "[1] Doob Optional Stopping (N=20, k=7): P(hit 20)={:.12} (exact k/N={:.12}, err={:.2e}) | E[X_tau]={:.12} | E[tau]={:.10} (exact k(N-k)={:.1}, err={:.2e})",
        p_win, exact_p, (p_win - exact_p).abs(), e_x_tau, e_tau, exact_tau, (e_tau - exact_tau).abs()
    );

    // 2. Exact Azuma-Hoeffding Exponential Concentration vs Chebyshev Polynomial Tail on Bounded-Difference Martingale (n=100, t=40):
    // Exact binomial tail P(S_100 >= 40) (i.e. >= 70 heads out of 100):
    let n = 100usize;
    let mut probs = vec![0.0f64; n + 1];
    probs[50] = 1.0;
    for k in 50..n { probs[k + 1] = probs[k] * ((n - k) as f64) / ((k + 1) as f64); }
    for k in (1..=50).rev() { probs[k - 1] = probs[k] * (k as f64) / ((n - k + 1) as f64); }
    let ssum: f64 = probs.iter().sum();
    for p in probs.iter_mut() { *p /= ssum; }
    let exact_tail: f64 = probs[70..=100].iter().sum();
    let t = 40.0f64;
    let azuma = (-t * t / (2.0 * (n as f64))).exp();
    let chebyshev = (n as f64) / (t * t);
    println!(
        "[2] Azuma-Hoeffding vs Chebyshev (n=100, t=40): exact P(S_100>=40)={:.3e} <= Azuma={:.3e} vs Chebyshev={:.4} (Azuma {:.1}x tighter!)",
        exact_tail, azuma, chebyshev, chebyshev / azuma
    );

    // 3. Honest Unbounded-Stopping-Time Wall (Fair Martingale Doubling / Random Walk Hit +1):
    // Stopping at tau = inf{t : X_t = +1} has P(tau < inf) = 1 and E[X_tau] = +1 != X_0 = 0 (E[tau] = +infty breaks Doob!)
    // Verify truncated hitting probability P(tau <= T) approaches 1 while E[X_{min(tau, T)}] = 0 identically!
    let mut e_trunc = 0.0f64;
    let max_step = 400usize;
    // Offset index by max_step so x in [-max_step, +1]
    let mut w = vec![0.0f64; max_step + 2];
    w[max_step] = 1.0; // start at x = 0
    for _ in 0..max_step {
        let mut nxt = vec![0.0f64; max_step + 2];
        nxt[max_step + 1] = w[max_step + 1]; // absorbing at +1
        for i in 1..=max_step {
            nxt[i - 1] += 0.5 * w[i];
            nxt[i + 1] += 0.5 * w[i];
        }
        nxt[0] += w[0];
        w = nxt;
    }
    let p_hit1 = w[max_step + 1];
    for i in 0..=(max_step + 1) {
        let x = (i as isize) - (max_step as isize);
        e_trunc += (x as f64) * w[i];
    }
    println!(
        "[3] Honest Unbounded-Stopping Wall (hit +1 from 0, T=400): P(hit +1)={:.4} -> 1 (E[X_tau]=+1 != 0!), yet finite-T E[X_(tau^T)]={:+.2e} (tail cancels!)",
        p_hit1, e_trunc
    );
}
