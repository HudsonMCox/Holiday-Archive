// Round 10 Blind Exact Pure-Rust Oracle:
// Min-Plus Dioids & Deterministic Network Calculus — Exact Inf-Convolution Service Concatenation,
// Pay-Bursts-Only-Once (PBOO) Theorem vs Naive Per-Hop Summation, Adversarial Tandem-Queue Simulation,
// Exact Min-Plus Deconvolution Backlog/Burstiness, and Overloaded Instability Control.
// Compile: rustc -O verification/src/bin/minplus_netcalc_oracle.rs -o verification/src/bin/minplus_netcalc_oracle

use std::env;

#[derive(Clone, Copy, Debug)]
struct RateLatencyHop {
    rate: f64,    // MB/ms
    latency: f64, // ms
}

impl RateLatencyHop {
    #[inline]
    fn eval(&self, t: f64) -> f64 {
        let d = t - self.latency;
        if d > 0.0 { self.rate * d } else { 0.0 }
    }
}

/// Exact discrete min-plus inf-convolution: (f otimes g)[n] = min_{0 <= k <= n} (f[k] + g[n - k]).
fn minplus_inf_conv(f: &[f64], g: &[f64]) -> Vec<f64> {
    let n = f.len().min(g.len());
    let mut out = vec![0.0f64; n];
    for t in 0..n {
        let mut best = f64::INFINITY;
        for s in 0..=t {
            let v = f[s] + g[t - s];
            if v < best {
                best = v;
            }
        }
        out[t] = best;
    }
    out
}

/// Exact discrete min-plus deconvolution: (f oslash g)[t] = max_{0 <= u < n - t} (f[t + u] - g[u]).
fn minplus_deconv(f: &[f64], g: &[f64]) -> Vec<f64> {
    let n = f.len().min(g.len());
    let mut out = vec![0.0f64; n];
    for t in 0..n {
        let mut best = f64::NEG_INFINITY;
        for u in 0..(n - t) {
            let v = f[t + u] - g[u];
            if v > best {
                best = v;
            }
        }
        out[t] = best.max(0.0);
    }
    out
}

/// Exact analytical PBOO concatenation of H rate-latency servers:
/// beta_e2e = beta_{min_i R_i, sum_i T_i}.
fn concat_rate_latency_pboo(hops: &[RateLatencyHop]) -> RateLatencyHop {
    let mut r_min = f64::INFINITY;
    let mut t_sum = 0.0;
    for h in hops {
        if h.rate < r_min {
            r_min = h.rate;
        }
        t_sum += h.latency;
    }
    RateLatencyHop { rate: r_min, latency: t_sum }
}

/// Exact PBOO worst-case delay, backlog, and output burstiness for token-bucket arrival alpha(t) = r*t + sigma.
fn pboo_bounds(hops: &[RateLatencyHop], r: f64, sigma: f64) -> Option<(f64, f64, f64)> {
    let e2e = concat_rate_latency_pboo(hops);
    if r > e2e.rate {
        return None; // Unstable! Backlog diverges to +inf!
    }
    let delay = e2e.latency + sigma / e2e.rate;
    let backlog = sigma + r * e2e.latency;
    let out_burst = sigma + r * e2e.latency;
    Some((delay, backlog, out_burst))
}

/// Naive sum-of-per-hop worst-case delay (both fixed-burst sum and propagated-burst sum).
fn naive_per_hop_bounds(hops: &[RateLatencyHop], r: f64, sigma: f64) -> (f64, f64) {
    let mut sum_fixed = 0.0;
    let mut sum_prop = 0.0;
    let mut cur_sigma = sigma;
    for h in hops {
        sum_fixed += h.latency + sigma / h.rate;
        sum_prop += h.latency + cur_sigma / h.rate;
        cur_sigma += r * h.latency;
    }
    (sum_fixed, sum_prop)
}

/// Exact discrete-time adversarial tandem-queue simulator under greedy burst arrival A(t) = sigma + r*t
/// (t > 0, A(0) = 0). Each hop enforces exact worst-case rate-latency departure D_i(t) = (D_{i-1} otimes beta_i)(t).
/// Returns (max_horizontal_delay, max_vertical_backlog).
fn simulate_adversarial_tandem(hops: &[RateLatencyHop], r: f64, sigma: f64, dt: f64, steps: usize) -> (f64, f64) {
    let n = steps + 1;
    let mut arrival = vec![0.0f64; n];
    for k in 1..n {
        arrival[k] = sigma + r * (k as f64 * dt);
    }
    let mut cur = arrival.clone();
    for h in hops {
        let mut beta = vec![0.0f64; n];
        for k in 0..n {
            beta[k] = h.eval(k as f64 * dt);
        }
        cur = minplus_inf_conv(&cur, &beta);
    }
    // Exact horizontal deviation h(A, D) = sup_{t >= 0} inf { d >= 0 : A(t) <= D(t + d) }
    let mut max_delay = 0.0f64;
    let mut max_backlog = 0.0f64;
    for k in 1..(n / 2) {
        let bl = (arrival[k] - cur[k]).max(0.0);
        if bl > max_backlog {
            max_backlog = bl;
        }
        let target = arrival[k];
        let mut j = k;
        while j + 1 < n && cur[j] < target - 1e-12 {
            j += 1;
        }
        if cur[j] >= target - 1e-12 {
            // Linear interpolation for sub-step accuracy
            let d = if j > k && cur[j] > cur[j - 1] + 1e-15 {
                let frac = (target - cur[j - 1]) / (cur[j] - cur[j - 1]);
                ((j - 1 - k) as f64 + frac.clamp(0.0, 1.0)) * dt
            } else {
                (j - k) as f64 * dt
            };
            if d > max_delay {
                max_delay = d;
            }
        }
    }
    (max_delay, max_backlog)
}

fn run_audit() {
    let dt = 0.05; // 50 microseconds
    let steps = 400usize; // 20.0 ms horizon
    let n = steps + 1;

    // 5-Fabric Apple Silicon Real-Time Pipeline (120 FPS deadline = 8.333 ms):
    // NVMe DMA -> CPU Prep -> ANE NPU -> Metal GPU -> Display Compositor
    let hops5 = vec![
        RateLatencyHop { rate: 1.25, latency: 0.35 },
        RateLatencyHop { rate: 1.10, latency: 0.30 },
        RateLatencyHop { rate: 0.95, latency: 0.45 },
        RateLatencyHop { rate: 0.85, latency: 0.55 }, // Bottleneck GPU stage
        RateLatencyHop { rate: 1.35, latency: 0.25 },
    ];
    let r = 0.45;
    let sigma = 3.0;

    // 1. Verify exact discrete min-plus inf-convolution equals closed-form beta_{R_min, sum T_i}
    let mut conv_beta = vec![0.0f64; n];
    for k in 0..n {
        conv_beta[k] = hops5[0].eval(k as f64 * dt);
    }
    for h in hops5.iter().skip(1) {
        let mut bh = vec![0.0f64; n];
        for k in 0..n {
            bh[k] = h.eval(k as f64 * dt);
        }
        conv_beta = minplus_inf_conv(&conv_beta, &bh);
    }
    let e2e = concat_rate_latency_pboo(&hops5);
    let mut inf_conv_max_err = 0.0f64;
    for k in 0..n {
        let exact = e2e.eval(k as f64 * dt);
        inf_conv_max_err = inf_conv_max_err.max((conv_beta[k] - exact).abs());
    }

    // 2. Verify exact min-plus deconvolution output burstiness (alpha oslash beta_e2e)
    let mut alpha_grid = vec![0.0f64; n];
    for k in 1..n {
        alpha_grid[k] = sigma + r * (k as f64 * dt);
    }
    let out_curve = minplus_deconv(&alpha_grid, &conv_beta);
    let (pboo_delay5, pboo_backlog5, pboo_out_burst5) = pboo_bounds(&hops5, r, sigma).unwrap();
    let deconv_burst_err = (out_curve[0] - pboo_out_burst5).abs();

    // 3. Compare PBOO vs Naive Sum-of-Per-Hop & Exact Adversarial Simulation
    let (naive_fixed5, naive_prop5) = naive_per_hop_bounds(&hops5, r, sigma);
    let (sim_delay5, sim_backlog5) = simulate_adversarial_tandem(&hops5, r, sigma, dt, steps);

    // 4. Also measure 8-hop deep pipeline tightness gain
    let hops8 = vec![
        RateLatencyHop { rate: 1.20, latency: 0.20 },
        RateLatencyHop { rate: 1.05, latency: 0.25 },
        RateLatencyHop { rate: 0.95, latency: 0.20 },
        RateLatencyHop { rate: 0.85, latency: 0.30 },
        RateLatencyHop { rate: 1.15, latency: 0.20 },
        RateLatencyHop { rate: 0.90, latency: 0.25 },
        RateLatencyHop { rate: 1.10, latency: 0.20 },
        RateLatencyHop { rate: 1.30, latency: 0.15 },
    ];
    let (pboo_delay8, _, _) = pboo_bounds(&hops8, r, sigma).unwrap();
    let (naive_fixed8, naive_prop8) = naive_per_hop_bounds(&hops8, r, sigma);
    let (sim_delay8, _) = simulate_adversarial_tandem(&hops8, r, sigma, dt, steps);

    // 5. Soundness check across 40 deterministic random stable pipelines
    let mut state: u64 = 1010_2026 ^ 0x9E37_79B9_7F4A_7C15;
    let mut next_u = || -> f64 {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        (state >> 11) as f64 / ((1u64 << 53) as f64)
    };
    let mut soundness_violations = 0usize;
    for idx in 0..40 {
        let nh = 2 + (idx % 5);
        let mut hs = Vec::with_capacity(nh);
        let mut rmin = f64::INFINITY;
        for _ in 0..nh {
            let rt = 0.8 + 1.2 * next_u();
            // Align latency to grid step dt so discrete inf-conv has zero quantization drift
            let lt = ((2.0 + 8.0 * next_u()).round()) * dt;
            rmin = rmin.min(rt);
            hs.push(RateLatencyHop { rate: rt, latency: lt });
        }
        let rr = rmin * (0.25 + 0.55 * next_u());
        let sg = 0.8 + 2.5 * next_u();
        let (pd, pb, _) = pboo_bounds(&hs, rr, sg).unwrap();
        let (sd, sb) = simulate_adversarial_tandem(&hs, rr, sg, dt, 300);
        if sd > pd + 1e-6 || sb > pb + 1e-6 {
            soundness_violations += 1;
        }
    }

    // 6. Honest Overloaded Instability Control (r = 1.20 > R_min = 0.85)
    let overloaded_rejected = pboo_bounds(&hops5, 1.20, sigma).is_none();

    println!("{{");
    println!("  \"inf_conv_5hop_max_err\": {:.3e},", inf_conv_max_err);
    println!("  \"deconv_output_burst_err\": {:.3e},", deconv_burst_err);
    println!("  \"pboo_delay_5hop_ms\": {:.4},", pboo_delay5);
    println!("  \"sim_adversarial_delay_5hop_ms\": {:.4},", sim_delay5);
    println!("  \"naive_fixed_delay_5hop_ms\": {:.4},", naive_fixed5);
    println!("  \"naive_prop_delay_5hop_ms\": {:.4},", naive_prop5);
    println!("  \"tightness_gain_5hop_vs_fixed_x\": {:.2},", naive_fixed5 / pboo_delay5);
    println!("  \"tightness_gain_5hop_vs_prop_x\": {:.2},", naive_prop5 / pboo_delay5);
    println!("  \"pboo_certifies_120fps\": {},", pboo_delay5 <= 8.3333);
    println!("  \"naive_certifies_120fps\": {},", naive_fixed5 <= 8.3333);
    println!("  \"pboo_backlog_5hop_mb\": {:.4},", pboo_backlog5);
    println!("  \"sim_backlog_5hop_mb\": {:.4},", sim_backlog5);
    println!("  \"pboo_delay_8hop_ms\": {:.4},", pboo_delay8);
    println!("  \"sim_delay_8hop_ms\": {:.4},", sim_delay8);
    println!("  \"naive_prop_delay_8hop_ms\": {:.4},", naive_prop8);
    println!("  \"tightness_gain_8hop_vs_prop_x\": {:.2},", naive_prop8 / pboo_delay8);
    println!("  \"tightness_gain_8hop_vs_fixed_x\": {:.2},", naive_fixed8 / pboo_delay8);
    println!("  \"soundness_violations_of_40\": {},", soundness_violations);
    println!("  \"overloaded_rejected_fail_closed\": {}", overloaded_rejected);
    println!("}}");
}

/// 4D Epistemic query: [burst_sigma, num_hops_H, arrival_rate_r, bottleneck_R] ->
/// stability-gated PBOO delay tightness / utilization margin:
/// Returns 0.0 when unstable (r >= R_min, sharp NonSmoothCusp at the stability pole r == R_min!),
/// and positive normalized margin (R_min - r) * (naive_delay / pboo_delay) when stable!
fn run_epistemic(sigma: f64, hops_h: f64, r: f64, r_min: f64) {
    let h = (hops_h.round() as usize).clamp(2, 10);
    if r >= r_min {
        println!("0.0000000000");
        return;
    }
    let mut hops = Vec::with_capacity(h);
    for i in 0..h {
        let rate = r_min * (1.0 + 0.12 * (i as f64));
        hops.push(RateLatencyHop { rate, latency: 0.30 });
    }
    let (pboo_d, _, _) = pboo_bounds(&hops, r, sigma).unwrap();
    let (_, naive_p) = naive_per_hop_bounds(&hops, r, sigma);
    let score = (r_min - r) * (naive_p / pboo_d);
    println!("{:.10}", score);
}

/// Dimensionless out-of-sample classification dataset: 120 FPS deadline-certified & stable (label=1) vs
/// deadline-violating or overloaded (label=0), trained on H=3..4 hops and tested on out-of-sample H=5..9 hops!
fn run_ood_batch() {
    let mut state: u64 = 1001_2026 ^ 0x9E37_79B9_7F4A_7C15;
    let mut next_u = || -> f64 {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        (state >> 11) as f64 / ((1u64 << 53) as f64)
    };
    let deadline = 8.3333;
    println!("[");
    let mut first = true;
    for idx in 0..84 {
        let is_train = idx < 24;
        let nh = if is_train { 3 + (idx % 2) } else { 5 + (idx % 5) };
        let good = (idx % 2) == 0;
        let r_min = 0.75 + 0.65 * next_u();
        let lat_sum = if good {
            1.2 + 2.2 * next_u()
        } else {
            2.5 + 4.5 * next_u()
        };
        let r = if good {
            r_min * (0.25 + 0.55 * next_u())
        } else if (idx % 4) == 1 {
            r_min * (1.05 + 0.45 * next_u()) // Overloaded!
        } else {
            r_min * (0.50 + 0.40 * next_u()) // Stable but burst blows deadline!
        };
        let sigma = if good {
            let max_sig = ((deadline - lat_sum) * r_min * 0.80).max(0.4);
            0.3 + (max_sig - 0.3).max(0.1) * next_u()
        } else {
            let min_sig = ((deadline - lat_sum).max(0.5) * r_min * 1.18).max(2.5);
            min_sig + 3.0 * next_u()
        };

        // Exact dimensionless network-calculus invariants:
        // f0: utilization rho = r / R_min (< 1 required for stability!)
        // f1: normalized PBOO delay = (lat_sum + sigma / R_min) / deadline (<= 1 required for 120 FPS!)
        // f2: fixed latency fraction = lat_sum / deadline
        // f3: burst drain fraction = (sigma / R_min) / deadline
        let rho = r / r_min;
        let pboo_d = lat_sum + sigma / r_min;
        let cert = rho < 1.0 && pboo_d <= deadline;

        let f0 = rho;
        let f1 = pboo_d / deadline;
        let f2 = lat_sum / deadline;
        let f3 = (sigma / r_min) / deadline;

        if !first { println!(","); }
        first = false;
        print!(
            "  {{\"split\": \"{}\", \"hops\": {}, \"x\": [{:.6}, {:.6}, {:.6}, {:.6}], \"y\": {}}}",
            if is_train { "train" } else { "out_of_sample" },
            nh, f0, f1, f2, f3, if cert { 1 } else { 0 }
        );
    }
    println!("\n]");
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        run_audit();
        return;
    }
    match args[1].as_str() {
        "audit" => run_audit(),
        "epistemic" => {
            let s: f64 = args.get(2).and_then(|v| v.parse().ok()).unwrap_or(2.0);
            let h: f64 = args.get(3).and_then(|v| v.parse().ok()).unwrap_or(5.0);
            let r: f64 = args.get(4).and_then(|v| v.parse().ok()).unwrap_or(0.5);
            let rm: f64 = args.get(5).and_then(|v| v.parse().ok()).unwrap_or(1.0);
            run_epistemic(s, h, r, rm);
        }
        "ood_batch" => run_ood_batch(),
        _ => run_audit(),
    }
}
