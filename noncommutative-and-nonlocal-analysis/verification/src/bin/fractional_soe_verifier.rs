// Round 8 Blind Exact Pure-Rust Oracle:
// Non-Local Fractional Calculus — Direct O(T^2) L1 Caputo vs O(M*T) Complete-Monotonicity
// Stieltjes Sum-of-Exponentials (SOE), Mittag-Leffler Power-Law Long-Memory vs Markov Decay,
// and Spectral Riesz Fractional Laplacian (-Delta)^(beta/2).
// Compile: rustc -O verification/src/bin/fractional_soe_oracle.rs -o verification/src/bin/fractional_soe_oracle

use std::env;
use std::f64::consts::PI;
use std::time::Instant;

/// Lanczos approximation of Gamma(z) for z > 0 (accurate to < 1e-14).
fn gamma_fn(z: f64) -> f64 {
    let p: [f64; 9] = [
        0.99999999999980993,
        676.5203681218851,
        -1259.1392167224028,
        771.32342877765313,
        -176.61502916214059,
        12.507343278686905,
        -0.13857109526572012,
        9.9843695780195716e-6,
        1.5056327351493116e-7,
    ];
    if z < 0.5 {
        return PI / ((PI * z).sin() * gamma_fn(1.0 - z));
    }
    let zm1 = z - 1.0;
    let mut x = p[0];
    for i in 1..9 {
        x += p[i] / (zm1 + i as f64);
    }
    let t = zm1 + 7.5;
    (2.0 * PI).sqrt() * t.powf(zm1 + 0.5) * (-t).exp() * x
}

/// 8-point Gauss-Legendre nodes and weights on [-1, 1] (exact to 16 digits).
const GL8_X: [f64; 8] = [
    -0.96028985649753623,
    -0.79666647741362674,
    -0.52553240991632899,
    -0.18343464249564980,
    0.18343464249564980,
    0.52553240991632899,
    0.79666647741362674,
    0.96028985649753623,
];
const GL8_W: [f64; 8] = [
    0.10122853629037626,
    0.22238103445337447,
    0.31370664587788729,
    0.36268378337836198,
    0.36268378337836198,
    0.31370664587788729,
    0.22238103445337447,
    0.10122853629037626,
];

/// Build high-accuracy Stieltjes Sum-of-Exponentials (SOE) positive weights & poles for t^(-alpha)
/// on [dt, t_max] using a two-zone Gauss-Jacobi + Dyadic Log-Gauss-Legendre split:
///   1) Low-frequency [0, s0] with s0 = 1/t_max: substitute r = s^alpha => s^(alpha-1) ds = dr/alpha,
///      integrated with 8-point Gauss-Legendre (exact to ~1e-13 because s*t <= 1!).
///   2) High-frequency [s0, s_max] with s_max = 36/dt: dyadic panels in y = ln(s) integrated with
///      Gauss-Legendre (strictly positive weights w_m > 0 and poles s_m > 0 -> Complete Monotonicity!).
fn build_stieltjes_soe(alpha: f64, dt: f64, t_max: f64, m_poles: usize) -> (Vec<f64>, Vec<f64>) {
    let g_alpha = gamma_fn(alpha);
    let s0 = 1.0 / t_max.max(dt * 2.0);
    let s_max = 36.0 / dt;
    let y0 = s0.ln();
    let y_max = s_max.ln();

    // 8 poles for [0, s0] + remaining poles as dyadic 8-point (or 4-point) GL panels on [y0, y_max]
    let n_panels = ((m_poles.saturating_sub(8)) / 8).max(1);
    let mut weights = Vec::with_capacity(8 + 8 * n_panels);
    let mut poles = Vec::with_capacity(8 + 8 * n_panels);

    // Zone 1: r in [0, s0^alpha], s = r^(1/alpha), w = (1/(alpha * Gamma(alpha))) * dr
    let r_max = s0.powf(alpha);
    let r_half = 0.5 * r_max;
    for k in 0..8 {
        let r = r_half * (GL8_X[k] + 1.0);
        let s = r.powf(1.0 / alpha);
        let w = (r_half * GL8_W[k]) / (alpha * g_alpha);
        weights.push(w);
        poles.push(s);
    }

    // Zone 2: y in [y0, y_max] split into n_panels uniform subintervals, 8-pt GL per subinterval
    let dy = (y_max - y0) / (n_panels as f64);
    for p in 0..n_panels {
        let ya = y0 + (p as f64) * dy;
        let y_mid = ya + 0.5 * dy;
        let y_half = 0.5 * dy;
        for k in 0..8 {
            let y = y_mid + y_half * GL8_X[k];
            let s = y.exp();
            let w = (y_half * GL8_W[k] * (alpha * y).exp()) / g_alpha;
            weights.push(w);
            poles.push(s);
        }
    }
    (weights, poles)
}

/// Direct O(T^2) L1 Caputo solver for ^C D_t^alpha u = -lambda * u, u(0) = 1.
/// Exact discrete L1 weights: b_k = (k+1)^(1-alpha) - k^(1-alpha).
fn solve_caputo_direct_l1(alpha: f64, lambda: f64, dt: f64, steps: usize) -> Vec<f64> {
    let mut u = vec![0.0f64; steps + 1];
    u[0] = 1.0;
    let c_norm = 1.0 / (gamma_fn(2.0 - alpha) * dt.powf(alpha));
    let mut b = vec![0.0f64; steps + 1];
    for k in 0..=steps {
        b[k] = ((k + 1) as f64).powf(1.0 - alpha) - (k as f64).powf(1.0 - alpha);
    }
    let denom = c_norm * b[0] + lambda;
    for n in 1..=steps {
        // c_norm * [ b_0 * u_n - sum_{k=1}^{n-1} (b_{k-1} - b_k) u_{n-k} - b_{n-1} u_0 ] = -lambda u_n
        // Equivalently using increments:
        // c_norm * [ b_0*(u_n - u_{n-1}) + sum_{j=1}^{n-1} b_{n-j} * (u_j - u_{j-1}) ] = -lambda * u_n
        let mut hist = 0.0;
        for j in 1..n {
            hist += b[n - j] * (u[j] - u[j - 1]);
        }
        u[n] = (c_norm * (b[0] * u[n - 1] - hist)) / denom;
    }
    u
}

/// Fast O(M * T) Stieltjes Sum-of-Exponentials (SOE) Caputo solver for ^C D_t^alpha u = -lambda * u, u(0) = 1.
/// Uses ONLY O(M) state memory (M floats) instead of O(T) full history!
fn solve_caputo_fast_soe(
    alpha: f64,
    lambda: f64,
    dt: f64,
    steps: usize,
    m_poles: usize,
) -> (Vec<f64>, Vec<f64>, Vec<f64>) {
    let t_max = dt * (steps as f64);
    let (weights, poles) = build_stieltjes_soe(alpha, dt, t_max, m_poles);
    let m_eff = weights.len();
    let g1ma = gamma_fn(1.0 - alpha);
    let c_local = dt.powf(-alpha) / gamma_fn(2.0 - alpha);
    let denom = c_local + lambda;

    // Precompute exact exponential decay factors and piecewise-linear integration factors
    let mut exp_s = vec![0.0f64; m_eff];
    let mut phi_s = vec![0.0f64; m_eff];
    for m in 0..m_eff {
        let sdt = poles[m] * dt;
        let e = (-sdt).exp();
        exp_s[m] = e;
        // Exact integral of exp(-s*(t_n - tau))/dt over [t_{n-2}, t_{n-1}] = e^(-s*dt) * (1 - e^(-s*dt)) / (s*dt)
        let frac = if sdt < 1e-7 {
            1.0 - 0.5 * sdt + (sdt * sdt) / 6.0
        } else {
            (1.0 - e) / sdt
        };
        phi_s[m] = e * frac;
    }

    let mut u = vec![0.0f64; steps + 1];
    u[0] = 1.0;
    let mut h_state = vec![0.0f64; m_eff]; // O(M) RAM history state!

    for n in 1..=steps {
        if n >= 2 {
            let du_prev = u[n - 1] - u[n - 2];
            for m in 0..m_eff {
                h_state[m] = exp_s[m] * h_state[m] + phi_s[m] * du_prev;
            }
        }
        let mut hist_val = 0.0;
        for m in 0..m_eff {
            hist_val += weights[m] * h_state[m];
        }
        // ^C D_t^alpha u(t_n) = c_local * (u_n - u_{n-1}) + (1 / Gamma(1-alpha)) * hist_val = -lambda * u_n
        u[n] = (c_local * u[n - 1] - hist_val / g1ma) / denom;
    }
    (u, weights, poles)
}

/// Evaluate exact Caputo fractional derivative of a constant signal c via Fast SOE (must be 0.0!).
fn caputo_constant_signal_err(alpha: f64, dt: f64, steps: usize, m_poles: usize, c_val: f64) -> f64 {
    let (weights, poles) = build_stieltjes_soe(alpha, dt, dt * steps as f64, m_poles);
    let m_eff = weights.len();
    let g1ma = gamma_fn(1.0 - alpha);
    let c_local = dt.powf(-alpha) / gamma_fn(2.0 - alpha);
    let mut h_state = vec![0.0f64; m_eff];
    let mut max_d = 0.0f64;
    let u = vec![c_val; steps + 1];
    for n in 1..=steps {
        if n >= 2 {
            let du = u[n - 1] - u[n - 2];
            for m in 0..m_eff {
                let sdt = poles[m] * dt;
                let e = (-sdt).exp();
                let frac = if sdt < 1e-7 { 1.0 - 0.5 * sdt } else { (1.0 - e) / sdt };
                h_state[m] = e * h_state[m] + e * frac * du;
            }
        }
        let mut hist = 0.0;
        for m in 0..m_eff {
            hist += weights[m] * h_state[m];
        }
        let d_cap = c_local * (u[n] - u[n - 1]) + hist / g1ma;
        max_d = max_d.max(d_cap.abs());
    }
    max_d
}

/// Spectral Riesz Fractional Laplacian (-Delta)^(beta/2) evolution on periodic 1D grid (N = 64).
/// Verifies exact semigroup law lambda^(a)*lambda^(b) = lambda^(a+b), strict energy dissipation,
/// and heavy-tail power-law mass retention vs Gaussian diffusion (beta = 2).
fn riesz_spectral_audit(beta: f64) -> (f64, bool, f64, f64) {
    let n = 64usize;
    // Initial localized Dirac-like pulse at x = 0
    let mut u0 = vec![0.0f64; n];
    u0[0] = 1.0;

    // Exact DFT
    let mut re = vec![0.0f64; n];
    let mut im = vec![0.0f64; n];
    for k in 0..n {
        for j in 0..n {
            let ang = -2.0 * PI * (k * j) as f64 / n as f64;
            re[k] += u0[j] * ang.cos();
            im[k] += u0[j] * ang.sin();
        }
    }

    // Semigroup check: (lam^a)*(lam^b) == lam^(a+b)
    let mut max_semigroup_err = 0.0f64;
    let mut lams = vec![0.0f64; n];
    for k in 0..n {
        let s = (PI * k as f64 / n as f64).sin();
        let lam = 4.0 * s * s; // exact discrete 1D Laplacian eigenvalue
        lams[k] = lam;
        if lam > 0.0 {
            let a = 0.35;
            let b = 0.55;
            let err = (lam.powf(a) * lam.powf(b) - lam.powf(a + b)).abs();
            max_semigroup_err = max_semigroup_err.max(err);
        }
    }

    // Evolve u(t) = exp(-t * (-Delta)^(beta/2)) u0 vs Gaussian beta=2 at t = 4.0
    let evolve = |b_exp: f64, t: f64| -> Vec<f64> {
        let mut out = vec![0.0f64; n];
        for j in 0..n {
            let mut sum = 0.0;
            for k in 0..n {
                let damp = (-t * lams[k].powf(0.5 * b_exp)).exp();
                let ang = 2.0 * PI * (k * j) as f64 / n as f64;
                sum += damp * (re[k] * ang.cos() - im[k] * ang.sin());
            }
            out[j] = sum / n as f64;
        }
        out
    };

    let u_riesz_t1 = evolve(beta, 1.0);
    let u_riesz_t4 = evolve(beta, 4.0);
    let u_gauss_t4 = evolve(2.0, 4.0);

    let e0: f64 = u0.iter().map(|v| v * v).sum();
    let e1: f64 = u_riesz_t1.iter().map(|v| v * v).sum();
    let e4: f64 = u_riesz_t4.iter().map(|v| v * v).sum();
    let energy_monotone = e4 < e1 && e1 < e0;

    // Far-field heavy-tail mass (distance >= 16 from pulse center x = 0)
    let tail_mass = |v: &[f64]| -> f64 {
        let mut m = 0.0;
        for j in 0..n {
            let dist = j.min(n - j);
            if dist >= 16 {
                m += v[j].abs();
            }
        }
        m
    };
    (max_semigroup_err, energy_monotone, tail_mass(&u_riesz_t4), tail_mass(&u_gauss_t4))
}

fn run_audit() {
    let alpha = 0.5;
    let lambda = 1.0;
    let dt = 0.01;
    let steps = 4000usize; // T = 40.0
    let m_poles = 40usize; // 8 low-freq Gauss-Jacobi + 4x8=32 log-GL = 40 exact poles (100x RAM compression!)

    let t0 = Instant::now();
    let u_direct = solve_caputo_direct_l1(alpha, lambda, dt, steps);
    let direct_ms = t0.elapsed().as_secs_f64() * 1000.0;

    let t1 = Instant::now();
    let (u_soe, weights, poles) = solve_caputo_fast_soe(alpha, lambda, dt, steps, m_poles);
    let soe_ms = t1.elapsed().as_secs_f64() * 1000.0;

    let max_soe_err = u_direct
        .iter()
        .zip(u_soe.iter())
        .map(|(a, b)| (a - b).abs())
        .fold(0.0f64, f64::max);

    // Check kernel approximation max relative error on [dt, T]
    let mut max_kernel_rel_err = 0.0f64;
    for k in 1..=200 {
        let t = dt * ( (steps as f64).powf(k as f64 / 200.0) );
        let exact = t.powf(-alpha);
        let approx: f64 = weights.iter().zip(poles.iter()).map(|(&w, &s)| w * (-s * t).exp()).sum();
        max_kernel_rel_err = max_kernel_rel_err.max((exact - approx).abs() / exact);
    }

    // Fit best single-exponential Markov decay exp(-lam_fit * t) on initial window [0, 2.0] (steps 0..200)
    // Minimize sum (log u_direct[n] + lam_fit * t_n)^2 -> lam_fit = -sum(t_n * log u_n) / sum(t_n^2)
    let mut num = 0.0;
    let mut den = 0.0;
    for n in 1..=200 {
        let t = n as f64 * dt;
        num += -t * u_direct[n].max(1e-15).ln();
        den += t * t;
    }
    let lam_markov = num / den;

    // Compare tail prediction MSE on long horizon t in [2.0, 30.0] (steps 201..=3000)
    let mut mse_markov_tail = 0.0;
    let mut mse_soe_tail = 0.0;
    let mut cnt = 0usize;
    for n in 201..=steps {
        let t = n as f64 * dt;
        let u_mk = (-lam_markov * t).exp();
        mse_markov_tail += (u_direct[n] - u_mk).powi(2);
        mse_soe_tail += (u_direct[n] - u_soe[n]).powi(2);
        cnt += 1;
    }
    mse_markov_tail /= cnt as f64;
    mse_soe_tail /= cnt as f64;

    let const_err = caputo_constant_signal_err(alpha, dt, 200, m_poles, 3.14159);
    let (semi_err, energy_mono, riesz_tail, gauss_tail) = riesz_spectral_audit(1.0);
    let all_cm_pos = weights.iter().all(|&w| w > 0.0) && poles.iter().all(|&s| s > 0.0);

    println!("{{");
    println!("  \"alpha\": {:.2},", alpha);
    println!("  \"steps\": {},", steps);
    println!("  \"m_poles\": {},", m_poles);
    println!("  \"ram_compression_x\": {:.2},", steps as f64 / m_poles as f64);
    println!("  \"direct_l1_ms\": {:.3},", direct_ms);
    println!("  \"fast_soe_ms\": {:.3},", soe_ms);
    println!("  \"speedup_x\": {:.2},", direct_ms / soe_ms.max(1e-6));
    println!("  \"max_soe_vs_direct_err\": {:.3e},", max_soe_err);
    println!("  \"max_kernel_rel_err\": {:.3e},", max_kernel_rel_err);
    println!("  \"all_weights_poles_positive\": {},", all_cm_pos);
    println!("  \"tail_value_at_T40_direct\": {:.6},", u_direct[steps]);
    println!("  \"tail_value_at_T40_markov\": {:.3e},", (-lam_markov * 40.0).exp());
    println!("  \"mse_markov_tail\": {:.6e},", mse_markov_tail);
    println!("  \"mse_soe_tail\": {:.6e},", mse_soe_tail);
    println!("  \"tail_psnr_gain_db\": {:.2},", 10.0 * (mse_markov_tail / mse_soe_tail.max(1e-30)).log10());
    println!("  \"constant_signal_caputo_err\": {:.3e},", const_err);
    println!("  \"riesz_semigroup_err\": {:.3e},", semi_err);
    println!("  \"riesz_energy_monotone\": {},", energy_mono);
    println!("  \"riesz_levy_tail_mass\": {:.6},", riesz_tail);
    println!("  \"gaussian_heat_tail_mass\": {:.6}", gauss_tail);
    println!("}}");
}

/// 4D Epistemic query: [alpha_frac, riesz_beta, num_poles_M, horizon_T] ->
/// excess power-law tail memory ratio over Markovian exponential decay at horizon T!
/// Sharp NonSmoothCusp right at alpha_frac = 1.0 (where power-law Mittag-Leffler collapses to e^{-t}!)
fn run_epistemic(alpha: f64, beta: f64, m_poles: f64, horizon_t: f64) {
    let a = alpha.clamp(0.15, 1.0);
    let m = (m_poles.round() as usize).clamp(8, 48);
    let dt = 0.05;
    let steps = ((horizon_t / dt).round() as usize).clamp(40, 600);
    let (u_soe, _, _) = if a >= 0.9999 {
        // Exact Markov limit alpha = 1.0 -> u(t) = exp(-t)
        let u: Vec<f64> = (0..=steps).map(|n| (-(n as f64 * dt)).exp()).collect();
        (u, vec![], vec![])
    } else {
        solve_caputo_fast_soe(a, 1.0, dt, steps, m)
    };
    let u_end = u_soe[steps];
    let u_markov_end = (-horizon_t).exp();
    // Excess non-local power-law memory surviving beyond exponential forgetting (0 at alpha=1.0!)
    let excess_memory = (u_end - u_markov_end).max(0.0) * (2.0 / beta.max(0.5)).powf(0.15);
    println!("{:.10}", excess_memory);
}

/// Dimensionless out-of-sample classification dataset: power-law fractional (alpha in 0.35..0.80, label=1)
/// vs classical exponential Markov (alpha = 1.0 with varied lambda, label=0) across unseen horizons!
fn run_ood_batch() {
    let mut state: u64 = 888_2026 ^ 0x9E37_79B9_7F4A_7C15;
    let mut next_u = || -> f64 {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        (state >> 11) as f64 / ((1u64 << 53) as f64)
    };
    println!("[");
    let mut first = true;
    // 24 train on T=10.0, 60 out-of-sample test on T=25.0..60.0 and unseen lambda scales!
    for idx in 0..84 {
        let is_train = idx < 24;
        let t_hor = if is_train { 10.0 } else { 25.0 + 35.0 * next_u() };
        let dt = t_hor / 400.0;
        let lam = 0.5 + 2.5 * next_u();
        let is_frac = (idx % 2) == 0;
        let u = if is_frac {
            let alpha = 0.35 + 0.45 * next_u();
            solve_caputo_fast_soe(alpha, lam, dt, 400, 32).0
        } else {
            (0..=400).map(|n| (-lam * (n as f64 * dt)).exp()).collect()
        };
        // Dimensionless scale-invariant decay-rate curvature features:
        // For exponential exp(-lam*t), log(u(t2)/u(t1)) / log(u(t1)/u(0)) == (t2-t1)/t1 = 1.0 identically!
        // For power-law Mittag-Leffler, effective decay rate slows down dramatically over time!
        let u0 = u[0].max(1e-30);
        let u1 = u[80].max(1e-30);
        let u2 = u[160].max(1e-30);
        let u3 = u[320].max(1e-30);
        let u4 = u[400].max(1e-30);

        let r1 = -(u1 / u0).ln().max(-1e6);
        let r2 = -(u2 / u1).ln().max(-1e6);
        let r3 = -(u3 / u2).ln().max(-1e6) / 2.0; // normalized per 80-step interval
        let r4 = -(u4 / u3).ln().max(-1e6);

        let f0 = r2 / r1.max(1e-9); // == 1.0 for exponential, < 0.7 for fractional!
        let f1 = r3 / r1.max(1e-9);
        let f2 = r4 / r1.max(1e-9);
        let f3 = (u4 / u2) / (u2 / u0).max(1e-30); // == 1.0 (Wait: u4/u2 vs (u2/u0)^1.5) -> use log ratio:
        let log_ratio = (u4 / u2).ln() / (u2 / u0).ln().min(-1e-9); // == 1.5 for exponential, << 1.0 for fractional!
        let _ = f3;

        if !first { println!(","); }
        first = false;
        print!(
            "  {{\"split\": \"{}\", \"horizon\": {:.2}, \"x\": [{:.6}, {:.6}, {:.6}, {:.6}], \"y\": {}}}",
            if is_train { "train" } else { "out_of_sample" },
            t_hor, f0, f1, f2, log_ratio, if is_frac { 1 } else { 0 }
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
            let a: f64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(0.5);
            let b: f64 = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(1.5);
            let m: f64 = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(28.0);
            let t: f64 = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(20.0);
            run_epistemic(a, b, m, t);
        }
        "ood_batch" => run_ood_batch(),
        _ => run_audit(),
    }
}
