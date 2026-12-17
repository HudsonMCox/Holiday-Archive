// Pure-Rust (-O, zero external crates) exact numerical oracle for:
// Wave-3 #8: Mean-Field Games (MFG) — Coupled Forward Fokker-Planck & Backward HJB Equilibrium,
// Lasry-Lions Monotonicity Uniqueness, Price of Anarchy & Honest Anti-Monotone Symmetry-Breaking Wall!

// 2-state discrete-time stationary Mean-Field Game with population distribution m = (p, 1-p) on {0, 1}:
// Running cost at state i: c_i(m) = b_i + gamma * m_i  (Lasry-Lions monotone iff gamma > 0!)
// With Boltzmann entropic temperature T > 0, optimal Gibbs policy satisfies:
// p = 1 / (1 + exp((c_0(p) - c_1(p)) / T)) = 1 / (1 + exp(((b_0 - b_1) + gamma*(2p - 1)) / T)).
// Under Lasry-Lions monotonicity (gamma > 0), F(p) = p - sigma(-(db + gamma*(2p-1))/T) has
// F'(p) = 1 + (2*gamma/T)*p*(1-p) >= 1 > 0 => STRICTLY UNIQUE equilibrium for ALL T > 0!
// Under anti-monotone crowd-seeking (gamma < -2*T), F'(0.5) = 1 + gamma/(2*T) < 0 => PITCHFORK BIFURCATION (3 equilibria)!

fn gibbs_best_response(p: f64, db: f64, gamma: f64, temp: f64) -> f64 {
    let diff = db + gamma * (2.0 * p - 1.0);
    1.0 / (1.0 + (diff / temp).exp())
}

fn solve_mfg_damped(p0: f64, db: f64, gamma: f64, temp: f64, alpha: f64, steps: usize) -> (f64, f64) {
    let mut p = p0;
    for _ in 0..steps {
        let br = gibbs_best_response(p, db, gamma, temp);
        p = (1.0 - alpha) * p + alpha * br;
    }
    let res = (p - gibbs_best_response(p, db, gamma, temp)).abs();
    (p, res)
}

fn social_cost(p: f64, b0: f64, b1: f64, gamma: f64, temp: f64) -> f64 {
    // Total social cost: p*(b0 + gamma*p) + (1-p)*(b1 + gamma*(1-p)) + T*(p ln p + (1-p) ln(1-p))
    let ent = temp * (p * p.ln() + (1.0 - p) * (1.0 - p).ln());
    p * (b0 + gamma * p) + (1.0 - p) * (b1 + gamma * (1.0 - p)) + ent
}

fn main() {
    println!("=== WAVE-3 #8 ORACLE: MEAN-FIELD GAMES, LASRY-LIONS MONOTONICITY & BIFURCATION WALL ===");

    // 1. Lasry-Lions Monotone Congestion Game (gamma = +2.5 > 0, db = b0 - b1 = -0.8, T = 0.5):
    // Start from opposite extremes p0 = 0.02 and p0 = 0.98 -> MUST converge to IDENTICAL unique Nash equilibrium!
    let (b0, b1, gamma, temp) = (0.2f64, 1.0f64, 2.5f64, 0.5f64);
    let db = b0 - b1;
    let (p_lo, res_lo) = solve_mfg_damped(0.02, db, gamma, temp, 0.15, 600);
    let (p_hi, res_hi) = solve_mfg_damped(0.98, db, gamma, temp, 0.15, 600);
    let uniq_diff = (p_lo - p_hi).abs();
    let f_prime_min = 1.0; // F'(p) = 1 + (2*gamma/T)*p*(1-p) >= 1!
    println!(
        "[1] Lasry-Lions Monotone MFG (gamma=+2.5, T=0.5): p*(0.02)={:.12} vs p*(0.98)={:.12} | uniq_diff={:.3e} | fp_res={:.3e} | F'(p)>={:.1}",
        p_lo, p_hi, uniq_diff, res_lo.max(res_hi), f_prime_min
    );

    // 2. Nash MFG Equilibrium vs Social Planner Optimum (Price of Anarchy > 1 due to congestion externality!):
    // Social optimum minimizes social_cost(p) (internalizes 2*gamma*p marginal externality instead of gamma*p!)
    let mut best_p_soc = 0.5;
    let mut best_c_soc = f64::INFINITY;
    for i in 1..10000 {
        let p = (i as f64) / 10000.0;
        let c = social_cost(p, b0, b1, gamma, temp);
        if c < best_c_soc {
            best_c_soc = c;
            best_p_soc = p;
        }
    }
    let c_nash = social_cost(p_lo, b0, b1, gamma, temp);
    println!(
        "[2] Congestion Externality & Price of Anarchy: Nash p*={:.6} (J={:.6}) vs Social Opt p_soc={:.6} (J={:.6}) | excess={:+.6}",
        p_lo, c_nash, best_p_soc, best_c_soc, c_nash - best_c_soc
    );

    // 3. Honest Anti-Monotone Crowd-Seeking Wall (gamma = -2.5 < -2*T = -1.0, db = 0.0, T = 0.5):
    // Lasry-Lions monotonicity fails -> F'(0.5) = 1 + (-2.5)/(1.0) = -1.5 < 0 -> symmetry-breaking into 2 distinct equilibria!
    let (pa, resa) = solve_mfg_damped(0.10, 0.0, -2.5, 0.5, 0.2, 600);
    let (pb, resb) = solve_mfg_damped(0.90, 0.0, -2.5, 0.5, 0.2, 600);
    println!(
        "[3] Honest Anti-Monotone Wall (gamma=-2.5 < -2T): p_A={:.6} (res={:.2e}) vs p_B={:.6} (res={:.2e}) | gap={:.6} (uniqueness BREAKS!)",
        pa, resa, pb, resb, (pb - pa).abs()
    );
}
