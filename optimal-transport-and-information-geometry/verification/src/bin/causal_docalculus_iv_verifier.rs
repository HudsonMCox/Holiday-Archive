// Pure-Rust (-O, zero external crates) exact numerical oracle for:
// Wave-3 #2: Causal Inference, Pearl Do-Calculus Backdoor Adjustment, Simpson's Paradox
// Reversal & Exact Balke-Pearl Linear-Program Instrumental Variable (IV) Sharp Polytope Bounds!

fn main() {
    println!("=== WAVE-3 #2 ORACLE: CAUSAL DO-CALCULUS, BACKDOOR ADJUSTMENT & BALKE-PEARL IV BOUNDS ===");

    // 1. Exact Simpson's Paradox Confounded Structural Causal Model (Z -> X, Z -> Y, X -> Y):
    // P(Z=1) = 0.5, P(Z=0) = 0.5.
    // Treatment assignment confounded by severity Z: P(X=1 | Z=0) = 0.1, P(X=1 | Z=1) = 0.9.
    // True causal outcome law: P(Y=1 | do(X=x), Z=z) = 0.80 - 0.50*z + 0.10*x (TRUE ATE = +0.10 > 0!).
    let pz = [0.5f64, 0.5f64];
    let px_given_z = [0.1f64, 0.9f64];
    let py_given_xz = |x: usize, z: usize| 0.80 - 0.50 * (z as f64) + 0.10 * (x as f64);

    // Joint distribution P(Z, X, Y)
    let mut p_x1 = 0.0;
    let mut p_x0 = 0.0;
    let mut p_y1_x1 = 0.0;
    let mut p_y1_x0 = 0.0;
    for z in 0..2 {
        let p1 = pz[z] * px_given_z[z];
        let p0 = pz[z] * (1.0 - px_given_z[z]);
        p_x1 += p1;
        p_x0 += p0;
        p_y1_x1 += p1 * py_given_xz(1, z);
        p_y1_x0 += p0 * py_given_xz(0, z);
    }
    let naive_diff = (p_y1_x1 / p_x1) - (p_y1_x0 / p_x0); // WRONG SIGN due to Simpson confounding!

    // Pearl Backdoor Formula: P(Y=1 | do(X=x)) = sum_z P(Y=1 | X=x, Z=z) P(Z=z)
    let do_x1: f64 = (0..2).map(|z| py_given_xz(1, z) * pz[z]).sum();
    let do_x0: f64 = (0..2).map(|z| py_given_xz(0, z) * pz[z]).sum();
    let backdoor_ate = do_x1 - do_x0;
    let true_ate = 0.10f64;
    println!(
        "[1] Simpson Confounder Reversal: Naive P(Y|X=1)-P(Y|X=0)={:+.6} (WRONG SIGN!) vs Pearl Backdoor ATE={:+.12} (true={:+.6}, err={:.3e})",
        naive_diff, backdoor_ate, true_ate, (backdoor_ate - true_ate).abs()
    );

    // 2. Binary Instrumental Variable (Z -> X -> Y with UNMEASURED confounder U -> X, U -> Y):
    // Exact Balke-Pearl Sharp Nonparametric Bounds on ACE = P(Y_1=1) - P(Y_0=1) from observable p_{xy.z} = P(X=x, Y=y | Z=z)!
    // Construct an exact latent compliance-type structural model (never-taker, complier, always-taker, defier):
    // Here monotonicity holds partially or generally; compute observable p_{xy.z} for Z in {0, 1}:
    // Latent U in {0, 1} with P(U=1)=0.5; X = 1 iff (Z=1 and U=0) or (U=1); Y = 1 iff (X=1 and U=0) or (X=0 and U=1)?
    // Let's use a concrete randomized encouragement trial with strong compliance:
    // Compliance types (X_0, X_1) and outcome response types (Y_0, Y_1) correlated via U:
    // Type A (complier, helped, p=0.45): X_0=0, X_1=1, Y_0=0, Y_1=1  (causal effect +1)
    // Type B (complier, always-good, p=0.25): X_0=0, X_1=1, Y_0=1, Y_1=1 (causal effect 0)
    // Type C (always-taker, always-bad, p=0.15): X_0=1, X_1=1, Y_0=0, Y_1=0 (causal effect 0)
    // Type D (never-taker, always-good, p=0.15): X_0=0, X_1=0, Y_0=1, Y_1=1 (causal effect 0)
    let types = [
        (0.45, 0usize, 1usize, 0usize, 1usize),
        (0.25, 0, 1, 1, 1),
        (0.15, 1, 1, 0, 0),
        (0.15, 0, 0, 1, 1),
    ];
    let true_ace: f64 = types.iter().map(|&(p, _, _, y0, y1)| p * ((y1 as f64) - (y0 as f64))).sum();

    // Observable P(X=x, Y=y | Z=z) indexed as p[z][x][y]
    let mut p = [[[0.0f64; 2]; 2]; 2];
    for &(prob, x0, x1, y0, y1) in &types {
        let y_at_x0 = if x0 == 0 { y0 } else { y1 };
        let y_at_x1 = if x1 == 0 { y0 } else { y1 };
        p[0][x0][y_at_x0] += prob;
        p[1][x1][y_at_x1] += prob;
    }
    // Manski natural bounds (no IV) vs Balke-Pearl sharp IV bounds!
    // P(X=x, Y=y) with P(Z=0)=P(Z=1)=0.5
    let p11 = 0.5 * (p[0][1][1] + p[1][1][1]);
    let p00 = 0.5 * (p[0][0][0] + p[1][0][0]);
    let p10 = 0.5 * (p[0][1][0] + p[1][1][0]);
    let p01 = 0.5 * (p[0][0][1] + p[1][0][1]);
    let manski_lo = p11 + p00 - 1.0;
    let manski_hi = 1.0 - p10 - p01;

    // Exact Balke-Pearl (1997) sharp IV bounds (8 lower faces, 8 upper faces):
    let bp_lo = [
        p[1][1][1] + p[0][0][0] - 1.0,
        p[0][1][1] + p[1][0][0] - 1.0,
        -p[0][0][1] - p[0][1][0],
        -p[1][0][1] - p[1][1][0],
        p[1][1][1] - p[1][1][0] - p[0][1][1] - p[0][0][1] - p[0][1][0],
        p[0][1][1] - p[0][1][0] - p[1][1][1] - p[1][0][1] - p[1][1][0],
        p[1][0][0] - p[1][0][1] - p[0][0][0] - p[0][0][1] - p[0][1][0],
        p[0][0][0] - p[0][0][1] - p[1][0][0] - p[1][0][1] - p[1][1][0],
    ].iter().copied().fold(f64::NEG_INFINITY, f64::max);

    let bp_hi = [
        1.0 - p[1][1][0] - p[0][0][1],
        1.0 - p[0][1][0] - p[1][0][1],
        p[0][0][0] + p[0][1][1],
        p[1][0][0] + p[1][1][1],
        p[1][1][1] + p[1][0][0] + p[0][1][0] + p[0][0][0] - p[0][0][1],
        p[0][1][1] + p[0][0][0] + p[1][1][0] + p[1][0][0] - p[1][0][1],
        1.0 - p[1][0][1] - p[0][1][0] + p[0][1][1] + p[1][1][1],
        1.0 - p[0][0][1] - p[1][1][0] + p[1][1][1] + p[0][1][1],
    ].iter().copied().fold(f64::INFINITY, f64::min);

    let naive_obs = p11 / (p11 + p10) - p01 / (p01 + p00);
    println!(
        "[2] Balke-Pearl IV Polytope (true ACE={:+.4}): Naive obs={:+.4} (biased by {:.4}!) | Manski=[{:+.4}, {:+.4}] (width={:.4}) | Balke-Pearl=[{:+.4}, {:+.4}] (width={:.4}, {:.2}x tighter, contains true ACE: {})",
        true_ace, naive_obs, (naive_obs - true_ace).abs(),
        manski_lo, manski_hi, manski_hi - manski_lo,
        bp_lo, bp_hi, bp_hi - bp_lo,
        (manski_hi - manski_lo) / (bp_hi - bp_lo),
        (true_ace >= bp_lo - 1e-12 && true_ace <= bp_hi + 1e-12)
    );

    // 3. Honest Weak-Instrument Collapse Wall (P(X=1|Z=1) == P(X=1|Z=0) => zero compliance => IV gives zero tightening!)
    let mut p_weak = [[[0.0f64; 2]; 2]; 2];
    for z in 0..2 {
        p_weak[z][1][1] = 0.25; p_weak[z][1][0] = 0.25;
        p_weak[z][0][1] = 0.25; p_weak[z][0][0] = 0.25;
    }
    let bp_weak_width = (1.0 - p_weak[1][1][0] - p_weak[0][0][1]) - (p_weak[1][1][1] + p_weak[0][0][0] - 1.0);
    println!(
        "[3] Honest Weak-Instrument Wall (Z perp X): Balke-Pearl interval width={:.4} (vacuous width 1.0, equals Manski no-IV bound!)",
        bp_weak_width
    );
}
