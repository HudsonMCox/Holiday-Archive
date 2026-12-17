// Pure-Rust exact numerical oracle for Wave-21 Batch 1 Suite 2:
// von Neumann Minimax Theorem, Zero-Sum Mixed Nash Equilibrium & Pure-Strategy Duality Gap Wall
// Zero external crates; deterministic IEEE-754 f64 arithmetic.

fn main() {
    // 1. Asymmetric 2x2 zero-sum game A = [[3, -1], [-2, 4]]
    // Row player mixes (p, 1-p), Col player mixes (q, 1-q):
    // Col indifference: 3p - 2(1-p) = -p + 4(1-p) => 5p - 2 = 4 - 5p => 10p = 6 => p* = 3/5 = 0.6!
    // Row indifference: 3q - (1-q) = -2q + 4(1-q) => 4q - 1 = 4 - 6q => 10q = 5 => q* = 1/2 = 0.5!
    // Exact von Neumann minimax value: v* = 3*(0.6) - 2*(0.4) = 1.8 - 0.8 = 1.0?
    // Wait: check col 0 payoff at p*=0.6: 3*(0.6) + (-2)*(0.4) = 1.8 - 0.8 = 1.0!
    // Check col 1 payoff at p*=0.6: (-1)*(0.6) + 4*(0.4) = -0.6 + 1.6 = 1.0!
    // Check row 0 payoff at q*=0.5: 3*(0.5) + (-1)*(0.5) = 1.5 - 0.5 = 1.0!
    // Check row 1 payoff at q*=0.5: (-2)*(0.5) + 4*(0.5) = -1.0 + 2.0 = 1.0!
    // Exact v* = 1.0!
    let a = [[3.0_f64, -1.0], [-2.0, 4.0]];
    let p_star = 0.6_f64;
    let q_star = 0.5_f64;
    let v_star = 1.0_f64;

    let eval_payoff = |p: f64, q: f64| -> f64 {
        p * q * a[0][0] + p * (1.0 - q) * a[0][1] + (1.0 - p) * q * a[1][0] + (1.0 - p) * (1.0 - q) * a[1][1]
    };

    // Grid verify max_p min_q == min_q max_p == v* = 1.0 across 1001 grid points
    let mut maximin_mixed = f64::NEG_INFINITY;
    let mut minimax_mixed = f64::INFINITY;
    for i in 0..=1000 {
        let p = (i as f64) / 1000.0;
        let min_q = eval_payoff(p, 0.0).min(eval_payoff(p, 1.0));
        if min_q > maximin_mixed { maximin_mixed = min_q; }

        let q = (i as f64) / 1000.0;
        let max_p = eval_payoff(0.0, q).max(eval_payoff(1.0, q));
        if max_p < minimax_mixed { minimax_mixed = max_p; }
    }
    let mixed_duality_gap = (minimax_mixed - maximin_mixed).abs();
    let v_err = (maximin_mixed - v_star).abs().max((minimax_mixed - v_star).abs());

    // Saddle-point optimality verification at (p*, q*) across all pure deviations
    let saddle_err = (eval_payoff(p_star, 0.0) - v_star).abs()
        .max((eval_payoff(p_star, 1.0) - v_star).abs())
        .max((eval_payoff(0.0, q_star) - v_star).abs())
        .max((eval_payoff(1.0, q_star) - v_star).abs());

    // 2. Honest Failure Wall: Pure-strategy minimax theorem FAILS (no pure saddle point!)
    // max_i min_j A_{ij} = max(min(3, -1), min(-2, 4)) = max(-1, -2) = -1
    // min_j max_i A_{ij} = min(max(3, -2), max(-1, 4)) = min(3, 4) = 3
    // Pure duality gap = 3 - (-1) = 4.0 > 0!
    let pure_maximin = a[0][0].min(a[0][1]).max(a[1][0].min(a[1][1])); // -1.0
    let pure_minimax = a[0][0].max(a[1][0]).min(a[0][1].max(a[1][1])); // +3.0
    let pure_duality_gap = pure_minimax - pure_maximin; // exact 4.0!

    println!("v_star            = {:.12}", v_star);
    println!("maximin_mixed     = {:.12}", maximin_mixed);
    println!("minimax_mixed     = {:.12}", minimax_mixed);
    println!("mixed_duality_gap = {:.3e} (v_err = {:.3e})", mixed_duality_gap, v_err);
    println!("saddle_err        = {:.3e}", saddle_err);
    println!("wall_pure_maximin = {:.12}", pure_maximin);
    println!("wall_pure_minimax = {:.12}", pure_minimax);
    println!("wall_pure_gap     = {:.12}", pure_duality_gap);

    assert!(mixed_duality_gap < 1e-14 && v_err < 1e-14 && saddle_err < 1e-14, "von Neumann minimax failed");
    assert!((pure_duality_gap - 4.0).abs() < 1e-14, "Wall: pure duality gap must equal 4.0");
    println!("PASS: nash_zero_sum_minimax_oracle");
}
