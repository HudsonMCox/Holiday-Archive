// Pure-Rust exact numerical oracle for Landauer-Szilard Information Erasure Bound,
// Jarzynski Non-Equilibrium Work Equality, and Sudden-Quench Dissipation Wall.
// Zero external crates, compiled with rustc -O.

fn gl16() -> ([f64; 16], [f64; 16]) {
    let x = [
        -0.9894009349916499, -0.9445750230732326, -0.8656312023878318, -0.7554044083550030,
        -0.6178762444026438, -0.4580167776572274, -0.2816035507792589, -0.0950125098376374,
         0.0950125098376374,  0.2816035507792589,  0.4580167776572274,  0.6178762444026438,
         0.7554044083550030,  0.8656312023878318,  0.9445750230732326,  0.9894009349916499,
    ];
    let w = [
        0.0271524594117541, 0.0622535239386479, 0.0951585116824928, 0.1246289712555339,
        0.1495959888165767, 0.1691565193950025, 0.1826034150449236, 0.1894506104550685,
        0.1894506104550685, 0.1826034150449236, 0.1691565193950025, 0.1495959888165767,
        0.1246289712555339, 0.0951585116824928, 0.0622535239386479, 0.0271524594117541,
    ];
    (x, w)
}

fn integrate<F: Fn(f64) -> f64>(f: F, a: f64, b: f64, panels: usize) -> f64 {
    let (gx, gw) = gl16();
    let h = (b - a) / (panels as f64);
    let mut sum = 0.0;
    for p in 0..panels {
        let mid = a + ((p as f64) + 0.5) * h;
        let half = 0.5 * h;
        for i in 0..16 { sum += gw[i] * f(mid + half * gx[i]); }
    }
    sum * (0.5 * h)
}

fn main() {
    // Two-state 1-bit memory with energies E_0 = 0, E_1 = eps (units k_B * T = 1):
    // Equilibrium Z(eps) = 1 + exp(-eps), F(eps) = -ln(1 + exp(-eps)), p_1(eps) = 1 / (1 + exp(eps)).
    // Quasi-static erasure protocol sweeps eps from 0 (uniform p = (1/2, 1/2), F(0) = -ln 2) to eps_max = 40 (p_1 = 4e-18, F ~ 0):
    // Exact quasi-static work W_qs = int_0^{eps_max} p_1(eps) d eps = F(eps_max) - F(0) = ln(2) - ln(1 + e^-40) = ln(2)!
    let eps_max = 40.0_f64;
    let w_qs = integrate(|e| 1.0 / (1.0 + e.exp()), 0.0, eps_max, 24);
    let landauer_exact = (2.0_f64).ln(); // 0.693147180560
    let w_qs_err = (w_qs - landauer_exact).abs();

    // 2. General biased bit p = 0.25 (initial eps_0 = ln(3) so p_1 = 1/4, p_0 = 3/4):
    //    Exact Shannon entropy H_2(1/4) = -(0.25*ln(0.25) + 0.75*ln(0.75)) = 0.562335144619!
    //    Note: F(eps_0) = -ln(1 + 1/3) = -ln(4/3); raising eps from eps_0 to inf gives work
    //    Delta F = ln(4/3), wait: thermodynamic work to erase a memory with initial energy E_1 = eps_0
    //    plus resetting E_1 back to 0 equals Delta F + Delta U = T * H_2(p)!
    //    Check exact identity: int_{eps_0}^inf p_1(e) de + eps_0 * p_1(eps_0) == H_2(p)!
    let eps0 = (3.0_f64).ln();
    let p_bias = 0.25_f64;
    let h2_exact = -(p_bias * p_bias.ln() + (1.0 - p_bias) * (1.0 - p_bias).ln());
    let w_bias_qs = integrate(|e| 1.0 / (1.0 + e.exp()), eps0, eps_max, 24) + eps0 * p_bias;
    let w_bias_err = (w_bias_qs - h2_exact).abs();

    // 3. Exact Jarzynski Non-Equilibrium Equality for SUDDEN quench eps: 0 -> eps_q = 4.0!
    //    Initial equilibrium at eps = 0: p_0 = 1/2 (W = 0), p_1 = 1/2 (W = eps_q = 4.0).
    //    - Jarzynski exponential average: <exp(-W)> = 0.5*exp(0) + 0.5*exp(-4) = (1 + e^-4)/2
    //    - Exact exp(-Delta F) = Z(4) / Z(0) = (1 + e^-4) / 2 => ZERO Jarzynski error!
    //    - Mean work <W> = 0.5 * 4.0 = 2.0 >> Delta F = ln(2 / (1 + e^-4)) = 0.674998!
    let eps_q = 4.0_f64;
    let jarz_lhs = 0.5 * 1.0 + 0.5 * (-eps_q).exp();
    let delta_f_q = (2.0 / (1.0 + (-eps_q).exp())).ln();
    let jarz_rhs = (-delta_f_q).exp();
    let jarz_err = (jarz_lhs - jarz_rhs).abs();

    // 4. HONEST FAILURE WALL: Sudden irreversible quench dissipates huge excess heat W_diss = <W> - Delta F = 1.325002!
    //    Total sudden work <W> = 2.0 is 2.885x the Landauer minimum ln(2) = 0.693147!
    let w_sudden = 0.5 * eps_q;
    let wall_diss = w_sudden - delta_f_q;
    let wall_ratio_landauer = w_sudden / landauer_exact;

    println!("=== LANDAUER-SZILARD ERASURE, JARZYNSKI & QUENCH DISSIPATION ORACLE ===");
    println!("quasi_static(1-bit): W_qs={:.12} vs ln(2)={:.12} (err={:.3e})", w_qs, landauer_exact, w_qs_err);
    println!("biased_bit(p=0.25): W_bias={:.12} vs H_2(0.25)={:.12} (err={:.3e})", w_bias_qs, h2_exact, w_bias_err);
    println!("Jarzynski(sudden eps=4): <e^-W>={:.12}, e^-dF={:.12}, err={:.3e}", jarz_lhs, jarz_rhs, jarz_err);
    println!("wall_sudden_quench: <W>={:.6} vs DeltaF={:.6} (W_diss={:.6}, {:.4}x Landauer ln 2!)",
             w_sudden, delta_f_q, wall_diss, wall_ratio_landauer);

    assert!(w_qs_err < 1.0e-13);
    assert!(w_bias_err < 1.0e-13);
    assert!(jarz_err < 1.0e-15);
    assert!(wall_diss > 1.32, "Sudden quench must dissipate >1.32 kT excess irreversible heat");
    assert!(wall_ratio_landauer > 2.88, "Sudden quench work must exceed 2.88x Landauer limit");
    println!("ALL LANDAUER-SZILARD & JARZYNSKI WALL CHECKS PASSED");
}
