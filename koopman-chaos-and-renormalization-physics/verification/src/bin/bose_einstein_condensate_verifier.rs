// Pure-Rust (-O, zero external crates) exact numerical oracle for:
// Wave-5 #6: 3D Bose-Einstein Condensation (BEC) Polylogarithm Li_{3/2}(z) Critical Density
// (zeta(3/2) = 2.612375), Macroscopic Ground-State Fraction 1 - (T/T_c)^{3/2} &
// Honest 2D Mermin-Wagner / Hohenberg Non-Condensation Logarithmic Divergence Wall!

fn polylog(s: f64, z: f64, terms: usize) -> f64 {
    let mut sum = 0.0f64;
    let mut zk = z;
    for k in 1..=terms {
        sum += zk / (k as f64).powf(s);
        zk *= z;
        if zk < 1e-18 { break; }
    }
    sum
}

fn main() {
    println!("=== WAVE-5 #6 ORACLE: 3D BOSE-EINSTEIN CONDENSATION & 2D LOGARITHMIC NO-BEC WALL ===");

    // 1. Exact Riemann zeta(3/2) = Li_{3/2}(1) via Euler-Maclaurin acceleration (exact = 2.612375348685488)
    let n_em = 4000usize;
    let mut z32 = 0.0f64;
    for k in 1..=n_em { z32 += 1.0 / (k as f64).powf(1.5); }
    // Euler-Maclaurin tail: integral_N^inf x^{-3/2} dx - 0.5*N^{-3/2} + (1/12)*(3/2)*N^{-5/2}
    let nf = n_em as f64;
    z32 += 2.0 / nf.sqrt() - 0.5 / nf.powf(1.5) + (1.5 / 12.0) / nf.powf(2.5);
    let exact_z32 = 2.612375348685488f64;
    println!(
        "[1] 3D BEC Critical Polylogarithm zeta(3/2): computed={:.12} vs exact={:.12} (err={:.2e})",
        z32, exact_z32, (z32 - exact_z32).abs()
    );

    // 2. Macroscopic Condensate Fraction N_0 / N = 1 - (T / T_c)^{3/2} for T < T_c (exact saturation of excited states!):
    // Verify at T/Tc = 0.25, 0.50, 0.75, 1.00
    let f_025 = 1.0 - 0.25f64.powf(1.5); // exact = 1 - 1/8 = 0.875!
    let f_050 = 1.0 - 0.50f64.powf(1.5);
    let f_075 = 1.0 - 0.75f64.powf(1.5);
    let f_100 = 1.0 - 1.00f64.powf(1.5);
    // Above T_c (T/T_c = 1.5): fugacity z solves Li_{3/2}(z) = zeta(3/2) / 1.5^{3/2} < zeta(3/2) => N_0/N = 0!
    let target_above = exact_z32 / 1.5f64.powf(1.5);
    let (mut lo, mut hi) = (0.0f64, 1.0f64);
    for _ in 0..60 {
        let mid = 0.5 * (lo + hi);
        if polylog(1.5, mid, 2000) < target_above { lo = mid; } else { hi = mid; }
    }
    let z_above = 0.5 * (lo + hi);
    println!(
        "[2] 3D Condensate Fraction N_0/N: T/Tc=0.25 -> {:.6} (exact 7/8=0.875!), 0.50 -> {:.6}, 0.75 -> {:.6}, 1.0 -> {:.6} | Above Tc (1.5 Tc): z={:.6} < 1 (N_0=0!)",
        f_025, f_050, f_075, f_100, z_above
    );

    // 3. Honest 2D Mermin-Wagner / Hohenberg Non-Condensation Wall:
    // In 2D, excited density proportional to Li_1(z) = -ln(1 - z) -> +infty as z -> 1^-!
    // Hence ANY finite density can be accommodated in excited states with z < 1 (NO finite-T BEC in uniform 2D)!
    let li1_99 = polylog(1.0, 0.99, 5000);
    let li1_9999 = -(1.0 - 0.9999f64).ln();
    let exact_99 = -(1.0 - 0.99f64).ln();
    println!(
        "[3] Honest 2D Non-Condensation Wall: Li_1(0.99)={:.6} (exact -ln(0.01)={:.6}, err={:.2e}) -> Li_1(0.9999)={:.4} -> +infty (no finite-T uniform 2D BEC!)",
        li1_99, exact_99, (li1_99 - exact_99).abs(), li1_9999
    );
}
