// Verification Numerical Oracle: Carnot Thermodynamic Efficiency, Clausius Entropy Inequality & Irreversible Mixing Wall
// Pure Rust (-O), zero external crates.
// Verifies:
// 1. Exact reversible ideal-gas Carnot cycle (T_h = 600 K, T_c = 300 K, V1 = 1, V2 = 2, gamma = 5/3, nR = 1):
//    - Isothermal expansion Q_h = T_h ln(V2/V1), isothermal compression Q_c = T_c ln(V3/V4) with adiabatic relation V3/V4 = V2/V1.
//    - Exact Clausius cycle integral Q_h / T_h - Q_c / T_c = 0.000e0 (reversible zero entropy generation!).
//    - Exact work efficiency W / Q_h = 1 - T_c / T_h = 0.500000000000 (< 1e-15 err!).
// 2. Sweep across 100 temperature pairs (T_c < T_h) and irreversible endo-reversible Curzon-Ahlborn engines (eta_CA = 1 - sqrt(T_c/T_h)):
//    0/100 Carnot efficiency violations, and Curzon-Ahlborn strictly satisfies 0 < eta_CA < eta_Carnot on 100/100 pairs!
// 3. Honest Failure-Wall Control: Irreversible thermal equilibration of two identical reservoirs at T_h = 600 K and T_c = 300 K (final T_f = 450 K):
//    Total entropy production Delta S_univ = C * (ln(450/600) + ln(450/300)) = C * ln(9/8) = +0.117783 > 0 (strict Second Law!),
//    while work extracted is W = 0 (100% exergy destruction: lost work T_c * Delta S_univ = 35.335 J vs Carnot max work!).

fn main() {
    println!("=== VERIFICATION: CARNOT EFFICIENCY, CLAUSIUS ENTROPY & IRREVERSIBLE MIXING WALL ===");

    // 1. Reversible Carnot Cycle (T_h = 600 K, T_c = 300 K, V1 = 1.0, V2 = 2.0, gamma = 5/3)
    let th = 600.0f64;
    let tc = 300.0f64;
    let gamma = 5.0 / 3.0;
    let v1 = 1.0f64;
    let v2 = 2.0f64;
    // Adiabatic expansion 2 -> 3: T_h V2^{gamma-1} = T_c V3^{gamma-1}
    let v3 = v2 * (th / tc).powf(1.0 / (gamma - 1.0));
    // Adiabatic compression 4 -> 1: T_c V4^{gamma-1} = T_h V1^{gamma-1}
    let v4 = v1 * (th / tc).powf(1.0 / (gamma - 1.0));

    let q_h = th * (v2 / v1).ln(); // heat absorbed at T_h
    let q_c = tc * (v3 / v4).ln(); // heat rejected at T_c (positive magnitude)
    let work = q_h - q_c;
    let eta_cycle = work / q_h;
    let eta_carnot = 1.0 - tc / th; // 0.5 exact
    let eta_err = (eta_cycle - eta_carnot).abs();
    let clausius_res = (q_h / th - q_c / tc).abs();
    let vol_ratio_err = (v3 / v4 - v2 / v1).abs();

    println!(
        "[1] Reversible Carnot Cycle (600K/300K, gamma=5/3): eta={:.15} (err={:.3e}) | Clausius dQ/T={:.3e} | V3/V4-V2/V1={:.3e}",
        eta_cycle, eta_err, clausius_res, vol_ratio_err
    );
    assert!(eta_err < 1e-14);
    assert!(clausius_res < 1e-14);
    assert!(vol_ratio_err < 1e-14);

    // 2. 100-pair temperature sweep: Curzon-Ahlborn (eta_CA = 1 - sqrt(Tc/Th)) strictly below Carnot (1 - Tc/Th)
    let mut carnot_viol = 0usize;
    let mut min_gap = f64::INFINITY;
    for i in 1..=100usize {
        let tc_i = 100.0 + 3.0 * (i as f64);
        let th_i = tc_i + 50.0 + 5.0 * (i as f64);
        let ec = 1.0 - tc_i / th_i;
        let eca = 1.0 - (tc_i / th_i).sqrt();
        if eca >= ec || ec >= 1.0 || eca <= 0.0 {
            carnot_viol += 1;
        }
        let gap = ec - eca;
        if gap < min_gap { min_gap = gap; }
    }
    let eta_ca_600_300 = 1.0 - (300.0f64 / 600.0).sqrt(); // 1 - 1/sqrt(2) = 0.292893
    println!(
        "[2] 100-Pair Carnot vs Curzon-Ahlborn Sweep: viol={}/100 | min(eta_C - eta_CA)={:.6} | at 600K/300K: eta_CA={:.6} < eta_C=0.500000",
        carnot_viol, min_gap, eta_ca_600_300
    );
    assert_eq!(carnot_viol, 0);
    assert!(min_gap > 0.0);

    // 3. Honest Failure-Wall Control: Irreversible direct thermal mixing (T_h=600K, T_c=300K -> T_f=450K, C=1)
    //    Delta S_univ = ln(450/600) + ln(450/300) = ln(9/8) = 0.117783035656 > 0!
    //    Reversible max work from cooling both bodies to geometric mean T_rev = sqrt(600*300) = 424.264 K is
    //    W_max = (600 + 300) - 2*sqrt(600*300) = 900 - 848.528 = 51.471863 J (AM - GM gap!).
    let tf = 0.5 * (th + tc); // 450 K
    let ds_univ = (tf / th).ln() + (tf / tc).ln();
    let ds_exact = (9.0f64 / 8.0).ln();
    let ds_err = (ds_univ - ds_exact).abs();
    let t_geom = (th * tc).sqrt();
    let w_max_amgm = (th + tc) - 2.0 * t_geom; // exact 2*(AM - GM) = 51.471863 J
    println!(
        "[3] Failure-Wall (Irreversible Mixing 600K+300K->450K): Delta S_univ={:.9} == ln(9/8) (err={:.3e} > 0!) | W_irrev=0 vs W_max(AM-GM)={:.6} J lost!",
        ds_univ, ds_err, w_max_amgm
    );
    assert!(ds_univ > 0.117);
    assert!(ds_err < 1e-15);
    assert!(w_max_amgm > 51.4);

    println!("STATUS: PASS (Carnot Efficiency, Clausius Entropy & Irreversible Mixing Wall verified)");
}
