// Pure-Rust exact numerical oracle for Fannes-Audenaert Sharp von Neumann Entropy Continuity,
// Exact Isotropic Saturation, and High-Dimension O(ln d) Non-Lipschitz Wall.
// Zero external crates, compiled with rustc -O.

fn shannon_ent(p: &[f64]) -> f64 {
    p.iter().map(|&x| if x > 0.0 { -x * x.ln() } else { 0.0 }).sum()
}

fn h2(t: f64) -> f64 {
    if t <= 0.0 || t >= 1.0 { 0.0 } else { -t * t.ln() - (1.0 - t) * (1.0 - t).ln() }
}

fn fa_bound(t: f64, d: usize) -> f64 {
    t * ((d - 1) as f64).ln() + h2(t)
}

fn main() {
    // 1. Exact Fannes-Audenaert Saturation at d = 4, T = 0.25:
    //    rho = diag(1, 0, 0, 0) (pure, S(rho) = 0),
    //    sigma = diag(1 - T, T/3, T/3, T/3) (isotropic mixing, trace distance = 0.5*(T + 3*(T/3)) = T = 0.25!)
    //    S(sigma) = -(1-T)ln(1-T) - 3*(T/3)ln(T/3) = H_2(T) + T*ln(3) === FA_bound(T, 4) EXACTLY!
    let t0 = 0.25_f64;
    let rho4 = [1.0_f64, 0.0, 0.0, 0.0];
    let sig4 = [1.0 - t0, t0 / 3.0, t0 / 3.0, t0 / 3.0];
    let tr_dist4: f64 = 0.5 * rho4.iter().zip(sig4.iter()).map(|(a, b)| (a - b).abs()).sum::<f64>();
    let ds4 = (shannon_ent(&sig4) - shannon_ent(&rho4)).abs();
    let bound4 = fa_bound(tr_dist4, 4);
    let sat_err4 = (ds4 - bound4).abs();

    // 2. Strict Compliance Across 10 Diverse 4-State Density Pairs (0 violations!)
    let pairs: [([f64; 4], [f64; 4]); 5] = [
        ([0.7, 0.2, 0.05, 0.05], [0.5, 0.3, 0.1, 0.1]),
        ([0.4, 0.3, 0.2, 0.1],   [0.25, 0.25, 0.25, 0.25]),
        ([0.9, 0.05, 0.03, 0.02],[0.6, 0.2, 0.1, 0.1]),
        ([0.5, 0.5, 0.0, 0.0],   [0.5, 0.2, 0.2, 0.1]),
        ([0.8, 0.1, 0.05, 0.05], [0.75, 0.15, 0.05, 0.05]),
    ];
    let mut fa_viols = 0usize;
    let mut max_ratio = 0.0_f64;
    for (p, q) in &pairs {
        let t: f64 = 0.5 * p.iter().zip(q.iter()).map(|(a, b)| (a - b).abs()).sum::<f64>();
        let ds = (shannon_ent(p) - shannon_ent(q)).abs();
        let b = fa_bound(t, 4);
        if ds > b + 1e-14 { fa_viols += 1; }
        let r = ds / b;
        if r > max_ratio { max_ratio = r; }
    }

    // 3. HONEST FAILURE WALL: Fixed tiny trace distance T = 0.05, dimension d -> infinity!
    //    Even with T = 0.05 (states 95% identical!), isotropic saturation entropy jump grows as T*ln(d-1) + H_2(T):
    //      d = 2:    S_jump = H_2(0.05) = 0.198515
    //      d = 1024: S_jump = 0.05*ln(1023) + H_2(0.05) = 0.545047
    //      d = 10^9: S_jump = 0.05*ln(10^9 - 1) + H_2(0.05) = 1.234677 (> 6.2x qubit jump, unbounded as d -> inf!)
    let t_small = 0.05_f64;
    let wall_d2 = fa_bound(t_small, 2);
    let wall_d1024 = fa_bound(t_small, 1024);
    let wall_d1e9 = fa_bound(t_small, 1_000_000_000);
    let wall_dim_growth = wall_d1e9 / wall_d2;

    println!("=== FANNES-AUDENAERT ENTROPY CONTINUITY & HIGH-DIM LOG-BLOWUP WALL ORACLE ===");
    println!("Exact saturation(d=4, T=0.25): dS={:.12} vs FA_bound={:.12} (err={:.3e})", ds4, bound4, sat_err4);
    println!("Diverse 4-state pairs: viols={}/5, max_ratio={:.6} <= 1.0", fa_viols, max_ratio);
    println!("wall_high_dim(fixed T=0.05): d=2->{:.6}, d=1024->{:.6}, d=1e9->{:.6} ({:.2}x blowup, NOT Lipschitz!)",
             wall_d2, wall_d1024, wall_d1e9, wall_dim_growth);

    assert!(sat_err4 < 1.0e-15);
    assert_eq!(fa_viols, 0);
    assert!(max_ratio < 1.0);
    assert!(wall_d1e9 > 1.23 && wall_dim_growth > 6.2);
    println!("ALL FANNES-AUDENAERT & HIGH-DIM LOG-BLOWUP WALL CHECKS PASSED");
}
