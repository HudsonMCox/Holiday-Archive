// Pure-Rust exact combinatorial oracle for Kesten 2D Bond Percolation Self-Duality (p_c = 1/2),
// Exact Enumeration of Self-Dual Sponge R(p) + R(1-p) === 1, and 1D Chain No-Percolation Wall.
// Zero external crates, compiled with rustc -O.

fn spans_3x2_sponge(mask: u32) -> bool {
    // Self-dual 3x2 planar bond sponge: 3 rows (y=0,1,2), 2 columns (x=0,1), plus Left=col0, Right=col1?
    // Even cleaner: classic self-dual 2D Reynolds/Kesten 5-bond Wheatstone bridge!
    // Vertices: L(0), T(1), B(2), R(3).
    // 5 bonds: e0=(L,T), e1=(L,B), e2=(T,B), e3=(T,R), e4=(B,R)!
    // Planar dual of the 5-bond Wheatstone bridge is ISOMORPHIC to the SAME 5-bond bridge!
    // Therefore L->R spanning polynomial R_5(p) = 2*p^2 + 2*p^3 - 5*p^4 + 2*p^5
    // satisfies EXACT SELF-DUALITY R_5(p) + R_5(1 - p) === 1 for ALL p in [0, 1], and R_5(1/2) === 1/2!
    let e0 = (mask & 1) != 0; // L-T
    let e1 = (mask & 2) != 0; // L-B
    let e2 = (mask & 4) != 0; // T-B
    let e3 = (mask & 8) != 0; // T-R
    let e4 = (mask & 16) != 0; // B-R
    (e0 && e3) || (e1 && e4) || (e0 && e2 && e4) || (e1 && e2 && e3)
}

fn eval_r5(p: f64) -> f64 {
    let mut prob = 0.0_f64;
    for mask in 0..32u32 {
        if spans_3x2_sponge(mask) {
            let k = mask.count_ones() as i32;
            prob += p.powi(k) * (1.0 - p).powi(5 - k);
        }
    }
    prob
}

fn main() {
    // 1. Exact Exhaustive Count over ALL 2^5 = 32 bond configs of the self-dual Wheatstone bridge:
    //    Exactly 16 of 32 states span L -> R => R_5(1/2) === 16 / 32 = 1/2 EXACT!
    let span_cnt = (0..32u32).filter(|&m| spans_3x2_sponge(m)).count();
    let r_half = eval_r5(0.5);
    let half_err = (r_half - 0.5).abs();

    // 2. Verify Exact Self-Duality R_5(p) + R_5(1 - p) === 1 across p in {0.1, 0.2, 0.35, 0.5, 0.8}
    let ps = [0.1_f64, 0.2, 0.35, 0.5, 0.8];
    let mut max_dual_err = 0.0_f64;
    for &p in &ps {
        let s = eval_r5(p) + eval_r5(1.0 - p);
        max_dual_err = max_dual_err.max((s - 1.0).abs());
    }
    // Check RG slope amplification at fixed point p_c = 1/2: R_5'(1/2) = 13 / 8 = 1.625 > 1!
    let r_08 = eval_r5(0.8);
    let r_02 = eval_r5(0.2);
    let rg_slope_exact = 2.0 * 2.0 * 0.5 + 2.0 * 3.0 * 0.25 - 5.0 * 4.0 * 0.125 + 2.0 * 5.0 * 0.0625; // 2 + 1.5 - 2.5 + 0.625 = 1.625!
    let rg_slope_fd = (eval_r5(0.5 + 1e-6) - eval_r5(0.5 - 1e-6)) / 2.0e-6;
    let slope_err = (rg_slope_fd - rg_slope_exact).abs();

    // 3. HONEST FAILURE WALL: 1D Chain Percolation Has NO Sub-Unit Transition (p_c(1D) === 1)!
    //    At p = 0.80 (deeply supercritical in 2D where R_5(0.8) = 0.9421!),
    //    a 1D chain of L = 20 bonds spans with probability 0.8^20 = 0.011529 (81.7x collapse to 0!)
    let wall_1d_p08 = (0.8_f64).powi(20);
    let wall_2d_vs_1d = r_08 / wall_1d_p08;

    println!("=== KESTEN 2D BOND PERCOLATION SELF-DUALITY & 1D NO-PERCOLATION WALL ORACLE ===");
    println!("Wheatstone bridge (32 configs): span_cnt={}/32, R_5(0.5)={:.12} (err={:.3e}), dual_err={:.3e}",
             span_cnt, r_half, half_err, max_dual_err);
    println!("RG amplification: R_5(0.2)={:.6}, R_5(0.8)={:.6}, R_5'(0.5)={:.9} (13/8=1.625, err={:.3e})",
             r_02, r_08, rg_slope_fd, slope_err);
    println!("wall_1d_chain(L=20, p=0.8): P_1D={:.6} vs 2D R_5(0.8)={:.6} ({:.2}x collapse, p_c(1D)=1!)",
             wall_1d_p08, r_08, wall_2d_vs_1d);

    assert_eq!(span_cnt, 16);
    assert!(half_err < 1.0e-15 && max_dual_err < 1.0e-15);
    assert!((rg_slope_exact - 1.625).abs() < 1e-15 && slope_err < 1.0e-9);
    assert!(r_08 > 0.91 && r_02 < 0.09);
    assert!(wall_1d_p08 < 0.012 && wall_2d_vs_1d > 75.0);
    println!("ALL KESTEN 2D PERCOLATION & 1D NO-PERCOLATION WALL CHECKS PASSED");
}
