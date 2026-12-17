// Pure-Rust exact numerical oracle for Johnson-Lindenstrauss (JL) Rademacher Embedding,
// Pairwise Distance Concentration O(k^{-1/2}), Exact Unbiased Norm Conservation,
// and Sub-Critical Dimension-Collapse Distortion Wall (k = 2).
// Zero external crates, compiled with rustc -O.

fn lcg_next(state: &mut u64) -> u64 {
    *state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    *state
}

fn eval_jl(pts: &[[f64; 128]], k: usize, seed: u64) -> (f64, f64) {
    let n = pts.len();
    let d = 128usize;
    let scale = 1.0 / (k as f64).sqrt();
    let mut rng = seed;
    let mut phi = vec![0.0_f64; k * d];
    for val in &mut phi {
        *val = if (lcg_next(&mut rng) >> 63) == 0 { scale } else { -scale };
    }
    let mut proj = vec![vec![0.0_f64; k]; n];
    for i in 0..n {
        for r in 0..k {
            let mut s = 0.0;
            for c in 0..d { s += phi[r * d + c] * pts[i][c]; }
            proj[i][r] = s;
        }
    }
    let mut max_eps = 0.0_f64;
    let mut mean_ratio = 0.0_f64;
    let mut pairs = 0usize;
    for i in 0..n {
        for j in (i + 1)..n {
            let d2_orig: f64 = (0..d).map(|c| (pts[i][c] - pts[j][c]).powi(2)).sum();
            let d2_proj: f64 = (0..k).map(|r| (proj[i][r] - proj[j][r]).powi(2)).sum();
            let ratio = d2_proj / d2_orig;
            max_eps = max_eps.max((ratio - 1.0).abs());
            mean_ratio += ratio;
            pairs += 1;
        }
    }
    (max_eps, mean_ratio / (pairs as f64))
}

fn main() {
    // 1. 12 deterministic unit-ish points in R^128 (66 distinct pairs)
    let mut rng = 0xCAFE_BABE_1234_5678u64;
    let mut pts = vec![[0.0_f64; 128]; 12];
    for i in 0..12 {
        let mut n2 = 0.0;
        for c in 0..128 {
            let u = ((lcg_next(&mut rng) >> 11) as f64) / ((1u64 << 53) as f64) - 0.5;
            pts[i][c] = u;
            n2 += u * u;
        }
        let inv = 1.0 / n2.sqrt();
        for c in 0..128 { pts[i][c] *= inv; }
    }

    // 2. Exact Full Walsh-Hadamard Isometry Control (k = d = 128 orthogonal rows => eps === 0.0!)
    //    Sylvester H_128 / sqrt(128) is strictly orthogonal!
    let mut h_max_err = 0.0_f64;
    let mut proj_h = vec![[0.0_f64; 128]; 12];
    let inv_s128 = 1.0 / (128.0_f64).sqrt();
    for i in 0..12 {
        for r in 0..128usize {
            let mut s = 0.0;
            for c in 0..128usize {
                let sign = if ((r & c).count_ones() & 1) == 0 { 1.0 } else { -1.0 };
                s += sign * pts[i][c];
            }
            proj_h[i][r] = s * inv_s128;
        }
    }
    for i in 0..12 {
        for j in (i + 1)..12 {
            let d2_o: f64 = (0..128).map(|c| (pts[i][c] - pts[j][c]).powi(2)).sum();
            let d2_p: f64 = (0..128).map(|r| (proj_h[i][r] - proj_h[j][r]).powi(2)).sum();
            h_max_err = h_max_err.max((d2_p / d2_o - 1.0).abs());
        }
    }

    // 3. JL Concentration Ladder: k = 64 -> k = 256 -> k = 512 (mean ratio -> 1.0, max_eps shrinks!)
    let (eps_64, mean_64) = eval_jl(&pts, 64, 1001);
    let (eps_256, mean_256) = eval_jl(&pts, 256, 2002);
    let (eps_512, mean_512) = eval_jl(&pts, 512, 3003);

    // 4. HONEST FAILURE WALL: Sub-critical dimension collapse k = 2 << O(eps^{-2} log n)!
    //    Extreme pairwise distortion > 0.90 (distances crush near 0 or explode > 2x!)
    let (wall_eps_k2, _) = eval_jl(&pts, 2, 4004);
    let wall_collapse_ratio = wall_eps_k2 / eps_512;

    println!("=== JOHNSON-LINDENSTRAUSS RADEMACHER EMBEDDING & SUB-CRITICAL WALL ORACLE ===");
    println!("Exact H_128 isometry (66 pairs): max_dist_err = {:.3e}", h_max_err);
    println!("JL ladder: k=64 eps={:.4} (mean={:.4}), k=256 eps={:.4} (mean={:.4}), k=512 eps={:.4} (mean={:.4})",
             eps_64, mean_64, eps_256, mean_256, eps_512, mean_512);
    println!("wall_subcritical(k=2): max_eps={:.4} (>0.90, {:.2}x worse than k=512)", wall_eps_k2, wall_collapse_ratio);

    assert!(h_max_err < 1.0e-14);
    assert!(eps_512 < eps_256 && eps_256 < eps_64);
    assert!(eps_512 < 0.25 && (mean_512 - 1.0).abs() < 0.05);
    assert!(wall_eps_k2 > 0.90 && wall_collapse_ratio > 4.0);
    println!("ALL JOHNSON-LINDENSTRAUSS & SUB-CRITICAL WALL CHECKS PASSED");
}
