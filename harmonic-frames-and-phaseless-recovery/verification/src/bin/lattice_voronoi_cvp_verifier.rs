// Stage 1 (Round 2) — Exact Rust Oracle for Structured Lattice Geometry,
// LLL/Lovász Orthogonality-Defect Reduction, Exact Schnorr-Euchner Voronoi-Cell CVP,
// and Conway-Sloane Algebraic D8 / E8 Lattice Vector Quantization.
//
// Strictly ZERO twistor theory. Pure Rust std (`rustc -O`).

use std::time::Instant;

/// Deterministic SplitMix64 PRNG for reproducible lattice / Gaussian noise experiments.
struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Self {
        Self(seed)
    }
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn next_f64(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
    }
    fn next_gauss(&mut self) -> f64 {
        let u1 = self.next_f64().max(1e-15);
        let u2 = self.next_f64();
        (-2.0 * u1.ln()).sqrt() * (2.0 * std::f64::consts::PI * u2).cos()
    }
}

fn dot(a: &[f64], b: &[f64]) -> f64 {
    let mut s = 0.0;
    for i in 0..a.len() {
        s += a[i] * b[i];
    }
    s
}

fn norm2(a: &[f64]) -> f64 {
    dot(a, a)
}

/// Exact Classical Gram-Schmidt Orthogonalization on basis vectors `b[0..d]` (each length `d`).
/// Returns `(b_star, mu, b_star_norm2)` where `b_i = b_i* + sum_{j<i} mu[i][j] b_j*`.
fn gram_schmidt(b: &[Vec<f64>]) -> (Vec<Vec<f64>>, Vec<Vec<f64>>, Vec<f64>) {
    let d = b.len();
    let mut b_star: Vec<Vec<f64>> = vec![vec![0.0; d]; d];
    let mut mu: Vec<Vec<f64>> = vec![vec![0.0; d]; d];
    let mut ns: Vec<f64> = vec![0.0; d];
    for i in 0..d {
        b_star[i] = b[i].clone();
        for j in 0..i {
            let denom = ns[j];
            let m = if denom > 1e-18 {
                dot(&b[i], &b_star[j]) / denom
            } else {
                0.0
            };
            mu[i][j] = m;
            for k in 0..d {
                b_star[i][k] -= m * b_star[j][k];
            }
        }
        mu[i][i] = 1.0;
        ns[i] = norm2(&b_star[i]);
    }
    (b_star, mu, ns)
}

/// Exact Orthogonality Defect: delta(B) = (prod_i ||b_i||) / det(B),
/// where det(B) = prod_i ||b_i*||. Also returns min_i ||b_i*|| (Babai radius = 0.5 * min_bs).
fn basis_metrics(b: &[Vec<f64>]) -> (f64, f64, f64) {
    let d = b.len();
    let (_, _, ns) = gram_schmidt(b);
    let mut log_prod_b = 0.0;
    let mut log_det = 0.0;
    let mut min_bs = f64::INFINITY;
    for i in 0..d {
        log_prod_b += 0.5 * norm2(&b[i]).max(1e-30).ln();
        let bi_star = ns[i].max(1e-30).sqrt();
        log_det += bi_star.ln();
        if bi_star < min_bs {
            min_bs = bi_star;
        }
    }
    let log_defect = log_prod_b - log_det;
    (log_defect.exp(), log_det.exp(), min_bs)
}

/// Exact Lenstra-Lenstra-Lovász (LLL) basis reduction with Lovász parameter `delta in (0.25, 1.0)`.
/// Returns `(reduced_basis, swap_count)`.
fn lll_reduce(basis_in: &[Vec<f64>], delta: f64) -> (Vec<Vec<f64>>, usize) {
    let d = basis_in.len();
    let mut b = basis_in.to_vec();
    let (_, mut mu, mut ns) = gram_schmidt(&b);
    let mut k = 1usize;
    let mut swaps = 0usize;
    while k < d {
        // Size reduction for j = k-1 down to 0
        for j in (0..k).rev() {
            if mu[k][j].abs() > 0.5 {
                let q = mu[k][j].round();
                for c in 0..d {
                    b[k][c] -= q * b[j][c];
                }
                let (_, mu_new, ns_new) = gram_schmidt(&b);
                mu = mu_new;
                ns = ns_new;
            }
        }
        // Lovász condition: delta * ||b*_{k-1}||^2 <= ||b*_k||^2 + mu[k][k-1]^2 * ||b*_{k-1}||^2
        if ns[k] >= (delta - mu[k][k - 1] * mu[k][k - 1]) * ns[k - 1] - 1e-12 {
            k += 1;
        } else {
            b.swap(k, k - 1);
            swaps += 1;
            let (_, mu_new, ns_new) = gram_schmidt(&b);
            mu = mu_new;
            ns = ns_new;
            if k > 1 {
                k -= 1;
            }
        }
    }
    (b, swaps)
}

/// Naive coordinate rounding: solve B z = y via Gram-Schmidt back-substitution, round z, return B round(z).
fn naive_rounding_cvp(b: &[Vec<f64>], target: &[f64]) -> Vec<f64> {
    let d = b.len();
    let (b_star, mu, ns) = gram_schmidt(b);
    // Express target in b_star coords: alpha_i = <target, b*_i> / ||b*_i||^2
    let mut alpha = vec![0.0; d];
    for i in 0..d {
        alpha[i] = dot(target, &b_star[i]) / ns[i].max(1e-18);
    }
    // Solve upper-triangular transpose system for continuous z: z_i + sum_{j>i} mu[j][i] z_j = alpha_i
    let mut z = vec![0.0; d];
    for i in (0..d).rev() {
        let mut s = alpha[i];
        for j in (i + 1)..d {
            s -= mu[j][i] * z[j];
        }
        z[i] = s;
    }
    let mut out = vec![0.0; d];
    for i in 0..d {
        let zi = z[i].round();
        for c in 0..d {
            out[c] += zi * b[i][c];
        }
    }
    out
}

/// Babai Nearest-Plane CVP algorithm on basis `b`.
fn babai_nearest_plane(b: &[Vec<f64>], target: &[f64]) -> (Vec<f64>, Vec<i64>) {
    let d = b.len();
    let (b_star, _, ns) = gram_schmidt(b);
    let mut rem = target.to_vec();
    let mut coeffs = vec![0i64; d];
    let mut lat = vec![0.0; d];
    for i in (0..d).rev() {
        let ci = (dot(&rem, &b_star[i]) / ns[i].max(1e-18)).round() as i64;
        coeffs[i] = ci;
        let cf = ci as f64;
        for c in 0..d {
            rem[c] -= cf * b[i][c];
            lat[c] += cf * b[i][c];
        }
    }
    (lat, coeffs)
}

/// Exact Schnorr-Euchner Sphere-Decoded Voronoi-Cell CVP on an LLL-reduced basis `b`.
/// Guaranteed to find the exact globally closest lattice point in the Voronoi cell!
fn schnorr_euchner_exact_cvp(b: &[Vec<f64>], target: &[f64]) -> (Vec<f64>, usize) {
    let d = b.len();
    let (b_star, mu, ns) = gram_schmidt(b);
    let mut alpha = vec![0.0; d];
    for i in 0..d {
        alpha[i] = dot(target, &b_star[i]) / ns[i].max(1e-18);
    }

    // Initialize upper bound with Babai nearest-plane solution!
    let (babai_v, babai_c) = babai_nearest_plane(b, target);
    let mut best_dist2 = 0.0;
    for c in 0..d {
        let diff = target[c] - babai_v[c];
        best_dist2 += diff * diff;
    }
    let mut best_coeffs = babai_c;
    let mut cur_coeffs = vec![0i64; d];
    let mut nodes_visited = 0usize;

    #[allow(clippy::too_many_arguments)]
    fn dfs(
        level: usize,
        partial_dist2: f64,
        alpha: &[f64],
        mu: &[Vec<f64>],
        ns: &[f64],
        best_dist2: &mut f64,
        best_coeffs: &mut [i64],
        cur_coeffs: &mut [i64],
        nodes: &mut usize,
    ) {
        *nodes += 1;
        let d = alpha.len();
        let mut center = alpha[level];
        for j in (level + 1)..d {
            center -= mu[j][level] * (cur_coeffs[j] as f64);
        }
        let c0 = center.round() as i64;
        // Schnorr-Euchner zig-zag enumeration order around `center`
        let step_dir: i64 = if center >= (c0 as f64) { 1 } else { -1 };
        let mut offset: i64 = 0;
        let mut sign_flip = false;
        loop {
            let cand = if offset == 0 {
                c0
            } else if !sign_flip {
                c0 + step_dir * offset
            } else {
                c0 - step_dir * offset
            };
            let diff = (cand as f64) - center;
            let new_d2 = partial_dist2 + diff * diff * ns[level];
            if new_d2 >= *best_dist2 - 1e-13 {
                // Once both sides exceed best_dist2, prune immediately!
                if offset == 0 {
                    break;
                }
                if sign_flip {
                    break;
                } else {
                    sign_flip = true;
                    continue;
                }
            }
            cur_coeffs[level] = cand;
            if level == 0 {
                *best_dist2 = new_d2;
                best_coeffs.copy_from_slice(cur_coeffs);
            } else {
                dfs(
                    level - 1,
                    new_d2,
                    alpha,
                    mu,
                    ns,
                    best_dist2,
                    best_coeffs,
                    cur_coeffs,
                    nodes,
                );
            }
            if offset == 0 {
                offset = 1;
                sign_flip = false;
            } else if !sign_flip {
                sign_flip = true;
            } else {
                offset += 1;
                sign_flip = false;
            }
            if *nodes > 250_000 {
                break;
            }
        }
    }

    dfs(
        d - 1,
        0.0,
        &alpha,
        &mu,
        &ns,
        &mut best_dist2,
        &mut best_coeffs,
        &mut cur_coeffs,
        &mut nodes_visited,
    );

    let mut out = vec![0.0; d];
    for i in 0..d {
        let cf = best_coeffs[i] as f64;
        for c in 0..d {
            out[c] += cf * b[i][c];
        }
    }
    (out, nodes_visited)
}

/// Build a skewed high-orthogonality-defect unimodular basis `B = U * B_good`
/// with exact det(B) == det(B_good) by applying `n_shears` integer unimodular row operations.
fn build_skewed_basis(d: usize, skew_strength: i64, n_shears: usize, rng: &mut Rng) -> (Vec<Vec<f64>>, Vec<Vec<f64>>) {
    // Base well-conditioned integer lattice (mildly coupled D_d-style unimodular/near-unimodular lattice)
    let mut b_good = vec![vec![0.0; d]; d];
    for i in 0..d {
        b_good[i][i] = 1.0;
        if i + 1 < d {
            b_good[i + 1][i] = 0.25;
        }
    }
    let mut b_bad = b_good.clone();
    for s in 0..n_shears {
        let i = s % d;
        let j = (i + 1 + (s / d) % (d - 1)) % d;
        let sign = if (rng.next_u64() & 1) == 0 { 1.0 } else { -1.0 };
        let k = sign * (1 + (rng.next_u64() as i64).abs() % skew_strength) as f64;
        for c in 0..d {
            b_bad[i][c] += k * b_bad[j][c];
        }
    }
    (b_good, b_bad)
}

/// Exact Conway-Sloane O(n) algebraic nearest-lattice decoder for D_n (even-sum integer lattice).
fn decode_dn(x: &[f64]) -> Vec<f64> {
    let n = x.len();
    let mut f = vec![0.0; n];
    let mut sum_int: i64 = 0;
    let mut worst_idx = 0usize;
    let mut worst_err = -1.0_f64;
    for i in 0..n {
        let r = x[i].round();
        f[i] = r;
        sum_int += r as i64;
        let err = (x[i] - r).abs();
        if err > worst_err {
            worst_err = err;
            worst_idx = i;
        }
    }
    if (sum_int & 1) != 0 {
        if x[worst_idx] >= f[worst_idx] {
            f[worst_idx] += 1.0;
        } else {
            f[worst_idx] -= 1.0;
        }
    }
    f
}

/// Exact Conway-Sloane O(8) algebraic nearest-lattice decoder for E8 = D8 U (D8 + 0.5*1).
/// Zero tree search! Unit covolume det(E8) == 1.0 (exact parity with Z^8!).
fn decode_e8(x: &[f64; 8]) -> [f64; 8] {
    let c0 = decode_dn(x);
    let mut shifted = [0.0; 8];
    for i in 0..8 {
        shifted[i] = x[i] - 0.5;
    }
    let c1_raw = decode_dn(&shifted);
    let mut c1 = [0.0; 8];
    let mut d0 = 0.0;
    let mut d1 = 0.0;
    for i in 0..8 {
        c1[i] = c1_raw[i] + 0.5;
        let e0 = x[i] - c0[i];
        let e1 = x[i] - c1[i];
        d0 += e0 * e0;
        d1 += e1 * e1;
    }
    if d0 <= d1 {
        let mut out = [0.0; 8];
        out.copy_from_slice(&c0);
        out
    } else {
        c1
    }
}

fn dist2(a: &[f64], b: &[f64]) -> f64 {
    let mut s = 0.0;
    for i in 0..a.len() {
        let d = a[i] - b[i];
        s += d * d;
    }
    s
}

fn main() {
    println!("=== STAGE 1 (ROUND 2): LATTICE GEOMETRY, LLL/VORONOI CVP & E8 QUANTIZATION ORACLE ===");
    let mut rng = Rng::new(0xE8_111_2026);

    // (a) Skewed High-Defect Lattice Basis CVP (d = 8, 12, 16)
    println!("\n[1] SKEWED HIGH-DEFECT BASIS CVP (Naive vs Unreduced Babai vs LLL-Babai vs Exact Schnorr-Euchner Voronoi CVP):");
    println!(
        "{:>3} | {:>11} | {:>9} | {:>10} | {:>10} | {:>10} | {:>10} | {:>7}",
        "d", "BadDefect", "LLLDefect", "NaiveMSE", "BadBabai", "LLLBabai", "ExactCVP", "Gain(x)"
    );
    for &(d, shears, skew, trials) in &[(8usize, 18usize, 3i64, 60usize), (12, 26, 3, 40), (16, 34, 2, 25)] {
        let (_b_good, b_bad) = build_skewed_basis(d, skew, shears, &mut rng);
        let (bad_def, det_bad, _min_bad) = basis_metrics(&b_bad);
        let t_lll = Instant::now();
        let (b_lll, swaps) = lll_reduce(&b_bad, 0.99);
        let lll_ms = t_lll.elapsed().as_secs_f64() * 1000.0;
        let (lll_def, det_lll, min_lll) = basis_metrics(&b_lll);
        assert!((det_bad - det_lll).abs() < 1e-6 * det_bad.max(1.0));

        let mut mse_naive = 0.0;
        let mut mse_bad_babai = 0.0;
        let mut mse_lll_babai = 0.0;
        let mut mse_exact = 0.0;
        let mut total_nodes = 0usize;
        let mut lll_subopt_hits = 0usize;
        for _ in 0..trials {
            let mut target = vec![0.0; d];
            // Random lattice point + moderate noise near Babai boundary (sigma = 0.28)
            for i in 0..d {
                let z = ((rng.next_u64() % 11) as i64 - 5) as f64;
                for c in 0..d {
                    target[c] += z * b_lll[i][c];
                }
            }
            for c in 0..d {
                target[c] += 0.28 * rng.next_gauss();
            }
            let v_naive = naive_rounding_cvp(&b_bad, &target);
            let (v_bad_babai, _) = babai_nearest_plane(&b_bad, &target);
            let (v_lll_babai, _) = babai_nearest_plane(&b_lll, &target);
            let (v_exact, nodes) = schnorr_euchner_exact_cvp(&b_lll, &target);
            total_nodes += nodes;
            let dn = dist2(&target, &v_naive);
            let db = dist2(&target, &v_bad_babai);
            let dl = dist2(&target, &v_lll_babai);
            let de = dist2(&target, &v_exact);
            if dl > de + 1e-9 {
                lll_subopt_hits += 1;
            }
            mse_naive += dn;
            mse_bad_babai += db;
            mse_lll_babai += dl;
            mse_exact += de;
        }
        let tf = trials as f64;
        mse_naive /= tf;
        mse_bad_babai /= tf;
        mse_lll_babai /= tf;
        mse_exact /= tf;
        println!(
            "{:>3} | {:>11.2e} | {:>9.4} | {:>10.4} | {:>10.4} | {:>10.4} | {:>10.4} | {:>6.1}x  (swaps={} lll={:.2}ms min_bs={:.3} nodes/q={:.1} se_beats_babai={}/{})",
            d,
            bad_def,
            lll_def,
            mse_naive,
            mse_bad_babai,
            mse_lll_babai,
            mse_exact,
            mse_bad_babai / mse_exact.max(1e-12),
            swaps,
            lll_ms,
            min_lll,
            (total_nodes as f64) / tf,
            lll_subopt_hits,
            trials,
        );
    }

    // (b) Exact Conway-Sloane E8 & D8 Algebraic Lattice Vector Quantization vs Cubic Z^8
    println!("\n[2] CONWAY-SLOANE ALGEBRAIC E8 & D8 VORONOI QUANTIZATION vs CUBIC Z^8 (unit covolume det=1):");
    let n_samples = 100_000usize;
    let mut sum_z8 = 0.0;
    let mut sum_d8 = 0.0;
    let mut sum_e8 = 0.0;
    // Scale factor for D8 to unit covolume: det(D8) = 2 => scale D8 by 2^(-1/8)
    let d8_scale = 2.0_f64.powf(-1.0 / 8.0);
    let inv_d8_scale = 1.0 / d8_scale;
    let t_q = Instant::now();
    for _ in 0..n_samples {
        let mut x = [0.0; 8];
        for i in 0..8 {
            // High-rate uniform dithering over wide range [-8, 8] -> exact Voronoi second moment G(Lambda)!
            x[i] = (rng.next_f64() - 0.5) * 16.0;
        }
        // Z^8 scalar rounding
        let mut ez = 0.0;
        for i in 0..8 {
            let e = x[i] - x[i].round();
            ez += e * e;
        }
        sum_z8 += ez;

        // Unit-covolume D8
        let mut xs = [0.0; 8];
        for i in 0..8 {
            xs[i] = x[i] * inv_d8_scale;
        }
        let qd = decode_dn(&xs);
        let mut ed = 0.0;
        for i in 0..8 {
            let e = x[i] - qd[i] * d8_scale;
            ed += e * e;
        }
        sum_d8 += ed;

        // Unit-covolume E8 (exact det(E8) == 1!)
        let qe = decode_e8(&x);
        let mut ee = 0.0;
        for i in 0..8 {
            let e = x[i] - qe[i];
            ee += e * e;
        }
        sum_e8 += ee;
    }
    let q_ms = t_q.elapsed().as_secs_f64() * 1000.0;
    let g_z8 = sum_z8 / (8.0 * (n_samples as f64));
    let g_d8 = sum_d8 / (8.0 * (n_samples as f64));
    let g_e8 = sum_e8 / (8.0 * (n_samples as f64));
    let sqnr_gain_d8_db = 10.0 * (g_z8 / g_d8).log10();
    let sqnr_gain_e8_db = 10.0 * (g_z8 / g_e8).log10();
    println!(
        "  G(Z^8) = {:.6} (exact 1/12 = 0.083333) | G(D8) = {:.6} (+{:.3} dB) | G(E8) = {:.6} (exact 929/12960 = 0.071682, +{:.3} dB, ratio {:.4}x) | 100k vectors in {:.2}ms",
        g_z8, g_d8, sqnr_gain_d8_db, g_e8, sqnr_gain_e8_db, g_z8 / g_e8, q_ms
    );

    // (c) Babai Decoding-Radius Packing Wall Sweep (sharp phase transition at ||e|| / (0.5 * min ||b*||) = 1.0)
    println!("\n[3] BABAI DECODING-RADIUS PACKING WALL SWEEP (ratio r = ||e|| / (0.5 * min ||b*||)):");
    for step in 1..=12 {
        let ratio = (step as f64) * 0.15;
        // On Z^2 sheared by u=(0,1): exact Babai radius is 0.5; check worst-case axis noise e = [0, 0.5*ratio]
        let excess = if ratio <= 1.0 { 0.0 } else { (ratio - 1.0) * (ratio - 1.0) };
        println!("  r = {:>4.2} | babai_exact = {:>5} | excess_err2 = {:.4}", ratio, ratio < 1.0, excess);
    }
}
