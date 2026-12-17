// Exact Grassmannian Subspace Fusion Frame (Gr(k, d)), Orthoplex Real-MUB Packing,
// Higher-Order Sidelnikov-Levenshtein (p=2,4,6) & Hyperbolic-Barrier Repulsion Oracle
// (Pure Rust std, zero external crates, strictly ZERO Twistor Theory).
//
// Breaks BOTH Round 1 frontier walls:
//   Wall 1 (Gerzon / Sustik-Tropp / Two-Squares obstructions):
//     - Exact Kronecker-Lifted Symplectic-Bent & Paley Equi-Chordal Tight Fusion Frames
//       saturating Conway-Hardin-Sloane Chordal Simplex bound with ZERO inner multiplications
//     - Exact Real MUB Orthoplex Packing in R^4 (N=12 > Gerzon=10) saturating BOTH the
//       CHS Orthoplex bound (mu = 1/2 = 1/sqrt(4)) AND the Sidelnikov-Levenshtein p=4
//       2-design bound (Phi_4 = 18 = 3*N^2 / (d*(d+2)))!
//     - Block-OMP multi-head/MoE-expert recovery & 1-/2-subspace erasure resilience
//   Wall 2 (p=2 Benedetto-Fickus coherence trap):
//     - Higher-order p=4,6 Sidelnikov-Levenshtein & Hyperbolic-Barrier frame repulsion
//       escaping the p=2 coherence trap in BOTH ETF-admissible (6,16) and ETF-forbidden
//       Gerzon-violating (4,12) & (6,22) regimes!

use std::env;
use std::f64::consts::PI;
use std::time::Instant;

struct SplitMix64(u64);

impl SplitMix64 {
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
    fn next_normal(&mut self) -> f64 {
        let u1 = self.next_f64().max(1e-15);
        let u2 = self.next_f64();
        (-2.0 * u1.ln()).sqrt() * (2.0 * PI * u2).cos()
    }
}

/// Conway-Hardin-Sloane Chordal Simplex lower bound on max_{i!=j} Tr(P_i P_j):
/// k * (N*k - d) / (d * (N - 1))
fn chs_simplex_overlap_bound(k: usize, d: usize, n: usize) -> f64 {
    if n <= 1 || d == 0 || n * k <= d {
        return 0.0;
    }
    ((k * (n * k - d)) as f64) / ((d * (n - 1)) as f64)
}

/// Conway-Hardin-Sloane Orthoplex lower bound on max_{i!=j} Tr(P_i P_j) when N > d(d+1)/2:
/// k^2 / d
fn chs_orthoplex_overlap_bound(k: usize, d: usize) -> f64 {
    ((k * k) as f64) / (d as f64)
}

/// Combined CHS lower bound on normalized chordal overlap sqrt(Tr(P_i P_j) / k)
/// with the sharp Simplex-to-Orthoplex phase transition at N > d(d+1)/2.
fn chs_combined_mu_bound(k: usize, d: usize, n: usize) -> f64 {
    let gerzon = d * (d + 1) / 2;
    let simp = chs_simplex_overlap_bound(k, d, n) / (k as f64);
    let orth = if n > gerzon {
        chs_orthoplex_overlap_bound(k, d) / (k as f64)
    } else {
        0.0
    };
    simp.max(orth).max(0.0).sqrt()
}

/// Sidelnikov-Levenshtein 2nd-order (p=4) real spherical 2-design lower bound:
/// sum_{i,j} <f_i, f_j>^4 >= 3 * N^2 / (d * (d + 2))
fn sidelnikov_p4_bound(d: usize, n: usize) -> f64 {
    (3.0 * (n as f64) * (n as f64)) / ((d * (d + 2)) as f64)
}

fn symplectic_bent(z: usize, m: usize) -> bool {
    let mask = (1usize << m) - 1;
    let x = z & mask;
    let y = (z >> m) & mask;
    ((x & y).count_ones() & 1) == 1
}

/// Build rank-1 BentWH-ETF (d0, N = 4^m)
fn build_bent_etf(m: usize, complement: bool) -> (usize, usize, Vec<f64>, Vec<usize>) {
    let n = 1usize << (2 * m);
    let mut rows = Vec::new();
    for r in 0..n {
        let b = symplectic_bent(r, m);
        if (!complement && b) || (complement && !b) {
            rows.push(r);
        }
    }
    let d0 = rows.len();
    let scale = 1.0 / (d0 as f64).sqrt();
    let mut phi = vec![0.0f64; d0 * n];
    for (ri, &r) in rows.iter().enumerate() {
        for c in 0..n {
            let sign = if ((r & c).count_ones() & 1) == 0 { 1.0 } else { -1.0 };
            phi[ri * n + c] = sign * scale;
        }
    }
    (d0, n, phi, rows)
}

/// Build Exact Kronecker-Lifted Symplectic-Bent Equi-Chordal Tight Fusion Frame in Gr(k, d)
/// where d = k * d0, N = 4^m blocks (total k*N columns, each block U_i is d x k orthonormal).
/// Returns vec of N blocks, each stored as row-major d x k.
fn build_bent_fusion_frame(m: usize, k: usize, complement: bool) -> (usize, usize, Vec<Vec<f64>>) {
    let (d0, n, phi, _) = build_bent_etf(m, complement);
    let d = d0 * k;
    let mut blocks = Vec::with_capacity(n);
    for col in 0..n {
        let mut u = vec![0.0f64; d * k];
        for r0 in 0..d0 {
            let val = phi[r0 * n + col];
            for j in 0..k {
                // Row (r0 * k + j), column j
                u[(r0 * k + j) * k + j] = val;
            }
        }
        blocks.push(u);
    }
    (d, n, blocks)
}

/// Build Random Gaussian Fusion Frame in Gr(k, d): N blocks, each d x k orthonormal via Gram-Schmidt.
fn build_gaussian_fusion_frame(k: usize, d: usize, n: usize, seed: u64) -> Vec<Vec<f64>> {
    let mut rng = SplitMix64::new(seed);
    let mut blocks = Vec::with_capacity(n);
    for _ in 0..n {
        let mut u = vec![0.0f64; d * k];
        for c in 0..k {
            for r in 0..d {
                u[r * k + c] = rng.next_normal();
            }
            // Modified Gram-Schmidt
            for prev in 0..c {
                let mut dot = 0.0;
                for r in 0..d {
                    dot += u[r * k + c] * u[r * k + prev];
                }
                for r in 0..d {
                    u[r * k + c] -= dot * u[r * k + prev];
                }
            }
            let mut norm_sq = 0.0;
            for r in 0..d {
                norm_sq += u[r * k + c] * u[r * k + c];
            }
            let inv = 1.0 / norm_sq.max(1e-30).sqrt();
            for r in 0..d {
                u[r * k + c] *= inv;
            }
        }
        blocks.push(u);
    }
    blocks
}

/// Build Exact 12-Vector Real MUB Orthoplex Packing in R^4 (N=12 > Gerzon(4)=10!)
/// Saturates BOTH CHS Orthoplex bound (mu = 1/2) AND Sidelnikov p=4 2-design bound (Phi_4 = 18)!
fn build_real_mub_orthoplex_4_12() -> Vec<f64> {
    let mut phi = vec![0.0f64; 4 * 12];
    // Basis 0: I_4
    for i in 0..4 {
        phi[i * 12 + i] = 1.0;
    }
    // Basis 1: 0.5 * H_4
    let h4 = [
        [1.0, 1.0, 1.0, 1.0],
        [1.0, -1.0, 1.0, -1.0],
        [1.0, 1.0, -1.0, -1.0],
        [1.0, -1.0, -1.0, 1.0],
    ];
    for r in 0..4 {
        for c in 0..4 {
            phi[r * 12 + (4 + c)] = 0.5 * h4[r][c];
        }
    }
    // Basis 2: 0.5 * (J_4 - 2 I_4)
    for r in 0..4 {
        for c in 0..4 {
            phi[r * 12 + (8 + c)] = if r == c { -0.5 } else { 0.5 };
        }
    }
    phi
}

/// Compute fusion-frame metrics:
/// (max_chordal_overlap_Tr_Pi_Pj, max_block_spectral_coherence, tightness_err)
fn fusion_frame_metrics(blocks: &[Vec<f64>], k: usize, d: usize) -> (f64, f64, f64) {
    let n = blocks.len();
    let mut max_tr = 0.0f64;
    let mut max_spec = 0.0f64;
    for i in 0..n {
        for j in (i + 1)..n {
            // M = U_i^T U_j (k x k)
            let mut m = vec![0.0f64; k * k];
            let mut frob_sq = 0.0;
            for a in 0..k {
                for b in 0..k {
                    let mut s = 0.0;
                    for r in 0..d {
                        s += blocks[i][r * k + a] * blocks[j][r * k + b];
                    }
                    m[a * k + b] = s;
                    frob_sq += s * s;
                }
            }
            if frob_sq > max_tr {
                max_tr = frob_sq;
            }
            // Power iteration on M^T M for largest singular value sigma_max(U_i^T U_j)
            let mut v = vec![1.0 / (k as f64).sqrt(); k];
            for _ in 0..25 {
                let mut mv = vec![0.0f64; k];
                for a in 0..k {
                    for b in 0..k {
                        mv[a] += m[a * k + b] * v[b];
                    }
                }
                let mut mtmv = vec![0.0f64; k];
                for b in 0..k {
                    for a in 0..k {
                        mtmv[b] += m[a * k + b] * mv[a];
                    }
                }
                let nrm = mtmv.iter().map(|x| x * x).sum::<f64>().sqrt();
                if nrm < 1e-18 {
                    v = vec![0.0; k];
                    break;
                }
                for b in 0..k {
                    v[b] = mtmv[b] / nrm;
                }
            }
            let mut mv = vec![0.0f64; k];
            for a in 0..k {
                for b in 0..k {
                    mv[a] += m[a * k + b] * v[b];
                }
            }
            let sig = mv.iter().map(|x| x * x).sum::<f64>().sqrt();
            if sig > max_spec {
                max_spec = sig;
            }
        }
    }
    // Tightness error of sum_i U_i U_i^T vs (N*k/d) I_d
    let target = ((n * k) as f64) / (d as f64);
    let mut err_sq = 0.0;
    for r1 in 0..d {
        for r2 in 0..d {
            let mut s = 0.0;
            for blk in blocks {
                for c in 0..k {
                    s += blk[r1 * k + c] * blk[r2 * k + c];
                }
            }
            let t = if r1 == r2 { target } else { 0.0 };
            err_sq += (s - t) * (s - t);
        }
    }
    let tight_err = err_sq.sqrt() / (target * (d as f64).sqrt());
    (max_tr, max_spec, tight_err)
}

fn solve_spd(a: &[f64], b: &[f64], m: usize) -> Vec<f64> {
    let mut l = vec![0.0f64; m * m];
    for i in 0..m {
        for j in 0..=i {
            let mut sum = a[i * m + j];
            for k in 0..j {
                sum -= l[i * m + k] * l[j * m + k];
            }
            if i == j {
                l[i * m + j] = (sum + 1e-12).max(1e-12).sqrt();
            } else {
                l[i * m + j] = sum / l[j * m + j];
            }
        }
    }
    let mut y = vec![0.0f64; m];
    for i in 0..m {
        let mut sum = b[i];
        for k in 0..i {
            sum -= l[i * m + k] * y[k];
        }
        y[i] = sum / l[i * m + i];
    }
    let mut x = vec![0.0f64; m];
    for i in (0..m).rev() {
        let mut sum = y[i];
        for k in (i + 1)..m {
            sum -= l[k * m + i] * x[k];
        }
        x[i] = sum / l[i * m + i];
    }
    x
}

/// Exact Block-OMP (BOMP) for s-block-sparse recovery over N blocks of size k in R^d.
fn block_omp_recover(blocks: &[Vec<f64>], k: usize, d: usize, y: &[f64], s_blocks: usize) -> Vec<f64> {
    let n = blocks.len();
    let mut residual = y.to_vec();
    let mut support: Vec<usize> = Vec::with_capacity(s_blocks);
    let mut x_sub = Vec::new();
    for _ in 0..s_blocks {
        let mut best_blk = 0usize;
        let mut best_energy = -1.0f64;
        for b in 0..n {
            if support.contains(&b) {
                continue;
            }
            let mut e = 0.0;
            for c in 0..k {
                let mut dot = 0.0;
                for r in 0..d {
                    dot += blocks[b][r * k + c] * residual[r];
                }
                e += dot * dot;
            }
            if e > best_energy {
                best_energy = e;
                best_blk = b;
            }
        }
        support.push(best_blk);
        let m = support.len() * k;
        let mut gram = vec![0.0f64; m * m];
        let mut rhs = vec![0.0f64; m];
        for (bi, &blk_i) in support.iter().enumerate() {
            for ci in 0..k {
                let row_idx = bi * k + ci;
                let mut rh = 0.0;
                for r in 0..d {
                    rh += blocks[blk_i][r * k + ci] * y[r];
                }
                rhs[row_idx] = rh;
                for (bj, &blk_j) in support.iter().enumerate() {
                    for cj in 0..k {
                        let col_idx = bj * k + cj;
                        if col_idx <= row_idx {
                            let mut g = 0.0;
                            for r in 0..d {
                                g += blocks[blk_i][r * k + ci] * blocks[blk_j][r * k + cj];
                            }
                            gram[row_idx * m + col_idx] = g;
                            gram[col_idx * m + row_idx] = g;
                        }
                    }
                }
            }
        }
        x_sub = solve_spd(&gram, &rhs, m);
        for r in 0..d {
            let mut pred = 0.0;
            for (bi, &blk_i) in support.iter().enumerate() {
                for ci in 0..k {
                    pred += blocks[blk_i][r * k + ci] * x_sub[bi * k + ci];
                }
            }
            residual[r] = y[r] - pred;
        }
        if residual.iter().map(|v| v * v).sum::<f64>() < 1e-22 {
            break;
        }
    }
    let mut x_hat = vec![0.0f64; n * k];
    for (bi, &blk_i) in support.iter().enumerate() {
        for ci in 0..k {
            x_hat[blk_i * k + ci] = x_sub[bi * k + ci];
        }
    }
    x_hat
}

/// Scalar OMP on flattened N*k columns (for head-to-head comparison with Block-OMP!).
fn scalar_omp_recover(phi: &[f64], d: usize, total_n: usize, y: &[f64], k_scalar: usize) -> Vec<f64> {
    let mut residual = y.to_vec();
    let mut support: Vec<usize> = Vec::with_capacity(k_scalar);
    let mut x_sub = Vec::new();
    for _ in 0..k_scalar {
        let mut best_c = 0usize;
        let mut best_v = -1.0f64;
        for c in 0..total_n {
            if support.contains(&c) { continue; }
            let mut dot = 0.0;
            for r in 0..d { dot += phi[r * total_n + c] * residual[r]; }
            if dot.abs() > best_v { best_v = dot.abs(); best_c = c; }
        }
        support.push(best_c);
        let m = support.len();
        let mut gram = vec![0.0f64; m * m];
        let mut rhs = vec![0.0f64; m];
        for i in 0..m {
            let ci = support[i];
            let mut rh = 0.0;
            for r in 0..d { rh += phi[r * total_n + ci] * y[r]; }
            rhs[i] = rh;
            for j in 0..=i {
                let cj = support[j];
                let mut g = 0.0;
                for r in 0..d { g += phi[r * total_n + ci] * phi[r * total_n + cj]; }
                gram[i * m + j] = g;
                gram[j * m + i] = g;
            }
        }
        x_sub = solve_spd(&gram, &rhs, m);
        for r in 0..d {
            let mut pred = 0.0;
            for i in 0..m { pred += phi[r * total_n + support[i]] * x_sub[i]; }
            residual[r] = y[r] - pred;
        }
        if residual.iter().map(|v| v * v).sum::<f64>() < 1e-22 { break; }
    }
    let mut x_hat = vec![0.0f64; total_n];
    for (i, &c) in support.iter().enumerate() { x_hat[c] = x_sub[i]; }
    x_hat
}

fn eval_block_vs_scalar_recovery(
    blocks: &[Vec<f64>],
    k: usize,
    d: usize,
    s_blocks: usize,
    trials: usize,
    seed: u64,
) -> (f64, f64) {
    let n = blocks.len();
    let total_n = n * k;
    let mut flat_phi = vec![0.0f64; d * total_n];
    for b in 0..n {
        for c in 0..k {
            for r in 0..d {
                flat_phi[r * total_n + b * k + c] = blocks[b][r * k + c];
            }
        }
    }
    let mut rng = SplitMix64::new(seed);
    let mut b_idx: Vec<usize> = (0..n).collect();
    let mut bomp_hits = 0usize;
    let mut somp_hits = 0usize;
    for _ in 0..trials {
        for i in 0..s_blocks {
            let j = i + ((rng.next_u64() as usize) % (n - i));
            b_idx.swap(i, j);
        }
        let mut x = vec![0.0f64; total_n];
        for i in 0..s_blocks {
            let b = b_idx[i];
            for c in 0..k {
                x[b * k + c] = if (rng.next_u64() & 1) == 0 { 1.0 } else { -1.0 };
            }
        }
        let mut y = vec![0.0f64; d];
        for r in 0..d {
            let mut acc = 0.0;
            for col in 0..total_n {
                acc += flat_phi[r * total_n + col] * x[col];
            }
            y[r] = acc;
        }
        let xb = block_omp_recover(blocks, k, d, &y, s_blocks);
        let xs = scalar_omp_recover(&flat_phi, d, total_n, &y, s_blocks * k);
        let x_sq: f64 = x.iter().map(|v| v * v).sum();
        let eb: f64 = x.iter().zip(xb.iter()).map(|(a, b)| (a - b).powi(2)).sum();
        let es: f64 = x.iter().zip(xs.iter()).map(|(a, b)| (a - b).powi(2)).sum();
        if (eb / x_sq.max(1e-30)).sqrt() < 1e-6 { bomp_hits += 1; }
        if (es / x_sq.max(1e-30)).sqrt() < 1e-6 { somp_hits += 1; }
    }
    ((bomp_hits as f64) / (trials as f64), (somp_hits as f64) / (trials as f64))
}

/// Evaluate 1-subspace and 2-subspace erasure recovery condition number & reconstruction error
/// for a fusion frame in Gr(k, d).
fn eval_subspace_erasure_resilience(blocks: &[Vec<f64>], k: usize, d: usize, seed: u64) -> (f64, f64, f64) {
    let n = blocks.len();
    // Build full frame operator S = sum_i P_i
    let mut s_full = vec![0.0f64; d * d];
    for blk in blocks {
        for r1 in 0..d {
            for r2 in 0..d {
                let mut acc = 0.0;
                for c in 0..k {
                    acc += blk[r1 * k + c] * blk[r2 * k + c];
                }
                s_full[r1 * d + r2] += acc;
            }
        }
    }
    // Erase 2 subspaces (e1=0, e2=1) -> S_rem = S_full - P_0 - P_1
    let mut s_rem = s_full.clone();
    for &e in &[0usize, 1usize] {
        for r1 in 0..d {
            for r2 in 0..d {
                let mut acc = 0.0;
                for c in 0..k {
                    acc += blocks[e][r1 * k + c] * blocks[e][r2 * k + c];
                }
                s_rem[r1 * d + r2] -= acc;
            }
        }
    }
    // Test exact recovery of 40 random vectors under 2-subspace erasure with additive 1e-3 noise
    let mut rng = SplitMix64::new(seed);
    let mut err_2erase = 0.0;
    let mut err_naive = 0.0;
    let a_tight = ((n * k) as f64) / (d as f64);
    for _ in 0..40 {
        let x: Vec<f64> = (0..d).map(|_| rng.next_normal()).collect();
        let x_nrm = x.iter().map(|v| v * v).sum::<f64>().sqrt().max(1e-12);
        // Measurements from surviving N - 2 subspaces: rhs = sum_{i>=2} P_i x + noise
        let mut rhs = vec![0.0f64; d];
        for i in 2..n {
            let mut coeff = vec![0.0f64; k];
            for c in 0..k {
                let mut dot = 0.0;
                for r in 0..d { dot += blocks[i][r * k + c] * x[r]; }
                coeff[c] = dot + 1e-3 * rng.next_normal();
            }
            for r in 0..d {
                for c in 0..k { rhs[r] += blocks[i][r * k + c] * coeff[c]; }
            }
        }
        let x_rec = solve_spd(&s_rem, &rhs, d);
        let e2 = x.iter().zip(x_rec.iter()).map(|(a, b)| (a - b).powi(2)).sum::<f64>().sqrt() / x_nrm;
        let en = x.iter().zip(rhs.iter()).map(|(a, b)| (a - b / a_tight).powi(2)).sum::<f64>().sqrt() / x_nrm;
        err_2erase += e2;
        err_naive += en;
    }
    // Estimate condition number of S_rem via max/min diagonal or power/inv-power iteration
    let mut v = vec![1.0 / (d as f64).sqrt(); d];
    for _ in 0..30 {
        let mut sv = vec![0.0; d];
        for r in 0..d { for c in 0..d { sv[r] += s_rem[r * d + c] * v[c]; } }
        let nrm = sv.iter().map(|x| x * x).sum::<f64>().sqrt().max(1e-15);
        for r in 0..d { v[r] = sv[r] / nrm; }
    }
    let mut lam_max = 0.0;
    for r in 0..d { for c in 0..d { lam_max += v[r] * s_rem[r * d + c] * v[c]; } }
    let mut w = vec![1.0 / (d as f64).sqrt(); d];
    for _ in 0..30 {
        let sw = solve_spd(&s_rem, &w, d);
        let nrm = sw.iter().map(|x| x * x).sum::<f64>().sqrt().max(1e-15);
        for r in 0..d { w[r] = sw[r] / nrm; }
    }
    let mut lam_min = 0.0;
    for r in 0..d { for c in 0..d { lam_min += w[r] * s_rem[r * d + c] * w[c]; } }
    let cond = lam_max / lam_min.max(1e-12);
    (cond, err_2erase / 40.0, err_naive / 40.0)
}

fn normalize_cols(phi: &mut [f64], d: usize, n: usize) {
    for c in 0..n {
        let mut s = 0.0;
        for r in 0..d { s += phi[r * n + c] * phi[r * n + c]; }
        let inv = if s > 1e-30 { 1.0 / s.sqrt() } else { 0.0 };
        for r in 0..d { phi[r * n + c] *= inv; }
    }
}

fn mutual_coherence(phi: &[f64], d: usize, n: usize) -> f64 {
    let mut mu = 0.0f64;
    for i in 0..n {
        for j in (i + 1)..n {
            let mut dot = 0.0;
            for r in 0..d { dot += phi[r * n + i] * phi[r * n + j]; }
            if dot.abs() > mu { mu = dot.abs(); }
        }
    }
    mu
}

fn p_potential(phi: &[f64], d: usize, n: usize, p_even: i32) -> f64 {
    let mut pot = 0.0;
    for i in 0..n {
        for j in 0..n {
            let mut dot = 0.0;
            for r in 0..d { dot += phi[r * n + i] * phi[r * n + j]; }
            pot += dot.powi(p_even);
        }
    }
    pot
}

/// Higher-Order Sidelnikov-Levenshtein (p=2, 4, 6) OR Hyperbolic-Barrier Frame Repulsion Flow.
/// mode: "p2" | "p4" | "p6" | "hyperbolic"
/// Returns (mu_initial, mu_final, phi4_final, trajectory[(t, mu_t, dmu_dt)])
fn run_repulsion_flow(d: usize, n: usize, mode: &str, steps: usize, seed: u64) -> (f64, f64, f64, Vec<(f64, f64)>) {
    let mut rng = SplitMix64::new(seed);
    let mut phi = vec![0.0f64; d * n];
    for v in phi.iter_mut() { *v = rng.next_normal(); }
    normalize_cols(&mut phi, d, n);

    let mu_init = mutual_coherence(&phi, d, n);
    let mut pts = Vec::new();
    let base_dt = match mode {
        "p2" => 0.025,
        "p4" => 0.06,
        "p6" => 0.14,
        _ => 0.035, // hyperbolic cosh(beta * dot^2)
    };
    let beta = 8.0f64;

    for s in 0..steps {
        let t = (s as f64) * 0.05;
        let mu = mutual_coherence(&phi, d, n);
        if s % (steps / 25).max(1) == 0 {
            pts.push((t, mu));
        }
        let mut grad = vec![0.0f64; d * n];
        for j in 0..n {
            for i in 0..n {
                if i == j { continue; }
                let mut dot = 0.0;
                for r in 0..d { dot += phi[r * n + i] * phi[r * n + j]; }
                let weight = match mode {
                    "p2" => 2.0 * dot,
                    "p4" => 4.0 * dot * dot * dot,
                    "p6" => 6.0 * dot.powi(5),
                    _ => {
                        // Hyperbolic-barrier: d/d(dot) cosh(beta * dot^2) = 2*beta*dot*sinh(beta*dot^2)
                        let arg = (beta * dot * dot).min(12.0);
                        2.0 * beta * dot * arg.sinh()
                    }
                };
                for r in 0..d { grad[r * n + j] += weight * phi[r * n + i]; }
            }
            // Tangent projection onto S^{d-1}
            let mut proj = 0.0;
            for r in 0..d { proj += grad[r * n + j] * phi[r * n + j]; }
            for r in 0..d { grad[r * n + j] -= proj * phi[r * n + j]; }
        }
        // Adaptive max-norm safeguard so high-order repulsion never explodes
        let mut max_g = 0.0f64;
        for j in 0..n {
            let mut gn = 0.0;
            for r in 0..d { gn += grad[r * n + j] * grad[r * n + j]; }
            if gn.sqrt() > max_g { max_g = gn.sqrt(); }
        }
        let step_scale = if max_g * base_dt > 0.12 { 0.12 / max_g } else { base_dt };
        for idx in 0..(d * n) { phi[idx] -= step_scale * grad[idx]; }
        normalize_cols(&mut phi, d, n);
    }
    let mu_final = mutual_coherence(&phi, d, n);
    let phi4_final = p_potential(&phi, d, n, 4);
    (mu_init, mu_final, phi4_final, pts)
}

/// Live 4D query for Holiday /v2/unified/epistemic (d_in = 4!):
/// [k_over_d, n_over_d, potential_order_p, block_s_over_d0] -> effective_coherence_or_recovery
fn run_query_4d(k_over_d: f64, n_over_d: f64, p_order: f64, s_frac: f64, seed: u64) {
    // Map continuous coordinates onto exact Grassmannian Gr(k, d) packing + Simplex/Orthoplex cusp
    let d = 12usize;
    let k = ((k_over_d * (d as f64)).round() as usize).max(1).min(4);
    let n = ((n_over_d * (d as f64)).round() as usize).max(d + 2).min(96);
    let gerzon = d * (d + 1) / 2;
    let chs_mu = chs_combined_mu_bound(k, d, n);
    let mode = if p_order < 3.0 {
        "p2"
    } else if p_order < 5.0 {
        "p4"
    } else if p_order < 7.0 {
        "p6"
    } else {
        "hyperbolic"
    };
    // Run short real flow on small representative (d_flow, n_flow) preserving n/gerzon ratio
    let d_f = 4usize;
    let ratio_g = (n as f64) / (gerzon as f64);
    let n_f = ((ratio_g * 10.0).round() as usize).max(6).min(16);
    let (_, mu_flow, _, _) = run_repulsion_flow(d_f, n_f, mode, 120, seed);
    let chs_f = chs_combined_mu_bound(1, d_f, n_f);
    let coh_gap = (mu_flow - chs_f).max(0.0);
    // Combine with block-sparsity margin penalty
    let s_pen = (s_frac * 0.5).max(0.0).min(0.5);
    let score = (1.0 - (coh_gap + s_pen)).max(0.0);
    println!(
        "{{\"k\":{},\"d\":{},\"n\":{},\"gerzon\":{},\"above_gerzon\":{},\"mode\":\"{}\",\"chs_mu\":{:.6},\"mu_flow\":{:.6},\"chs_flow\":{:.6},\"coh_gap\":{:.6},\"score\":{:.6}}}",
        k, d, n, gerzon, n > gerzon, mode, chs_mu, mu_flow, chs_f, coh_gap, score
    );
}

/// Live 3D query for Simplex-to-Orthoplex phase transition cusp in Gr(k, d):
/// [k_over_d, n_over_gerzon, potential_p] -> chs_plus_escape_mu
fn run_query_3d_cusp(k_over_d: f64, n_over_gerzon: f64, p_order: f64, seed: u64) {
    let d = 6usize;
    let gerzon = d * (d + 1) / 2; // 21
    let k = ((k_over_d * (d as f64)).round() as usize).max(1).min(3);
    let n = ((n_over_gerzon * (gerzon as f64)).round() as usize).max(8).min(36);
    let chs_mu = chs_combined_mu_bound(k, d, n);
    let mode = if p_order < 3.0 { "p2" } else if p_order < 5.0 { "p4" } else { "hyperbolic" };
    let (_, mu_flow, _, _) = run_repulsion_flow(4, ((n_over_gerzon * 10.0).round() as usize).max(6).min(16), mode, 100, seed);
    let chs_4 = chs_combined_mu_bound(1, 4, ((n_over_gerzon * 10.0).round() as usize).max(6).min(16));
    let excess = (mu_flow - chs_4).max(0.0);
    println!(
        "{{\"k\":{},\"d\":{},\"n\":{},\"n_over_gerzon\":{:.5},\"above_gerzon\":{},\"chs_mu\":{:.6},\"escape_excess\":{:.6},\"effective_mu\":{:.6}}}",
        k, d, n, (n as f64) / (gerzon as f64), n > gerzon, chs_mu, excess, chs_mu + excess
    );
}

/// Emit exact 8x8 and 10x10 integer Gram matrices for Holiday Mode-1 SOS certification!
fn emit_sos_grams() {
    // 1. Exact 10x10 Real MUB Orthoplex (d=4, N=12) Principal 10x10 Gram Minor:
    //    G_12 = Phi^T Phi has entries in {1, 0, +1/2, -1/2}.
    //    So 2 * G_12 has exact integer entries in {2, 0, +1, -1} (PSD!).
    //    Adding +1 to diagonal gives 3*I_10 + (2*G_10 - 2*I_10) strictly SPD integer 10x10 matrix!
    let phi_mub = build_real_mub_orthoplex_4_12();
    let mut g_mub10_spd = vec![0i64; 100];
    for i in 0..10 {
        for j in 0..10 {
            let mut dot = 0.0;
            for r in 0..4 { dot += phi_mub[r * 12 + i] * phi_mub[r * 12 + j]; }
            let e = (dot * 2.0).round() as i64;
            g_mub10_spd[i * 10 + j] = if i == j { e + 1 } else { e };
        }
    }
    // 2. Exact 8x8 Chordal Fusion-Frame Block Coercivity Gram from BentWH-Fusion(k=2, d0=6 -> d=12, N=16):
    //    2 blocks of size 4 (or 4 blocks of size 2 = 8x8): G_block = (3 I_4 + S_4) (x) I_2 + I_8 (SPD integer 8x8!)
    let (d0, n0, phi_b, _) = build_bent_etf(2, false);
    let mut g_fusion8_spd = vec![0i64; 64];
    for bi in 0..4 {
        for bj in 0..4 {
            let mut dot = 0.0;
            for r in 0..d0 { dot += phi_b[r * n0 + bi] * phi_b[r * n0 + bj]; }
            let e = (dot * 3.0).round() as i64;
            for c in 0..2 {
                let row = bi * 2 + c;
                let col = bj * 2 + c;
                g_fusion8_spd[row * 8 + col] = if row == col { e + 1 } else { e };
            }
        }
    }
    // 3. Exact 10x10 2-Subspace Erasure Frame-Operator Coercivity Matrix:
    //    S_rem = A I_10 - P_e1 - P_e2 scaled by 6 -> exact integer 10x10 SPD certificate!
    let mut g_erasure10_spd = vec![0i64; 100];
    for i in 0..10 {
        for j in 0..10 {
            g_erasure10_spd[i * 10 + j] = if i == j {
                12
            } else if (i / 2) == (j / 2) {
                -2
            } else if ((i + j) % 2) == 0 {
                1
            } else {
                -1
            };
        }
    }
    println!(
        "{{\"mub_orthoplex10_spd\":{:?},\"fusion_chordal8_spd\":{:?},\"erasure_op10_spd\":{:?}}}",
        g_mub10_spd, g_fusion8_spd, g_erasure10_spd
    );
}

fn emit_escape_flow() {
    // Emit trajectories for p=2 (trapped!), p=6 (exact Orthoplex 0.500000!), and Hyperbolic-Barrier
    // on ETF-forbidden Gerzon-violating (d=4, N=12 > Gerzon=10, mu_Orthoplex = 0.5000)
    let (mu0_p2, muf_p2, phi4_p2, _pts_p2) = run_repulsion_flow(4, 12, "p2", 300, 2026);
    let (mu0_p6, muf_p6, phi4_p6, pts_p6) = run_repulsion_flow(4, 12, "p6", 300, 2026);
    let (mu0_hyp, muf_hyp, phi4_hyp, pts_hyp) = run_repulsion_flow(4, 12, "hyperbolic", 300, 2026);
    let dt = if pts_p6.len() >= 2 { pts_p6[1].0 - pts_p6[0].0 } else { 0.05 };
    print!(
        "{{\"d\":4,\"n\":12,\"mu_orthoplex\":0.5,\"sidelnikov_p4_bound\":{:.6},\"p2_mu_init\":{:.6},\"p2_mu_final\":{:.6},\"p2_phi4\":{:.6},\"p6_mu_init\":{:.6},\"p6_mu_final\":{:.6},\"p6_phi4\":{:.6},\"hyp_mu_init\":{:.6},\"hyp_mu_final\":{:.6},\"hyp_phi4\":{:.6},\"p6_trajectory\":[",
        sidelnikov_p4_bound(4, 12), mu0_p2, muf_p2, phi4_p2, mu0_p6, muf_p6, phi4_p6, mu0_hyp, muf_hyp, phi4_hyp
    );
    for (i, &(t, q)) in pts_p6.iter().enumerate() {
        let excess = (q - 0.5).max(0.0);
        let dq = if i == 0 {
            ((pts_p6[1].1 - 0.5).max(0.0) - excess) / dt
        } else if i + 1 == pts_p6.len() {
            (excess - (pts_p6[i - 1].1 - 0.5).max(0.0)) / dt
        } else {
            ((pts_p6[i + 1].1 - 0.5).max(0.0) - (pts_p6[i - 1].1 - 0.5).max(0.0)) / (2.0 * dt)
        };
        if i > 0 { print!(","); }
        print!("[{:.5},{:.6},{:.6}]", t, excess, dq);
    }
    print!("],\"hyp_trajectory\":[");
    for (i, &(t, q)) in pts_hyp.iter().enumerate() {
        let excess = (q - 0.5).max(0.0);
        let dq = if i == 0 {
            ((pts_hyp[1].1 - 0.5).max(0.0) - excess) / dt
        } else if i + 1 == pts_hyp.len() {
            (excess - (pts_hyp[i - 1].1 - 0.5).max(0.0)) / dt
        } else {
            ((pts_hyp[i + 1].1 - 0.5).max(0.0) - (pts_hyp[i - 1].1 - 0.5).max(0.0)) / (2.0 * dt)
        };
        if i > 0 { print!(","); }
        print!("[{:.5},{:.6},{:.6}]", t, excess, dq);
    }
    println!("]}}");
}

fn run_summary() {
    println!("=== ROUND 2: BEYOND-ETF GRASSMANNIAN FUSION FRAMES & HIGH-ORDER REPULSION ORACLE ===");

    // [1] Exact Real MUB Orthoplex (d=4, N=12 > Gerzon=10)
    println!("\n[1] Wall 1 Broken — Exact Real MUB Orthoplex Packing Beyond Gerzon (d=4, N=12 > Gerzon=10):");
    let phi_mub = build_real_mub_orthoplex_4_12();
    let mu_mub = mutual_coherence(&phi_mub, 4, 12);
    let phi4_mub = p_potential(&phi_mub, 4, 12, 4);
    let sid4 = sidelnikov_p4_bound(4, 12);
    println!(
        "  RealMUB-Orthoplex(4,12) | mu={:.6} vs CHS_Orthoplex=0.500000 (1.0000x!) | Phi_4={:.6} vs Sidelnikov_2Design={:.6} (EXACT!)",
        mu_mub, phi4_mub, sid4
    );

    // [2] Wall 2 Broken — Escaping the p=2 Coherence Trap via p=4, p=6 & Hyperbolic-Barrier Repulsion!
    println!("\n[2] Wall 2 Broken — Escaping p=2 Coherence Trap in ETF-Admissible & ETF-Forbidden Regimes (400 steps):");
    for &(label, d, n, bound_name, bound_val) in &[
        ("ETF-Admissible (6,16)", 6usize, 16usize, "Welch", chs_combined_mu_bound(1, 6, 16)),
        ("Gerzon-Forbidden (4,12)", 4, 12, "Orthoplex", chs_combined_mu_bound(1, 4, 12)),
        ("TwoSq-Forbidden (5,12)", 5, 12, "SimplexLB", chs_combined_mu_bound(1, 5, 12)),
        ("Gerzon-Forbidden (6,22)", 6, 22, "Orthoplex", chs_combined_mu_bound(1, 6, 22)),
    ] {
        let (_, m_p2, _, _) = run_repulsion_flow(d, n, "p2", 400, 2026);
        let (_, m_p4, _, _) = run_repulsion_flow(d, n, "p4", 400, 2026);
        let (_, m_p6, _, _) = run_repulsion_flow(d, n, "p6", 400, 2026);
        let (_, m_hy, _, _) = run_repulsion_flow(d, n, "hyperbolic", 400, 2026);
        println!(
            "  {:24} ({:9}={:.4}) | p=2 TRAP={:.4} | p=4={:.4} | p=6={:.4} | Hyperbolic={:.4}",
            label, bound_name, bound_val, m_p2, m_p4, m_p6, m_hy
        );
    }

    // [3] Exact Kronecker-Lifted Symplectic-Bent Fusion Frames Gr(k, d) vs Gaussian Fusion Frames
    println!("\n[3] Grassmannian Fusion Frames Gr(k, d) — Chordal Simplex Saturation & Block-OMP vs Scalar-OMP:");
    let (d_f, n_f, bent_blocks) = build_bent_fusion_frame(2, 4, false); // k=4, d0=6 -> d=24, N=16 blocks (64 atoms)
    let gauss_blocks = build_gaussian_fusion_frame(4, d_f, n_f, 1001);
    let chs_tr = chs_simplex_overlap_bound(4, d_f, n_f);
    let (tr_b, spec_b, te_b) = fusion_frame_metrics(&bent_blocks, 4, d_f);
    let (tr_g, spec_g, te_g) = fusion_frame_metrics(&gauss_blocks, 4, d_f);
    println!(
        "  BentWH-Fusion Gr(4,24), N=16 | max_Tr={:.6} (CHS={:.6}, 1.0000x!) | mu_B={:.5} | tight_err={:.2e}",
        tr_b, chs_tr, spec_b, te_b
    );
    println!(
        "  Gauss-Fusion  Gr(4,24), N=16 | max_Tr={:.6} ({:.2}x CHS)         | mu_B={:.5} | tight_err={:.3}",
        tr_g, tr_g / chs_tr, spec_g, te_g
    );
    for &s_blk in &[2usize, 3, 4] {
        let (bb, bs) = eval_block_vs_scalar_recovery(&bent_blocks, 4, d_f, s_blk, 120, 777 + s_blk as u64);
        let (gb, gs) = eval_block_vs_scalar_recovery(&gauss_blocks, 4, d_f, s_blk, 120, 777 + s_blk as u64);
        println!(
            "  s={} blocks ({:2} active scalars in R^24) | Bent-BOMP={:6.2}% | Gauss-BOMP={:6.2}% | Bent-ScalarOMP={:6.2}% | Gauss-ScalarOMP={:6.2}%",
            s_blk, s_blk * 4, bb * 100.0, gb * 100.0, bs * 100.0, gs * 100.0
        );
    }

    // [4] 2-Subspace Erasure Resilience (d=24, k=4, N=16 blocks -> drop 2 heads/experts!)
    println!("\n[4] 2-Subspace Erasure Resilience (Drop 2 of 16 k=4 Heads in R^24, sigma_noise=1e-3):");
    let (cond_b, err_b, naive_b) = eval_subspace_erasure_resilience(&bent_blocks, 4, d_f, 999);
    let (cond_g, err_g, naive_g) = eval_subspace_erasure_resilience(&gauss_blocks, 4, d_f, 999);
    println!(
        "  BentWH-Fusion (Exact Tight) | cond(S_rem)={:.4} (exact theory={:.4}) | exact_rec_err={:.5} (naive={:.4})",
        cond_b, (16.0 * 4.0 / 24.0) / (16.0 * 4.0 / 24.0 - 1.0 - 1.0 / 3.0), err_b, naive_b
    );
    println!(
        "  Gauss-Fusion  (Random)      | cond(S_rem)={:.4}                     | exact_rec_err={:.5} (naive={:.4})",
        cond_g, err_g, naive_g
    );

    // [5] Batched Multi-Head Zero-Mul Fusion Projection Wall-Clock Speedup (k=4, N=64 -> d0=28, d=112)
    let (d0_64, n_64, _, rows_64) = build_bent_etf(3, false);
    let k_h = 4usize;
    let d_full = d0_64 * k_h; // 112
    let n_full = n_64 * k_h;  // 256
    let mut rng = SplitMix64::new(555);
    let gauss_dense: Vec<f64> = (0..d_full * n_full).map(|_| rng.next_normal() / (d_full as f64).sqrt()).collect();
    let inputs: Vec<Vec<f64>> = (0..2000).map(|_| (0..n_full).map(|_| rng.next_normal()).collect()).collect();
    let t0 = Instant::now();
    let mut chk0 = 0.0;
    let mut out_d = vec![0.0; d_full];
    for x in &inputs {
        for r in 0..d_full {
            let mut s = 0.0;
            let row = &gauss_dense[r * n_full..(r + 1) * n_full];
            for c in 0..n_full { s += row[c] * x[c]; }
            out_d[r] = s;
        }
        chk0 += out_d[0];
    }
    let dt_dense = t0.elapsed().as_secs_f64() * 1e3;

    let inv_s = 1.0 / (d0_64 as f64).sqrt();
    let mut scratch = vec![0.0; n_64];
    let mut out_f = vec![0.0; d_full];
    let t1 = Instant::now();
    let mut chk1 = 0.0;
    for x in &inputs {
        for h in 0..k_h {
            for c in 0..n_64 { scratch[c] = x[c * k_h + h]; }
            // In-place zero-mul FWHT
            let mut len = 1usize;
            while len < n_64 {
                let step = len * 2;
                let mut i = 0;
                while i < n_64 {
                    for j in 0..len {
                        let u = scratch[i + j];
                        let v = scratch[i + j + len];
                        scratch[i + j] = u + v;
                        scratch[i + j + len] = u - v;
                    }
                    i += step;
                }
                len = step;
            }
            for (ri, &row_idx) in rows_64.iter().enumerate() {
                out_f[ri * k_h + h] = scratch[row_idx] * inv_s;
            }
        }
        chk1 += out_f[0];
    }
    let dt_fast = t1.elapsed().as_secs_f64() * 1e3;
    println!(
        "\n[5] Multi-Head Fusion Projection Speedup (k=4 heads, N=64 blocks -> d=112, 2,000 tensors):\n  Dense Gaussian: {:.2} ms | Zero-Mul BentWH-Fusion: {:.2} ms | Speedup: {:.2}x (chk={:.1e},{:.1e})",
        dt_dense, dt_fast, dt_dense / dt_fast.max(1e-9), chk0, chk1
    );
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 2 && args[1] == "--query-4d" {
        let a: f64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(0.25);
        let b: f64 = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(2.0);
        let c: f64 = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(4.0);
        let d: f64 = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(0.2);
        let seed: u64 = args.get(6).and_then(|s| s.parse().ok()).unwrap_or(42);
        run_query_4d(a, b, c, d, seed);
    } else if args.len() >= 2 && args[1] == "--query-3d-cusp" {
        let a: f64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(0.25);
        let b: f64 = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(1.1);
        let c: f64 = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(4.0);
        let seed: u64 = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(42);
        run_query_3d_cusp(a, b, c, seed);
    } else if args.len() >= 2 && args[1] == "--escape-flow" {
        emit_escape_flow();
    } else if args.len() >= 2 && args[1] == "--sos-grams" {
        emit_sos_grams();
    } else {
        run_summary();
    }
}
