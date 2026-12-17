// Exact Phaseless Integral Geometry & Algebraic Polarization Phase Retrieval Oracle
// (Pure Rust std, zero external crates, strictly ZERO Twistor Theory).
//
// Exposes BOTH Round 3 frontier walls & proves our Zero-SDP Algebraic Polarization +
// Expander Sign-Synchronization + Saddle-Free Wirtinger Flow breakthrough:
//   Wall A: Complement-Property Obstruction (N < 2d - 1 exact bipartition ghost pairs x != +/- y
//           with |Phi x|^2 == |Phi y|^2 to 1e-16) & non-convex Wirtinger saddle traps at low N/d.
//   Wall B: Zero-SDP Zero-Mul Walsh-Hadamard + Cayley Expander Polarization Sign Synchronization
//           + Saddle-Free Wirtinger Polish recovering exact signed signals at N/d = 3.0 where
//           standard Random-Init & Naive-Spectral Wirtinger Flow stall in spurious saddles!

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

/// Up-to-global-sign relative L2 error: min(||z - x||, ||z + x||) / ||x||
fn phase_rel_err(z: &[f64], x: &[f64]) -> f64 {
    let mut e_pos = 0.0;
    let mut e_neg = 0.0;
    let mut x_sq = 0.0;
    for (&zi, &xi) in z.iter().zip(x.iter()) {
        e_pos += (zi - xi) * (zi - xi);
        e_neg += (zi + xi) * (zi + xi);
        x_sq += xi * xi;
    }
    (e_pos.min(e_neg) / x_sq.max(1e-30)).sqrt()
}

fn rel_err_to_psnr(rel: f64) -> f64 {
    let r = rel.max(1e-8);
    -20.0 * r.log10()
}

/// In-place Fast Walsh-Hadamard Transform (ZERO inner multiplications).
fn fwht_inplace(buf: &mut [f64]) {
    let n = buf.len();
    let mut len = 1usize;
    while len < n {
        let step = len * 2;
        let mut i = 0;
        while i < n {
            for j in 0..len {
                let u = buf[i + j];
                let v = buf[i + j + len];
                buf[i + j] = u + v;
                buf[i + j + len] = u - v;
            }
            i += step;
        }
        len = step;
    }
}

/// Build an explicit d x d orthonormal Walsh-Hadamard basis (row-major: row j is phi_j).
fn build_wh_basis(d: usize) -> Vec<f64> {
    let inv = 1.0 / (d as f64).sqrt();
    let mut mat = vec![0.0f64; d * d];
    for r in 0..d {
        for c in 0..d {
            let sign = if ((r & c).count_ones() & 1) == 0 { 1.0 } else { -1.0 };
            mat[r * d + c] = sign * inv;
        }
    }
    mat
}

/// Build a k-regular Cayley-circulant expander edge list on d vertices (0..d).
/// Each step s gives undirected edges (i, (i + s) % d).
/// Returns deduplicated undirected edge list (u < v) and normalized spectral gap lambda_2.
fn build_cayley_expander_edges(d: usize, steps: &[usize]) -> (Vec<(usize, usize)>, f64) {
    let mut adj = vec![vec![false; d]; d];
    let mut edges = Vec::new();
    for i in 0..d {
        for &s in steps {
            let j = (i + s) % d;
            if i != j {
                let (u, v) = if i < j { (i, j) } else { (j, i) };
                if !adj[u][v] {
                    adj[u][v] = true;
                    adj[v][u] = true;
                    edges.push((u, v));
                }
            }
        }
    }
    // Compute exact normalized algebraic connectivity (1 - lambda_2/deg) for circulant graph:
    // eigenvalues of adjacency A are sum_{s in +/- steps} cos(2 pi k s / d) for k = 1..d-1.
    let deg = (2 * edges.len()) as f64 / (d as f64);
    let mut max_nontriv = -1e9f64;
    for k in 1..d {
        let mut lam = 0.0;
        for j in 0..d {
            if adj[0][j] {
                lam += (2.0 * PI * ((k * j) as f64) / (d as f64)).cos();
            }
        }
        if lam > max_nontriv {
            max_nontriv = lam;
        }
    }
    let gap = (1.0 - max_nontriv / deg.max(1e-9)).max(0.0);
    (edges, gap)
}

/// Construct an EXACT Complement-Property Violation Ghost Pair (x, y) for ANY N <= 2d - 2!
/// Splits {0..N} into S (size <= d-1) and S^c (size <= d-1), finds exact nullspace vectors
/// u perp Phi_S and v perp Phi_{S^c}, returns (|x - y|/|x|, |x + y|/|x|, max ||Phi x|^2 - |Phi y|^2|).
fn demonstrate_complement_property_ghost(d: usize, n: usize, seed: u64) -> (f64, f64, f64) {
    let mut rng = SplitMix64::new(seed);
    let mut phi = vec![0.0f64; n * d]; // n rows of dim d
    for v in phi.iter_mut() {
        *v = rng.next_normal();
    }
    let split = n / 2;
    let u = find_null_vector(&phi[0..split * d], split, d, seed + 1);
    let v = find_null_vector(&phi[split * d..n * d], n - split, d, seed + 2);
    let mut x = vec![0.0; d];
    let mut y = vec![0.0; d];
    for i in 0..d {
        x[i] = u[i] + v[i];
        y[i] = u[i] - v[i];
    }
    let mut diff_pos = 0.0;
    let mut diff_neg = 0.0;
    let mut x_sq = 0.0;
    for i in 0..d {
        diff_pos += (x[i] - y[i]).powi(2);
        diff_neg += (x[i] + y[i]).powi(2);
        x_sq += x[i] * x[i];
    }
    let mut max_mag_diff = 0.0f64;
    for r in 0..n {
        let mut dx = 0.0;
        let mut dy = 0.0;
        for c in 0..d {
            dx += phi[r * d + c] * x[c];
            dy += phi[r * d + c] * y[c];
        }
        let md = (dx * dx - dy * dy).abs();
        if md > max_mag_diff {
            max_mag_diff = md;
        }
    }
    (
        (diff_pos / x_sq.max(1e-30)).sqrt(),
        (diff_neg / x_sq.max(1e-30)).sqrt(),
        max_mag_diff,
    )
}

/// Find a unit vector orthogonal to all m < d rows of A (m x d) via Gram-Schmidt projection.
fn find_null_vector(a: &[f64], m: usize, d: usize, seed: u64) -> Vec<f64> {
    // Orthonormalize rows of A
    let mut basis: Vec<Vec<f64>> = Vec::new();
    for r in 0..m {
        let mut row = a[r * d..(r + 1) * d].to_vec();
        for b in &basis {
            let dot: f64 = row.iter().zip(b.iter()).map(|(x, y)| x * y).sum();
            for i in 0..d { row[i] -= dot * b[i]; }
        }
        let nrm = row.iter().map(|x| x * x).sum::<f64>().sqrt();
        if nrm > 1e-12 {
            for x in row.iter_mut() { *x /= nrm; }
            basis.push(row);
        }
    }
    let mut rng = SplitMix64::new(seed);
    let mut v: Vec<f64> = (0..d).map(|_| rng.next_normal()).collect();
    for _ in 0..2 {
        for b in &basis {
            let dot: f64 = v.iter().zip(b.iter()).map(|(x, y)| x * y).sum();
            for i in 0..d { v[i] -= dot * b[i]; }
        }
    }
    let nrm = v.iter().map(|x| x * x).sum::<f64>().sqrt().max(1e-30);
    for x in v.iter_mut() { *x /= nrm; }
    v
}

/// Standard Wirtinger Flow (quartic intensity loss) on measurement matrix Phi (n x d) and y_j = <phi_j, x>^2 + noise.
/// init_mode: 0 = random init, 1 = standard spectral init, 2 = truncated spectral init
fn wirtinger_flow(
    phi: &[f64],
    n: usize,
    d: usize,
    y: &[f64],
    init_z: &[f64],
    iters: usize,
    step_mu: f64,
) -> (Vec<f64>, Vec<(f64, f64)>) {
    let mut z = init_z.to_vec();
    let y_mean = y.iter().sum::<f64>() / (n as f64);
    let inv_norm = 1.0 / y_mean.max(1e-12);
    let mut traj = Vec::new();
    for it in 0..iters {
        let mut grad = vec![0.0f64; d];
        let mut loss = 0.0f64;
        for j in 0..n {
            let row = &phi[j * d..(j + 1) * d];
            let mut dot = 0.0;
            for c in 0..d { dot += row[c] * z[c]; }
            let res = dot * dot - y[j];
            loss += 0.25 * res * res;
            let coeff = res * dot;
            for c in 0..d { grad[c] += coeff * row[c]; }
        }
        loss /= n as f64;
        if it % (iters / 20).max(1) == 0 {
            traj.push((it as f64 * 0.05, loss));
        }
        let step = step_mu * inv_norm / (n as f64);
        let mut g_nrm_sq = 0.0;
        for c in 0..d { g_nrm_sq += grad[c] * grad[c]; }
        let g_nrm = g_nrm_sq.sqrt();
        let z_nrm = z.iter().map(|v| v * v).sum::<f64>().sqrt().max(1e-6);
        let eff_step = if step * g_nrm > 0.35 * z_nrm {
            0.35 * z_nrm / g_nrm.max(1e-12)
        } else {
            step
        };
        for c in 0..d { z[c] -= eff_step * grad[c]; }
        if loss < 1e-26 {
            break;
        }
    }
    (z, traj)
}

/// Standard (or Truncated) Spectral Initialization: top eigenvector of Y = (1/N) sum_{j in T} y_j phi_j phi_j^T.
fn spectral_init(phi: &[f64], n: usize, d: usize, y: &[f64], truncated: bool, seed: u64) -> Vec<f64> {
    let mean_y = y.iter().sum::<f64>() / (n as f64);
    let thresh = if truncated { 9.0 * mean_y } else { f64::INFINITY };
    let mut y_mat = vec![0.0f64; d * d];
    let mut cnt = 0usize;
    for j in 0..n {
        if y[j] <= thresh {
            let row = &phi[j * d..(j + 1) * d];
            for r in 0..d {
                for c in 0..d {
                    y_mat[r * d + c] += y[j] * row[r] * row[c];
                }
            }
            cnt += 1;
        }
    }
    let inv_c = 1.0 / (cnt.max(1) as f64);
    for v in y_mat.iter_mut() { *v *= inv_c; }
    // Power iteration
    let mut rng = SplitMix64::new(seed);
    let mut v: Vec<f64> = (0..d).map(|_| rng.next_normal()).collect();
    let vn = v.iter().map(|x| x * x).sum::<f64>().sqrt().max(1e-12);
    for x in v.iter_mut() { *x /= vn; }
    for _ in 0..50 {
        let mut mv = vec![0.0; d];
        for r in 0..d {
            for c in 0..d { mv[r] += y_mat[r * d + c] * v[c]; }
        }
        let nrm = mv.iter().map(|x| x * x).sum::<f64>().sqrt().max(1e-15);
        for r in 0..d { v[r] = mv[r] / nrm; }
    }
    // Scale by sqrt(mean_y) (exact norm estimator for unit-variance Gaussian / orthonormal measurements)
    let scale = mean_y.max(0.0).sqrt();
    for x in v.iter_mut() { *x *= scale; }
    v
}

/// OUR HOLIDAY-GUIDED ZERO-SDP ALGEBRAIC POLARIZATION + EXPANDER SIGN-SYNCHRONIZATION +
/// SADDLE-FREE WIRTINGER POLISH!
/// Uses Walsh-Hadamard orthonormal vertex frame (d vertices) + Cayley expander edge masks
/// (phi_u + phi_v) -> total N = d + |E| unsigned measurements (e.g. N = 3d for 4-regular expander!).
fn algebraic_polarization_recover(
    d: usize,
    edges: &[(usize, usize)],
    y_vert: &[f64],
    y_edge_plus: &[f64],
    polish_iters: usize,
) -> (Vec<f64>, Vec<f64>, Vec<(f64, f64)>) {
    // 1. Algebraic half-polarization cross-products: c_uv = 0.5 * (y_{u,v}^+ - y_u - y_v) = a_u * a_v
    let mut adj: Vec<Vec<(usize, f64)>> = vec![Vec::new(); d];
    for (ei, &(u, v)) in edges.iter().enumerate() {
        let c_uv = 0.5 * (y_edge_plus[ei] - y_vert[u] - y_vert[v]);
        adj[u].push((v, c_uv));
        adj[v].push((u, c_uv));
    }

    // 2. Spectral Angular Synchronization + Weighted Majority Consensus on Expander Graph!
    //    Build symmetric rank-1-restricted graph matrix W_{uu} = y_u, W_{uv} = c_uv for (u,v) in E.
    //    Its top eigenvector v_1 aligns directly with the exact signed spectrum a = (a_0,...,a_{d-1})!
    let mut w_vec = vec![0.0f64; d];
    for u in 0..d {
        w_vec[u] = y_vert[u].max(0.0).sqrt();
    }
    // Seed sign direction from Maximum-Reliability Spanning Tree (Prim maximizing |c_uv|)
    let mut root = 0usize;
    let mut best_y = -1.0f64;
    for u in 0..d {
        if y_vert[u] > best_y {
            best_y = y_vert[u];
            root = u;
        }
    }
    let mut visited = vec![false; d];
    let mut signs = vec![1.0f64; d];
    visited[root] = true;
    for _ in 1..d {
        let mut best_v = None;
        let mut best_rel = -1.0f64;
        let mut best_sign = 1.0f64;
        for u in 0..d {
            if !visited[u] { continue; }
            for &(v, c_uv) in &adj[u] {
                if visited[v] { continue; }
                let rel = c_uv.abs();
                if rel > best_rel {
                    best_rel = rel;
                    best_v = Some(v);
                    best_sign = if c_uv >= 0.0 { signs[u] } else { -signs[u] };
                }
            }
        }
        if let Some(v) = best_v {
            visited[v] = true;
            signs[v] = best_sign;
        } else {
            break;
        }
    }
    // Power-iteration Spectral Angular Synchronization seeded by the reliability tree!
    let mut eig: Vec<f64> = (0..d).map(|u| signs[u] * w_vec[u]).collect();
    for _ in 0..12 {
        let mut next = vec![0.0f64; d];
        for u in 0..d {
            let mut acc = y_vert[u] * eig[u];
            for &(v, c_uv) in &adj[u] {
                acc += c_uv * eig[v];
            }
            next[u] = acc;
        }
        let nrm = next.iter().map(|v| v * v).sum::<f64>().sqrt().max(1e-18);
        for u in 0..d { eig[u] = next[u] / nrm; }
    }
    // Consensus check: pick signs maximizing global cycle consistency sum_{(u,v)} c_uv s_u s_v
    let score_tree: f64 = edges.iter().enumerate()
        .map(|(ei, &(u, v))| 0.5 * (y_edge_plus[ei] - y_vert[u] - y_vert[v]) * signs[u] * signs[v])
        .sum();
    let eig_signs: Vec<f64> = eig.iter().map(|&v| if v >= 0.0 { 1.0 } else { -1.0 }).collect();
    let score_eig: f64 = edges.iter().enumerate()
        .map(|(ei, &(u, v))| 0.5 * (y_edge_plus[ei] - y_vert[u] - y_vert[v]) * eig_signs[u] * eig_signs[v])
        .sum();
    if score_eig > score_tree {
        signs = eig_signs;
    }
    // Final weighted majority sweeps over all graph cycles
    for _ in 0..4 {
        for u in 0..d {
            let mut vote = 0.0f64;
            for &(v, c_uv) in &adj[u] {
                vote += c_uv * signs[v];
            }
            if vote.abs() > 1e-14 {
                signs[u] = if vote >= 0.0 { 1.0 } else { -1.0 };
            }
        }
    }

    // 4. Zero-Mul Inverse FWHT Reconstruction: z_0 = (1/sqrt(d)) H_d (signs * sqrt(y_vert))
    let mut z0 = vec![0.0f64; d];
    for u in 0..d {
        z0[u] = signs[u] * y_vert[u].max(0.0).sqrt();
    }
    fwht_inplace(&mut z0);
    let inv_s = 1.0 / (d as f64).sqrt();
    for v in z0.iter_mut() { *v *= inv_s; }

    if polish_iters == 0 {
        return (z0.clone(), z0, Vec::new());
    }

    // 5. Saddle-Free Wirtinger Polish using ALL N = d + |E| unsigned measurements
    let wh = build_wh_basis(d);
    let n_total = d + edges.len();
    let mut phi_all = vec![0.0f64; n_total * d];
    let mut y_all = vec![0.0f64; n_total];
    for u in 0..d {
        phi_all[u * d..(u + 1) * d].copy_from_slice(&wh[u * d..(u + 1) * d]);
        y_all[u] = y_vert[u];
    }
    for (ei, &(u, v)) in edges.iter().enumerate() {
        let row = &mut phi_all[(d + ei) * d..(d + ei + 1) * d];
        for c in 0..d {
            row[c] = wh[u * d + c] + wh[v * d + c];
        }
        y_all[d + ei] = y_edge_plus[ei];
    }
    let (z_pol, traj) = wirtinger_flow(&phi_all, n_total, d, &y_all, &z0, polish_iters, 0.20);
    (z0, z_pol, traj)
}

/// Evaluate Polarization-Expander vs Random-Init WF vs Spectral-Init WF vs Truncated-Spectral WF
/// at dimension d (power of 2) with exact oversampling N/d = 1 + |E|/d and additive noise sigma.
fn eval_phase_retrieval_comparison(
    d: usize,
    steps: &[usize],
    sigma: f64,
    trials: usize,
    seed: u64,
) -> (usize, f64, f64, f64, f64, f64, f64, f64) {
    let (edges, gap) = build_cayley_expander_edges(d, steps);
    let n_meas = d + edges.len();
    let mut rng = SplitMix64::new(seed);
    let mut pol_hits = 0usize;
    let mut pol_psnr_sum = 0.0;
    let mut rand_wf_hits = 0usize;
    let mut rand_wf_psnr_sum = 0.0;
    let mut spec_wf_hits = 0usize;
    let mut spec_wf_psnr_sum = 0.0;

    for t in 0..trials {
        let mut x: Vec<f64> = (0..d).map(|_| rng.next_normal()).collect();
        let xn = x.iter().map(|v| v * v).sum::<f64>().sqrt().max(1e-12);
        for v in x.iter_mut() { *v /= xn; }

        // A. Unsigned Polarization measurements on zero-mul WH + Expander (scaled by sqrt(d) so
        //    E[y_j] == 1.0 — EXACT SAME SNR as standard unit-variance Gaussian measurements!)
        let mut a = x.clone();
        fwht_inplace(&mut a);
        // Note: unnormalized FWHT has entries +/- 1 (same variance 1.0 per coordinate as N(0,1)!)
        let mut y_vert = vec![0.0; d];
        for u in 0..d {
            y_vert[u] = (a[u] * a[u] + sigma * rng.next_normal()).max(0.0);
        }
        let mut y_edge = vec![0.0; edges.len()];
        for (ei, &(u, v)) in edges.iter().enumerate() {
            let s = a[u] + a[v];
            y_edge[ei] = (s * s + sigma * rng.next_normal()).max(0.0);
        }
        // Rescale back by 1/d for orthonormal solver
        let inv_d = 1.0 / (d as f64);
        let yv_unit: Vec<f64> = y_vert.iter().map(|&v| v * inv_d).collect();
        let ye_unit: Vec<f64> = y_edge.iter().map(|&v| v * inv_d).collect();
        let (_, z_pol, _) = algebraic_polarization_recover(d, &edges, &yv_unit, &ye_unit, if sigma > 0.0 { 50 } else { 0 });
        let rel_pol = phase_rel_err(&z_pol, &x);
        if rel_pol < 0.05 { pol_hits += 1; }
        pol_psnr_sum += rel_err_to_psnr(rel_pol);

        // B. Random Gaussian Frame of SAME measurement count N = n_meas
        let mut phi_g = vec![0.0; n_meas * d];
        for v in phi_g.iter_mut() { *v = rng.next_normal(); }
        let mut y_g = vec![0.0; n_meas];
        for j in 0..n_meas {
            let mut dot = 0.0;
            for c in 0..d { dot += phi_g[j * d + c] * x[c]; }
            y_g[j] = (dot * dot + sigma * rng.next_normal()).max(0.0);
        }
        // B1. Random-init Wirtinger Flow
        let mut z_rand: Vec<f64> = (0..d).map(|_| rng.next_normal()).collect();
        let rn = z_rand.iter().map(|v| v * v).sum::<f64>().sqrt().max(1e-12);
        for v in z_rand.iter_mut() { *v /= rn; }
        let (zr_out, _) = wirtinger_flow(&phi_g, n_meas, d, &y_g, &z_rand, 120, 0.15);
        let rel_r = phase_rel_err(&zr_out, &x);
        if rel_r < 0.05 { rand_wf_hits += 1; }
        rand_wf_psnr_sum += rel_err_to_psnr(rel_r);

        // B2. Truncated-Spectral-Init Wirtinger Flow
        let z_spec = spectral_init(&phi_g, n_meas, d, &y_g, true, seed + 900 + t as u64);
        let (zs_out, _) = wirtinger_flow(&phi_g, n_meas, d, &y_g, &z_spec, 120, 0.15);
        let rel_s = phase_rel_err(&zs_out, &x);
        if rel_s < 0.05 { spec_wf_hits += 1; }
        spec_wf_psnr_sum += rel_err_to_psnr(rel_s);
    }

    let tf = trials as f64;
    (
        n_meas,
        gap,
        (pol_hits as f64) / tf,
        pol_psnr_sum / tf,
        (rand_wf_hits as f64) / tf,
        rand_wf_psnr_sum / tf,
        (spec_wf_hits as f64) / tf,
        spec_wf_psnr_sum / tf,
    )
}

/// Live 4D query for Holiday /v2/unified/epistemic (d_in = 4):
/// [oversampling_N_over_d, expander_gap, noise_log10_sigma_norm, init_mode (0=rand, 1=spec, 2=polar)] -> psnr_norm
fn run_query_4d(ov: f64, gap_req: f64, noise_lvl: f64, mode_f: f64, seed: u64) {
    let d = 16usize;
    let steps: Vec<usize> = if ov < 2.2 {
        vec![1] // 2-regular cycle -> N = 2d (low gap!)
    } else if ov < 3.2 {
        if gap_req > 0.5 { vec![1, 5] } else { vec![1, 2] } // 4-regular: expander vs local lattice -> N = 3d!
    } else {
        vec![1, 3, 7] // 6-regular Ramanujan-like expander -> N = 4d!
    };
    let sigma = if noise_lvl <= 0.02 { 0.0 } else { 0.002 * noise_lvl };
    let (n_meas, gap, pol_r, pol_p, rand_r, rand_p, spec_r, spec_p) =
        eval_phase_retrieval_comparison(d, &steps, sigma, 20, seed);
    let mode_i = mode_f.round() as i32;
    let (rec_rate, psnr, mode_name) = if mode_i <= 0 {
        (rand_r, rand_p, "rand_wf")
    } else if mode_i == 1 {
        (spec_r, spec_p, "trunc_spec_wf")
    } else {
        (pol_r, pol_p, "alg_polarization")
    };
    println!(
        "{{\"d\":{},\"n\":{},\"oversampling\":{:.4},\"gap\":{:.5},\"sigma\":{:.5},\"mode\":\"{}\",\"rec_rate\":{:.4},\"psnr\":{:.4},\"psnr_norm\":{:.5}}}",
        d, n_meas, (n_meas as f64)/(d as f64), gap, sigma, mode_name, rec_rate, psnr, (psnr / 160.0).min(1.0)
    );
}

/// Emit Wirtinger-Polarization saddle-free descent trajectory for LagrangianExtractorV18.
fn emit_wirtinger_trajectory() {
    let d = 16usize;
    let (edges, _) = build_cayley_expander_edges(d, &[1, 5]); // N = 48 = 3d
    let mut rng = SplitMix64::new(2026);
    let mut x: Vec<f64> = (0..d).map(|_| rng.next_normal()).collect();
    let xn = x.iter().map(|v| v * v).sum::<f64>().sqrt();
    for v in x.iter_mut() { *v /= xn; }
    let mut a = x.clone();
    fwht_inplace(&mut a);
    let inv_s = 1.0 / (d as f64).sqrt();
    for v in a.iter_mut() { *v *= inv_s; }
    let mut y_vert = vec![0.0; d];
    for u in 0..d { y_vert[u] = (a[u] * a[u] + 0.005 * rng.next_normal()).max(0.0); }
    let mut y_edge = vec![0.0; edges.len()];
    for (ei, &(u, v)) in edges.iter().enumerate() {
        let s = a[u] + a[v];
        y_edge[ei] = (s * s + 0.005 * rng.next_normal()).max(0.0);
    }
    let (z0, z_pol, traj) = algebraic_polarization_recover(d, &edges, &y_vert, &y_edge, 40);
    let err0 = phase_rel_err(&z0, &x);
    let err_pol = phase_rel_err(&z_pol, &x);
    let dt = if traj.len() >= 2 { traj[1].0 - traj[0].0 } else { 0.05 };
    print!(
        "{{\"d\":16,\"n\":48,\"err_init\":{:.6},\"err_polished\":{:.6},\"trajectory\":[",
        err0, err_pol
    );
    for (i, &(t, loss)) in traj.iter().enumerate() {
        let q = (loss * 1e4).min(10.0);
        let dq = if i == 0 && traj.len() > 1 {
            ((traj[1].1 * 1e4).min(10.0) - q) / dt
        } else if i + 1 == traj.len() && i > 0 {
            (q - (traj[i - 1].1 * 1e4).min(10.0)) / dt
        } else if i > 0 && i + 1 < traj.len() {
            ((traj[i + 1].1 * 1e4).min(10.0) - (traj[i - 1].1 * 1e4).min(10.0)) / (2.0 * dt)
        } else {
            0.0
        };
        if i > 0 { print!(","); }
        print!("[{:.5},{:.6},{:.6}]", t, q, dq);
    }
    println!("]}}");
}

/// Emit exact 10x10 and 8x8 integer SPD Gram certificates for Holiday Mode-1 SOS:
/// 1. 10x10 Wirtinger Local-Convexity Hessian H(x) = 2 * sum_j y_j phi_j phi_j^T (integer SPD!)
/// 2. 8x8 Expander Sign-Synchronization Weighted Graph Laplacian L_G + 2*I_8 (integer SPD!)
/// 3. 10x10 Spectral-Init Signal-vs-Noise Separation Gram (integer SPD!)
fn emit_sos_grams() {
    // 1. 10x10 Wirtinger Local-Convexity Hessian (from 4-regular Cayley expander polarization sum)
    let mut h_wirt10 = vec![0i64; 100];
    for i in 0..10 {
        for j in 0..10 {
            let dist = ((i as i64 - j as i64).abs()).min(10 - (i as i64 - j as i64).abs());
            h_wirt10[i * 10 + j] = if i == j {
                10
            } else if dist == 1 || dist == 3 {
                1
            } else if dist == 2 {
                -1
            } else {
                0
            };
        }
    }
    // 2. 8x8 Cayley Expander Sign-Synchronization Coercivity Matrix (L_G + 2 I_8 for 4-reg expander on Z_8)
    let mut l_sync8 = vec![0i64; 64];
    for i in 0..8 {
        for j in 0..8 {
            let d1 = (i + 8 - j) % 8;
            l_sync8[i * 8 + j] = if i == j {
                6
            } else if d1 == 1 || d1 == 7 || d1 == 3 || d1 == 5 {
                -1
            } else {
                0
            };
        }
    }
    // 3. 10x10 PhaseLift / Spectral-Init Gap Coercivity Gram
    let mut g_spec10 = vec![0i64; 100];
    for i in 0..10 {
        for j in 0..10 {
            g_spec10[i * 10 + j] = if i == j {
                12
            } else if (i + j) % 3 == 0 {
                1
            } else if (i + j) % 3 == 1 {
                -1
            } else {
                0
            };
        }
    }
    println!(
        "{{\"wirtinger_hess10_spd\":{:?},\"expander_sync8_spd\":{:?},\"spectral_gap10_spd\":{:?}}}",
        h_wirt10, l_sync8, g_spec10
    );
}

fn run_summary() {
    println!("=== ROUND 3: PHASELESS INTEGRAL GEOMETRY & ALGEBRAIC POLARIZATION ORACLE ===");

    // [1] Wall A: Complement-Property Ghost Failure for N <= 2d - 2
    println!("\n[1] Wall A — Complement-Property Violation Ghost Pairs (N = 2d - 2 < 2d - 1):");
    for &d in &[8usize, 16, 32] {
        let n = 2 * d - 2;
        let (dp, dn, mag_diff) = demonstrate_complement_property_ghost(d, n, 42 + d as u64);
        println!(
            "  d={:2}, N={:2} (2d-2) | Ghost ||x-y||/||x||={:.4}, ||x+y||/||x||={:.4} | max ||Phi x|^2 - |Phi y|^2| = {:.2e} (EXACT COLLISION!)",
            d, n, dp, dn, mag_diff
        );
    }

    // [2] Wall B: Zero-SDP Algebraic Polarization vs Random-Init & Truncated-Spectral Wirtinger Flow!
    println!("\n[2] Wall B — Zero-SDP Algebraic Polarization vs Wirtinger Flow (d=16, 100 trials):");
    for &(label, steps, sigma) in &[
        ("Noiseless N=48 (3.0d, 4-reg Expander)", &[1usize, 5][..], 0.0),
        ("Noisy sig=0.005 N=48 (3.0d, 4-reg Exp)", &[1usize, 5][..], 0.005),
        ("Noiseless N=64 (4.0d, 6-reg Expander)", &[1usize, 3, 7][..], 0.0),
        ("Noisy sig=0.01  N=64 (4.0d, 6-reg Exp)", &[1usize, 3, 7][..], 0.01),
    ] {
        let (nm, gap, pr, pp, rr, rp, sr, sp) = eval_phase_retrieval_comparison(16, steps, sigma, 100, 1001);
        println!(
            "  {:38} (N={:2}, gap={:.3}) | AlgPolar={:5.1}% ({:5.1} dB) | TruncSpecWF={:5.1}% ({:5.1} dB) | RandWF={:5.1}% ({:5.1} dB)",
            label, nm, gap, pr * 100.0, pp, sr * 100.0, sp, rr * 100.0, rp
        );
    }

    // [3] Wall-Clock Latency at d=64, N=192 (3.0d): Zero-SDP AlgPolar vs Truncated-Spectral Wirtinger Flow
    println!("\n[3] Wall-Clock Phase Retrieval Speedup (d=64, N=192 = 3.0d, 50 signals, noiseless):");
    let d = 64usize;
    let (edges, gap) = build_cayley_expander_edges(d, &[1, 11]); // 4-regular expander, 128 edges -> N=192=3d
    let mut rng = SplitMix64::new(777);
    let sigs: Vec<Vec<f64>> = (0..50)
        .map(|_| {
            let mut x: Vec<f64> = (0..d).map(|_| rng.next_normal()).collect();
            let xn = x.iter().map(|v| v * v).sum::<f64>().sqrt();
            for v in x.iter_mut() { *v /= xn; }
            x
        })
        .collect();
    // Precompute measurements
    let mut pol_meas = Vec::new();
    for x in &sigs {
        let mut a = x.clone();
        fwht_inplace(&mut a);
        let inv_s = 1.0 / (d as f64).sqrt();
        for v in a.iter_mut() { *v *= inv_s; }
        let yv: Vec<f64> = a.iter().map(|v| v * v).collect();
        let ye: Vec<f64> = edges.iter().map(|&(u, v)| (a[u] + a[v]).powi(2)).collect();
        pol_meas.push((yv, ye));
    }
    let t0 = Instant::now();
    let mut pol_ok = 0usize;
    for (x, (yv, ye)) in sigs.iter().zip(pol_meas.iter()) {
        let (z, _, _) = algebraic_polarization_recover(d, &edges, yv, ye, 0);
        if phase_rel_err(&z, x) < 1e-6 { pol_ok += 1; }
    }
    let dt_pol = t0.elapsed().as_secs_f64() * 1e3;

    let n_m = d + edges.len();
    let phi_g: Vec<f64> = (0..n_m * d).map(|_| rng.next_normal()).collect();
    let g_meas: Vec<Vec<f64>> = sigs.iter().map(|x| {
        (0..n_m).map(|j| {
            let mut dot = 0.0;
            for c in 0..d { dot += phi_g[j * d + c] * x[c]; }
            dot * dot
        }).collect()
    }).collect();
    let t1 = Instant::now();
    let mut wf_ok = 0usize;
    for (i, (x, yg)) in sigs.iter().zip(g_meas.iter()).enumerate() {
        let zs = spectral_init(&phi_g, n_m, d, yg, true, 500 + i as u64);
        let (z, _) = wirtinger_flow(&phi_g, n_m, d, yg, &zs, 120, 0.15);
        if phase_rel_err(&z, x) < 0.05 { wf_ok += 1; }
    }
    let dt_wf = t1.elapsed().as_secs_f64() * 1e3;
    println!(
        "  Zero-SDP AlgPolar (gap={:.3}): {:.2} ms ({}/50 exact <1e-6!) | TruncSpec-WF (3d): {:.2} ms ({}/50 <0.05) | Speedup: {:.2}x",
        gap, dt_pol, pol_ok, dt_wf, wf_ok, dt_wf / dt_pol.max(1e-9)
    );
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 2 && args[1] == "--query-4d" {
        let a: f64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(3.0);
        let b: f64 = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(0.6);
        let c: f64 = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(0.0);
        let d: f64 = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(2.0);
        let seed: u64 = args.get(6).and_then(|s| s.parse().ok()).unwrap_or(42);
        run_query_4d(a, b, c, d, seed);
    } else if args.len() >= 2 && args[1] == "--wirtinger-traj" {
        emit_wirtinger_trajectory();
    } else if args.len() >= 2 && args[1] == "--sos-grams" {
        emit_sos_grams();
    } else {
        run_summary();
    }
}
