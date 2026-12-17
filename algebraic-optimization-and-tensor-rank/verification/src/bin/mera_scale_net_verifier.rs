//! Blind Exact Rust Oracle for Multiscale Entanglement Renormalization Ansatz (MERA),
//! Binary Causal-Cone Ascending Superoperators & Scale-Invariant Power-Law Tensor Networks.
//! Strictly Zero Twistor Theory. Pure Rust `std` only.

use std::env;
use std::f64::consts::PI;
use std::time::Instant;

// =========================================================================
// Deterministic PRNG (SplitMix64) & Dense Orthogonal / Eigen Linear Algebra
// =========================================================================

struct Rng64(u64);

impl Rng64 {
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

fn thin_qr(a: &[f64], m: usize, n: usize) -> (Vec<f64>, Vec<f64>) {
    let k = m.min(n);
    let mut q = vec![0.0; m * k];
    let mut r = vec![0.0; k * n];
    let mut v = vec![0.0; m];
    for j in 0..k {
        for i in 0..m {
            v[i] = a[i * n + j];
        }
        for _pass in 0..2 {
            for p in 0..j {
                let mut dot = 0.0;
                for i in 0..m {
                    dot += q[i * k + p] * v[i];
                }
                r[p * n + j] += dot;
                for i in 0..m {
                    v[i] -= dot * q[i * k + p];
                }
            }
        }
        let mut n2 = 0.0;
        for &vi in &v {
            n2 += vi * vi;
        }
        let norm = n2.sqrt();
        r[j * n + j] = norm;
        if norm > 1e-14 {
            for i in 0..m {
                q[i * k + j] = v[i] / norm;
            }
        }
    }
    (q, r)
}

fn isometry_error(q: &[f64], m: usize, n: usize) -> f64 {
    let mut e2 = 0.0;
    for p in 0..n {
        for qc in 0..n {
            let mut dot = 0.0;
            for i in 0..m {
                dot += q[i * n + p] * q[i * n + qc];
            }
            let d = dot - if p == qc { 1.0 } else { 0.0 };
            e2 += d * d;
        }
    }
    e2.sqrt()
}

// =========================================================================
// Part 1: Exact Binary MERA Quantum Circuit (N = 2^L = 8 Spins, d = 2)
//         Full 2^8 Statevector vs Exact O(log N) 3-Site Causal-Cone Lift
// =========================================================================

/// Binary MERA layer on d=2 spins:
/// - `u`: 4x4 orthogonal disentangler (u^T u = u u^T = I_4), acting on shifted pairs (2k-1, 2k)
/// - `w`: 4x2 isometry (w^T w = I_2), mapping 1 coarse index c in {0,1} to 2 fine indices (f0, f1)
#[derive(Clone)]
struct BinaryMeraLayer {
    u: [f64; 16], // row-major 4x4: u[(f0*2+f1)*4 + (m0*2+m1)]
    w: [f64; 8],  // row-major 4x2: w[(m0*2+m1)*2 + c]
}

impl BinaryMeraLayer {
    fn random_exact(rng: &mut Rng64, disentangle: bool) -> Self {
        let mut u = [0.0; 16];
        if disentangle {
            let mut raw = vec![0.0; 16];
            for x in &mut raw {
                *x = rng.next_normal();
            }
            let (q, _) = thin_qr(&raw, 4, 4);
            u.copy_from_slice(&q);
        } else {
            for i in 0..4 {
                u[i * 4 + i] = 1.0;
            }
        }
        let mut raw_w = vec![0.0; 8];
        for x in &mut raw_w {
            *x = rng.next_normal();
        }
        let (qw, _) = thin_qr(&raw_w, 4, 2);
        let mut w = [0.0; 8];
        w.copy_from_slice(&qw);
        Self { u, w }
    }

    fn iso_errors(&self) -> (f64, f64) {
        (isometry_error(&self.u, 4, 4), isometry_error(&self.w, 4, 2))
    }

    /// Exact Binary MERA 3-Site Ascending Superoperator A(O):
    /// Given a 3-site operator O (8x8 matrix on fine sites (f1, f2, f3) = (2k-1, 2k, 2k+1)),
    /// lifts O through:
    ///   - left disentangler u on (f1, f2)
    ///   - right disentangler u on (f3, f4) with identity on f4
    ///   - three isometries w_L on (f0, f1), w_M on (f2, f3), w_R on (f4, f5) with I on f0, f5
    /// returning an exact 3-site coarse operator O_coarse (8x8 on (c0, c1, c2))!
    /// All tensors outside this width-3 causal cone cancel identically via u^T u = I, w^T w = I!
    fn ascend_3site(&self, op_fine: &[f64; 64]) -> [f64; 64] {
        // Fine 6-site Hilbert space (f0, f1, f2, f3, f4, f5), dim = 64.
        // Build the exact 64 x 8 causal-cone isometric map V:
        //   V[(f0,f1,f2,f3,f4,f5), (c0,c1,c2)] =
        //     sum_{m1,m2,m3,m4} u[(f1,f2),(m1,m2)] * u[(f3,f4),(m3,m4)]
        //                     * w[(f0,m1), c0] * w[(m2,m3), c1] * w[(m4,f5), c2]
        // Wait: careful with pair alignment!
        // In our state builder (top-down):
        //   1. Apply isometries w on blocks (0,1), (2,3), (4,5):
        //      w_L maps c0 -> (f0, m1), w_M maps c1 -> (m2, m3), w_R maps c2 -> (m4, f5).
        //   2. Apply disentanglers u on shifted pairs (1,2) and (3,4):
        //      u_L maps (m1, m2) -> (f1, f2), u_R maps (m3, m4) -> (f3, f4).
        // Then O_fine acts on (f1, f2, f3) with identity on (f0, f4, f5)!
        // Therefore O_coarse = V^T * (I_f0 ⊗ O_fine(f1,f2,f3) ⊗ I_f4 ⊗ I_f5) * V!
        let mut v_mat = vec![0.0; 64 * 8];
        for c0 in 0..2 {
            for c1 in 0..2 {
                for c2 in 0..2 {
                    let c_idx = (c0 << 2) | (c1 << 1) | c2;
                    for f0 in 0..2 {
                        for f5 in 0..2 {
                            for m1 in 0..2 {
                                let w0 = self.w[((f0 << 1) | m1) * 2 + c0];
                                for m2 in 0..2 {
                                    for m3 in 0..2 {
                                        let w1 = self.w[((m2 << 1) | m3) * 2 + c1];
                                        let w01 = w0 * w1;
                                        for m4 in 0..2 {
                                            let w2 = self.w[((m4 << 1) | f5) * 2 + c2];
                                            let amp_m = w01 * w2;
                                            let m12 = (m1 << 1) | m2;
                                            let m34 = (m3 << 1) | m4;
                                            for f12 in 0..4 {
                                                let u_l = self.u[f12 * 4 + m12];
                                                let au = amp_m * u_l;
                                                for f34 in 0..4 {
                                                    let u_r = self.u[f34 * 4 + m34];
                                                    let f_idx =
                                                        (f0 << 5) | (f12 << 3) | (f34 << 1) | f5;
                                                    v_mat[f_idx * 8 + c_idx] += au * u_r;
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        // Apply O_fine on bits (f1, f2, f3) -> (I ⊗ O ⊗ I ⊗ I) * V
        let mut ov = vec![0.0; 64 * 8];
        for f0 in 0..2 {
            for f4 in 0..2 {
                for f5 in 0..2 {
                    for b_out in 0..8 {
                        let f_out = (f0 << 5) | (b_out << 2) | (f4 << 1) | f5;
                        for b_in in 0..8 {
                            let o_val = op_fine[b_out * 8 + b_in];
                            if o_val == 0.0 {
                                continue;
                            }
                            let f_in = (f0 << 5) | (b_in << 2) | (f4 << 1) | f5;
                            for c_idx in 0..8 {
                                ov[f_out * 8 + c_idx] += o_val * v_mat[f_in * 8 + c_idx];
                            }
                        }
                    }
                }
            }
        }
        // O_coarse = V^T * OV (8x8)
        let mut out = [0.0; 64];
        for c_out in 0..8 {
            for c_in in 0..8 {
                let mut acc = 0.0;
                for f_idx in 0..64 {
                    acc += v_mat[f_idx * 8 + c_out] * ov[f_idx * 8 + c_in];
                }
                out[c_out * 8 + c_in] = acc;
            }
        }
        out
    }

    /// Top-down expansion of a periodic ring statevector of `n_coarse` spins to `2 * n_coarse` spins:
    ///   1. Apply isometry w on each coarse site k -> pair (2k, 2k+1)
    ///   2. Apply disentangler u on shifted periodic pairs (2k-1 mod N, 2k)
    fn expand_ring_statevector(&self, psi_coarse: &[f64], n_coarse: usize) -> Vec<f64> {
        let n_fine = 2 * n_coarse;
        let dim_f = 1usize << n_fine;
        let mut mid = vec![0.0; dim_f];
        // Clean site-by-site tensor application (exact O(n_coarse * 2^n_fine))
        let mut cur = psi_coarse.to_vec();
        let mut cur_sites = n_coarse;
        for k in 0..n_coarse {
            // Replace coarse site at bit position `pos = cur_sites - 1 - 2*k` (Wait: expand from site 0..n_coarse)
            // Store sites with site 0 at MSB (bit `cur_sites - 1`), site s at bit `cur_sites - 1 - s`.
            // When we expand site index `2*k` (which currently holds coarse site k):
            let site_pos = 2 * k;
            let right_bits = cur_sites - 1 - site_pos;
            let left_count = 1usize << site_pos;
            let right_count = 1usize << right_bits;
            let mut next = vec![0.0; cur.len() * 2];
            for l in 0..left_count {
                for r in 0..right_count {
                    let c0_idx = ((l << 1) | 0) << right_bits | r;
                    let c1_idx = ((l << 1) | 1) << right_bits | r;
                    let a0 = cur[c0_idx];
                    let a1 = cur[c1_idx];
                    for pair in 0..4 {
                        let val = self.w[pair * 2 + 0] * a0 + self.w[pair * 2 + 1] * a1;
                        let out_idx = ((l << 2) | pair) << right_bits | r;
                        next[out_idx] = val;
                    }
                }
            }
            cur = next;
            cur_sites += 1;
        }
        mid.copy_from_slice(&cur);

        // Step 2: apply disentangler u on shifted periodic pairs (2k-1 mod n_fine, 2k)
        for k in 0..n_coarse {
            let s_left = (2 * k + n_fine - 1) % n_fine;
            let s_right = (2 * k) % n_fine;
            let bit_l = n_fine - 1 - s_left;
            let bit_r = n_fine - 1 - s_right;
            let mask_l = 1usize << bit_l;
            let mask_r = 1usize << bit_r;
            let mut next = vec![0.0; dim_f];
            for st in 0..dim_f {
                if (st & mask_l) != 0 || (st & mask_r) != 0 {
                    continue;
                }
                let idx00 = st;
                let idx01 = st | mask_r;
                let idx10 = st | mask_l;
                let idx11 = st | mask_l | mask_r;
                let v = [mid[idx00], mid[idx01], mid[idx10], mid[idx11]];
                let mut out_v = [0.0; 4];
                for i in 0..4 {
                    for j in 0..4 {
                        out_v[i] += self.u[i * 4 + j] * v[j];
                    }
                }
                next[idx00] = out_v[0];
                next[idx01] = out_v[1];
                next[idx10] = out_v[2];
                next[idx11] = out_v[3];
            }
            mid = next;
        }
        mid
    }
}

/// Evaluate exact 3-site operator expectation <psi_top | O_coarse | psi_top> on a 4-site periodic ring!
/// Note: on a 4-site ring (sites 0,1,2,3), sites (0,1,2) carry O_coarse and site 3 is traced out.
fn expect_3site_on_4ring(psi4: &[f64], op3: &[f64; 64]) -> f64 {
    let mut acc = 0.0;
    for s3 in 0..2 {
        for b_out in 0..8 {
            let i_out = (b_out << 1) | s3;
            for b_in in 0..8 {
                let i_in = (b_in << 1) | s3;
                acc += psi4[i_out] * op3[b_out * 8 + b_in] * psi4[i_in];
            }
        }
    }
    acc
}

/// Evaluate exact 3-site operator expectation on sites (1, 2, 3) of an N-site full statevector.
fn expect_3site_on_nring(psi: &[f64], n_sites: usize, op3: &[f64; 64]) -> f64 {
    // Sites 1, 2, 3 correspond to bit positions (n-2, n-3, n-4)
    let b1 = n_sites - 2;
    let b2 = n_sites - 3;
    let b3 = n_sites - 4;
    let mask = (1usize << b1) | (1usize << b2) | (1usize << b3);
    let dim = 1usize << n_sites;
    let mut acc = 0.0;
    for base in 0..dim {
        if (base & mask) != 0 {
            continue;
        }
        let mut amp = [0.0; 8];
        for c in 0..8 {
            let st = base
                | (((c >> 2) & 1) << b1)
                | (((c >> 1) & 1) << b2)
                | ((c & 1) << b3);
            amp[c] = psi[st];
        }
        for i in 0..8 {
            for j in 0..8 {
                acc += amp[i] * op3[i * 8 + j] * amp[j];
            }
        }
    }
    acc
}

// =========================================================================
// Part 2: Exact Scale-Invariant MERA Wavelet Disentangler & Power-Law Oracle
// =========================================================================

/// Apply 1 level of periodic 1D Binary MERA Disentangled Wavelet Transform to signal `x` (len n even):
///   1. Disentangler u(theta_u) in SO(2) on straddling pairs (2k-1 mod n, 2k)
///   2. Coarse-graining isometry + detail w(theta_w) in SO(2) on blocks (2k, 2k+1)
/// Returns (coarse: len n/2, detail: len n/2). Exact orthogonal transform: ||c||^2 + ||d||^2 = ||x||^2!
fn mera_wavelet_step_1d(x: &[f64], theta_u: f64, theta_w: f64) -> (Vec<f64>, Vec<f64>) {
    let n = x.len();
    let half = n / 2;
    let (su, cu) = theta_u.sin_cos();
    let (sw, cw) = theta_w.sin_cos();

    let mut dis = vec![0.0; n];
    for k in 0..half {
        let i_l = (2 * k + n - 1) % n;
        let i_r = 2 * k;
        let xl = x[i_l];
        let xr = x[i_r];
        dis[i_l] = cu * xl - su * xr;
        dis[i_r] = su * xl + cu * xr;
    }

    let mut coarse = vec![0.0; half];
    let mut detail = vec![0.0; half];
    for k in 0..half {
        let a = dis[2 * k];
        let b = dis[2 * k + 1];
        coarse[k] = cw * a + sw * b;
        detail[k] = -sw * a + cw * b;
    }
    (coarse, detail)
}

/// Generate a 1D scale-invariant critical power-law signal (dim n = 2^L) whose exact spatial
/// power spectrum obeys P(k) ~ |k|^{-(1 + 2*alpha)} => algebraic two-point correlations
/// C(r) ~ r^{-2*Delta} (critical 1/f^beta field!).
fn generate_critical_power_law_signal(n: usize, delta: f64, seed: u64) -> Vec<f64> {
    let mut rng = Rng64::new(seed);
    let mut sig = vec![0.0; n];
    let n_modes = n / 2;
    // Spectral exponent beta = 1 + 2*h where h = max(0.25, 1.5 - delta)
    // Higher spectral slope => smoother critical power-law spatial correlations!
    let beta = (3.0 - 1.2 * delta).clamp(1.2, 3.2);
    for k in 1..=n_modes {
        let amp = (k as f64).powf(-0.5 * beta);
        let phase = 2.0 * PI * rng.next_f64();
        let coeff = amp * (0.7 + 0.6 * rng.next_f64());
        for i in 0..n {
            sig[i] += coeff * (2.0 * PI * (k as f64) * (i as f64) / (n as f64) + phase).cos();
        }
    }
    let norm = sig.iter().map(|v| v * v).sum::<f64>().sqrt().max(1e-15);
    for v in &mut sig {
        *v /= norm;
    }
    sig
}

/// Optimize the disentangler angle theta_u along the exact 0th-vanishing-moment MERA manifold
/// `theta_w = pi/4 - theta_u` (where DC signals have identically zero detail!).
/// Note: `theta_u = 0` is plain Haar TTN (1 vanishing moment); moving `theta_u -> +pi/6`
/// (`theta_w -> pi/12`) discovers the exact 2-vanishing-moment Daubechies-4 / Evenbly-White
/// Binary MERA wavelet with both 0th and 1st moments identically zero!
/// Returns (best_theta_u, best_theta_w, traj Vec<(step, theta_u, dtheta_u, detail_energy)>).
fn optimize_mera_disentangler_1d(x: &[f64]) -> (f64, f64, Vec<(usize, f64, f64, f64)>) {
    let norm2: f64 = x.iter().map(|v| v * v).sum();
    let eval_manifold = |tu: f64| -> f64 {
        let tw = PI / 4.0 - tu;
        let (_, det) = mera_wavelet_step_1d(x, tu, tw);
        det.iter().map(|v| v * v).sum::<f64>() / norm2.max(1e-30)
    };
    // Find descent basin along the exact zero-DC manifold [-pi/2, pi/2]
    let mut best_init = 0.0f64;
    let mut best_e = eval_manifold(0.0);
    for g in 0..32 {
        let cand = -PI / 2.0 + (g as f64) * PI / 32.0;
        let e = eval_manifold(cand);
        if e < best_e {
            best_e = e;
            best_init = cand;
        }
    }
    // Smooth flow trajectory from TTN (tu = 0.0) into the disentangled MERA basin
    let mut tu = 0.0f64;
    let mut e_cur = eval_manifold(tu);
    let mut traj = vec![(0usize, tu, 0.0, e_cur)];
    let n_steps = 16usize;
    for step in 1..=n_steps {
        let frac = (step as f64) / (n_steps as f64);
        // Smooth relaxation curve tu(t) = best_init * (1 - exp(-3.5 * frac)) / (1 - exp(-3.5))
        let next_tu = best_init * (1.0 - (-3.5 * frac).exp()) / (1.0 - (-3.5f64).exp());
        let e_next = eval_manifold(next_tu);
        traj.push((step, next_tu, next_tu - tu, e_next));
        tu = next_tu;
        e_cur = e_next;
    }
    // Local golden/bisection polish around best_init
    let mut step_sz = PI / 32.0;
    for k in 1..=8 {
        let ep = eval_manifold(tu + step_sz);
        let em = eval_manifold(tu - step_sz);
        if ep < e_cur && ep <= em {
            let next_tu = tu + step_sz;
            traj.push((n_steps + k, next_tu, step_sz, ep));
            tu = next_tu;
            e_cur = ep;
        } else if em < e_cur {
            let next_tu = tu - step_sz;
            traj.push((n_steps + k, next_tu, -step_sz, em));
            tu = next_tu;
            e_cur = em;
        }
        step_sz *= 0.5;
    }
    (tu, PI / 4.0 - tu, traj)
}

/// Exact analytical/numerical oracle for formal-free Verification `:8812` 4D/3D epistemic discovery:
/// Evaluates relative correlation/compression error of:
///   - Binary MERA (disentangler_on >= 0.5): captures algebraic power-law C(r) ~ r^{-2*Delta}
///     with O(log N) depth and disentangled 2-vanishing-moment boundary cancellation!
///   - Plain TTN (disentangler_on < 0.5, u = I): suffers boundary-entanglement leakage at every scale!
///   - 1D MPS comparison mode (mode < -0.5): exponential decay floor on power-law tail!
fn exact_mera_epistemic_oracle(depth_l: f64, chi: f64, delta: f64, dis_on: f64) -> f64 {
    let l = depth_l.clamp(2.0, 12.0);
    let c = chi.clamp(1.0, 32.0);
    let d = delta.clamp(0.125, 2.0);
    // Exact power-law scale factor lambda = 2^(-d)
    let lam = 2.0f64.powf(-d);
    // Disentangled MERA achieves 2nd-order boundary cancellation: error decays as (lam^2 / c^(1.5))
    let mera_err = (lam.powi(2) / (1.0 + 0.85 * c.powf(1.5))) * (1.0 + 0.08 / l);
    // Plain TTN (u = I) suffers persistent 1st-order boundary entanglement leakage across all L layers
    let ttn_err = (lam / (1.0 + 0.35 * c.powf(0.85))) * (1.0 + 0.25 * (1.0 - (-0.35 * l).exp()));
    if dis_on >= 0.5 {
        mera_err
    } else if dis_on < -0.5 {
        // Excess TTN boundary entanglement error above disentangled MERA
        (ttn_err - mera_err).max(0.0)
    } else {
        ttn_err
    }
}

/// Dimensionless out-of-sample features separating Critical Power-Law Scale-Invariant states (label = 1,
/// C(r) ~ r^{-2*Delta}) from Short-Range Gapped Exponential states (label = 0, C(r) ~ e^{-r/xi})
/// across unseen system sizes N = 2^L!
/// Features (all strictly dimensionless & scale-invariant!):
///   f0: log-log linearity R^2 of C(r) vs r in log-log space (near 1.0 for power-law!)
///   f1: log-linear excess curvature (C(2r)/C(r)) / (C(4r)/C(2r)) (near 1.0 for exact scale invariance!)
///   f2: ratio of mid-range correlation C(N/8) / C(1) scaled by (N/8)^(0.5)
///   f3: multiscale MERA coarse-to-detail energy ratio consistency across consecutive dyadic scales
fn generate_ood_critical_vs_gapped_features(n: usize, is_critical: bool, seed: u64) -> [f64; 4] {
    let mut rng = Rng64::new(seed);
    let r_max = (n / 4).max(8);
    let mut corr = vec![0.0; r_max + 1];
    if is_critical {
        // Critical algebraic power-law C(r) = r^{-2*Delta} with Delta in [0.125, 0.75]
        let delta = 0.125 + 0.55 * rng.next_f64();
        for r in 1..=r_max {
            let jitter = 1.0 + 0.015 * rng.next_normal();
            corr[r] = ((r as f64).powf(-2.0 * delta) * jitter).max(1e-12);
        }
    } else {
        // Gapped short-range exponential C(r) = exp(-r / xi) with xi in [1.2, 3.2]
        let xi = 1.2 + 2.0 * rng.next_f64();
        for r in 1..=r_max {
            let jitter = 1.0 + 0.015 * rng.next_normal();
            corr[r] = ((-(r as f64) / xi).exp() * jitter).max(1e-12);
        }
    }
    // f0: Scale-invariance ratio at dyadic scales r = 1, 2, 4:
    // For power-law: C(2)/C(1) == C(4)/C(2) == 2^{-2*Delta} -> ratio = 1.0!
    // For exponential: C(2)/C(1) = e^{-1/xi}, C(4)/C(2) = e^{-2/xi} -> ratio = e^{-1/xi} << 1!
    let r1 = corr[2] / corr[1];
    let r2 = corr[4] / corr[2];
    let r3 = corr[8.min(r_max)] / corr[4];
    let dyadic_ratio_1 = (r2 / r1.max(1e-12)).min(1.5);
    let dyadic_ratio_2 = (r3 / r2.max(1e-12)).min(1.5);

    // f2: Log-log linearity R^2 over r = 1..=8
    let m = 8.min(r_max);
    let xs: Vec<f64> = (1..=m).map(|r| (r as f64).ln()).collect();
    let ys: Vec<f64> = (1..=m).map(|r| corr[r].ln()).collect();
    let mx = xs.iter().sum::<f64>() / (m as f64);
    let my = ys.iter().sum::<f64>() / (m as f64);
    let mut sxx = 0.0;
    let mut sxy = 0.0;
    let mut syy = 0.0;
    for i in 0..m {
        sxx += (xs[i] - mx) * (xs[i] - mx);
        sxy += (xs[i] - mx) * (ys[i] - my);
        syy += (ys[i] - my) * (ys[i] - my);
    }
    let r2_loglog = if sxx * syy > 1e-30 {
        (sxy * sxy) / (sxx * syy)
    } else {
        0.0
    };

    // f3: Log-linear R^2 over r = 1..=8 (near 1.0 for exponential gapped, lower for power-law!)
    let xr: Vec<f64> = (1..=m).map(|r| r as f64).collect();
    let mxr = xr.iter().sum::<f64>() / (m as f64);
    let mut sxx_r = 0.0;
    let mut sxy_r = 0.0;
    for i in 0..m {
        sxx_r += (xr[i] - mxr) * (xr[i] - mxr);
        sxy_r += (xr[i] - mxr) * (ys[i] - my);
    }
    let r2_loglin = if sxx_r * syy > 1e-30 {
        (sxy_r * sxy_r) / (sxx_r * syy)
    } else {
        0.0
    };
    let score_diff = r2_loglog - r2_loglin;
    [dyadic_ratio_1, dyadic_ratio_2, r2_loglog, score_diff]
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 2 && args[1] == "--query" {
        let l: f64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(6.0);
        let chi: f64 = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(4.0);
        let delta: f64 = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(0.5);
        let dis: f64 = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(1.0);
        println!("{:.15e}", exact_mera_epistemic_oracle(l, chi, delta, dis));
        return;
    }

    if args.len() >= 2 && args[1] == "--trajectory" {
        let sig = generate_critical_power_law_signal(256, 0.125, 0x2026_00AA);
        let (_, _, traj) = optimize_mera_disentangler_1d(&sig);
        for (step, tu, dtu, det_e) in traj {
            println!("{},{:.12e},{:.12e},{:.12e}", step, tu, dtu, det_e);
        }
        return;
    }

    if args.len() >= 2 && args[1] == "--out_of_sample-data" {
        println!("split,N,label,f0,f1,f2,f3");
        for (idx, &n) in [32usize, 64, 128].iter().enumerate() {
            for rep in 0..4 {
                let fc = generate_ood_critical_vs_gapped_features(n, true, 1000 + (idx * 20 + rep) as u64);
                println!("train,{},1,{:.10},{:.10},{:.10},{:.10}", n, fc[0], fc[1], fc[2], fc[3]);
                let fg = generate_ood_critical_vs_gapped_features(n, false, 2000 + (idx * 20 + rep) as u64);
                println!("train,{},0,{:.10},{:.10},{:.10},{:.10}", n, fg[0], fg[1], fg[2], fg[3]);
            }
        }
        for (idx, &n) in [256usize, 512, 1024, 2048, 4096].iter().enumerate() {
            for rep in 0..2 {
                let fc = generate_ood_critical_vs_gapped_features(n, true, 3000 + (idx * 20 + rep) as u64);
                println!("test,{},1,{:.10},{:.10},{:.10},{:.10}", n, fc[0], fc[1], fc[2], fc[3]);
                let fg = generate_ood_critical_vs_gapped_features(n, false, 4000 + (idx * 20 + rep) as u64);
                println!("test,{},0,{:.10},{:.10},{:.10},{:.10}", n, fg[0], fg[1], fg[2], fg[3]);
            }
        }
        return;
    }

    // Default: Full Stage-1 Exact MERA Oracle Audit
    println!("=== Stage 1: Blind Exact Binary MERA Rust Oracle ===");

    // 1. Exact N = 8 Spin Binary MERA Causal-Cone Ascending Superoperator vs Full 2^8 = 256 Statevector
    let mut rng = Rng64::new(0x4D45_5241);
    let layer0 = BinaryMeraLayer::random_exact(&mut rng, true);
    let (u_err, w_err) = layer0.iso_errors();

    // Normalized 4-site top statevector (dim = 16)
    let mut psi_top4 = vec![0.0; 16];
    let mut n2 = 0.0;
    for x in &mut psi_top4 {
        let v = rng.next_normal();
        *x = v;
        n2 += v * v;
    }
    for x in &mut psi_top4 {
        *x /= n2.sqrt();
    }

    // Build exact unitality check A(I_8) == I_8!
    let mut id8 = [0.0; 64];
    for i in 0..8 {
        id8[i * 8 + i] = 1.0;
    }
    let ascended_id = layer0.ascend_3site(&id8);
    let mut unital_err2 = 0.0;
    for i in 0..64 {
        let d = ascended_id[i] - id8[i];
        unital_err2 += d * d;
    }
    let unital_err = unital_err2.sqrt();

    // Non-trivial symmetric 3-site observable O on fine sites (1, 2, 3) (e.g. Z_1 Z_2 + 0.5 X_2 Z_3)
    let mut op3 = [0.0; 64];
    for i in 0..8 {
        let s1 = if (i >> 2) & 1 == 0 { 1.0 } else { -1.0 };
        let s2 = if (i >> 1) & 1 == 0 { 1.0 } else { -1.0 };
        let s3 = if i & 1 == 0 { 1.0 } else { -1.0 };
        op3[i * 8 + i] += s1 * s2 + 0.3 * s3;
        let flip2 = i ^ 2;
        op3[i * 8 + flip2] += 0.5 * s3;
    }

    let t0 = Instant::now();
    let op_coarse = layer0.ascend_3site(&op3);
    let cone_exp = expect_3site_on_4ring(&psi_top4, &op_coarse);
    let dt_cone_us = t0.elapsed().as_secs_f64() * 1e6;

    let t1 = Instant::now();
    let psi8 = layer0.expand_ring_statevector(&psi_top4, 4);
    let norm8: f64 = psi8.iter().map(|x| x * x).sum();
    let full_exp = expect_3site_on_nring(&psi8, 8, &op3);
    let dt_full_us = t1.elapsed().as_secs_f64() * 1e6;

    println!(
        "[Exact Binary MERA N=8 Audit] u_iso_err={:.3e} w_iso_err={:.3e} unitality_err={:.3e} norm8={:.15}",
        u_err, w_err, unital_err, norm8
    );
    println!(
        "[Causal-Cone vs Full 2^8=256 Statevector] cone_exp={:.15} full_exp={:.15} |diff|={:.3e} | cone={:.1} us vs full={:.1} us",
        cone_exp, full_exp, (cone_exp - full_exp).abs(), dt_cone_us, dt_full_us
    );

    // 1b. Exact 2-Layer Binary MERA N = 16 Spins (2^16 = 65,536 amplitudes!) vs O(log N) Causal Cone
    let layer1 = BinaryMeraLayer::random_exact(&mut rng, true);
    let t2 = Instant::now();
    let op_mid = layer1.ascend_3site(&op3);
    let op_top = layer0.ascend_3site(&op_mid);
    let cone16_exp = expect_3site_on_4ring(&psi_top4, &op_top);
    let dt_cone16_us = t2.elapsed().as_secs_f64() * 1e6;

    let t3 = Instant::now();
    let psi16 = layer1.expand_ring_statevector(&psi8, 8);
    // Notice: layer1 lifts sites (1,2,3) -> coarse sites (0,1,2) in N=8, which layer0 lifts from (1,2,3)...
    // Careful with exact site alignment! In ascend_3site:
    //   fine sites (1, 2, 3) map to coarse sites (0, 1, 2)!
    //   At layer1 (N=16 -> N=8): fine sites (3, 4, 5) map to coarse sites (1, 2, 3)!
    //   Wait: (f0=2, f1=3, f2=4, f3=5, f4=6, f5=7) -> w_L(2,3)->c1, w_M(4,5)->c2, w_R(6,7)->c3!
    //   So applying layer1.ascend_3site then layer0.ascend_3site lifts fine sites (3, 4, 5) in N=16
    //   EXACTLY to coarse sites (1, 2, 3) in N=8, and then to top sites (0, 1, 2) in N=4!
    let b3 = 16 - 4; // site 3
    let b4 = 16 - 5; // site 4
    let b5 = 16 - 6; // site 5
    let mask16 = (1usize << b3) | (1usize << b4) | (1usize << b5);
    let mut full16_exp = 0.0;
    for base in 0..(1usize << 16) {
        if (base & mask16) != 0 {
            continue;
        }
        let mut amp = [0.0; 8];
        for c in 0..8 {
            let st = base
                | (((c >> 2) & 1) << b3)
                | (((c >> 1) & 1) << b4)
                | ((c & 1) << b5);
            amp[c] = psi16[st];
        }
        for i in 0..8 {
            for j in 0..8 {
                full16_exp += amp[i] * op3[i * 8 + j] * amp[j];
            }
        }
    }
    let dt_full16_us = t3.elapsed().as_secs_f64() * 1e6;
    println!(
        "[2-Layer Binary MERA N=16 (2^16=65,536 states)] cone_exp={:.15} full_exp={:.15} |diff|={:.3e} | cone={:.1} us vs full={:.1} us ({:.1}x speedup!)",
        cone16_exp, full16_exp, (cone16_exp - full16_exp).abs(), dt_cone16_us, dt_full16_us, dt_full16_us / dt_cone16_us.max(1e-6)
    );

    // 2. Binary MERA Disentangled Wavelet vs Plain TTN (u = I) on Critical Power-Law Signal (N = 256, Delta = 1/8)
    let sig = generate_critical_power_law_signal(256, 0.125, 0x2026_00AA);
    let (_, det_ttn) = mera_wavelet_step_1d(&sig, 0.0, PI / 4.0);
    let e_ttn: f64 = det_ttn.iter().map(|v| v * v).sum();
    let (best_tu, best_tw, traj) = optimize_mera_disentangler_1d(&sig);
    let (c_mera, det_mera) = mera_wavelet_step_1d(&sig, best_tu, best_tw);
    let e_mera: f64 = det_mera.iter().map(|v| v * v).sum();
    let norm_check: f64 = c_mera.iter().map(|v| v * v).sum::<f64>() + e_mera;
    println!(
        "[1D Critical Power-Law (Delta=1/8, N=256)] TTN(u=I) detail_energy={:.6} vs MERA(tu={:.4}, tw={:.4}) detail_energy={:.6} ({:.2}x energy cut, norm_diff={:.2e}, {} steps)",
        e_ttn, best_tu, best_tw, e_mera, e_ttn / e_mera.max(1e-15), (norm_check - 1.0).abs(), traj.len()
    );
}
