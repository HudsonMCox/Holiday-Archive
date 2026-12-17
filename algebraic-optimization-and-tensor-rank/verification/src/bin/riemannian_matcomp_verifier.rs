//! Stage 1 Blind Exact Rust Oracle (Round 2 — Math Frontier #9):
//! Riemannian Fixed-Rank Matrix Completion (M_r) — Vandereycken (2013) Tangent-Space
//! Conjugate Gradient, Exact Candes-Recht Incoherence Obstructions, & Sparse 4D
//! Lightfield / BRDF Reconstruction (< 10% Samples on 128x128, 25%-35% on 48x48).
//! STRICTLY ZERO Twistor Theory.

use std::f64::consts::PI;
use std::time::Instant;

// =========================================================================
// Deterministic PRNG (SplitMix64)
// =========================================================================

struct Rng(u64);
impl Rng {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn f64(&mut self) -> f64 {
        (self.next_u64() >> 11) as f64 / ((1u64 << 53) as f64)
    }
    fn gauss(&mut self) -> f64 {
        let u1 = self.f64().max(1e-12);
        let u2 = self.f64();
        (-2.0 * u1.ln()).sqrt() * (2.0 * PI * u2).cos()
    }
}

// =========================================================================
// Linear Algebra Primitives (Thin QR, Symmetric Jacobi Eigen, Small SVD)
// =========================================================================

/// Thin Modified Gram-Schmidt QR (two passes for machine-precision orthogonality)
/// on `A` of shape `m x k` (row-major). Returns `(Q [m x k], R [k x k])`.
fn thin_qr(a: &[f64], m: usize, k: usize) -> (Vec<f64>, Vec<f64>) {
    let mut q = a.to_vec();
    let mut r = vec![0.0; k * k];
    for j in 0..k {
        // Two-pass MGS for < 1e-15 orthogonality
        for _pass in 0..2 {
            for i in 0..j {
                let mut dot = 0.0;
                for row in 0..m {
                    dot += q[row * k + i] * q[row * k + j];
                }
                r[i * k + j] += dot;
                for row in 0..m {
                    q[row * k + j] -= dot * q[row * k + i];
                }
            }
        }
        let mut nrm2 = 0.0;
        for row in 0..m {
            let v = q[row * k + j];
            nrm2 += v * v;
        }
        let nrm = nrm2.sqrt();
        r[j * k + j] = nrm;
        if nrm > 1e-15 {
            let inv = 1.0 / nrm;
            for row in 0..m {
                q[row * k + j] *= inv;
            }
        } else {
            for row in 0..m {
                q[row * k + j] = 0.0;
            }
        }
    }
    (q, r)
}

/// Cyclic Jacobi eigendecomposition of symmetric `n x n` matrix `A`.
/// Returns `(eigenvalues, eigenvectors_as_columns [n x n])` sorted descending by eigenvalue.
fn jacobi_sym_eigen(a_in: &[f64], n: usize) -> (Vec<f64>, Vec<f64>) {
    let mut a = a_in.to_vec();
    let mut v = vec![0.0; n * n];
    for i in 0..n {
        v[i * n + i] = 1.0;
    }
    for _sweep in 0..60 {
        let mut max_off = 0.0f64;
        for p in 0..n {
            for q in (p + 1)..n {
                let apq = a[p * n + q];
                if apq.abs() > max_off {
                    max_off = apq.abs();
                }
                if apq.abs() < 1e-15 {
                    continue;
                }
                let app = a[p * n + p];
                let aqq = a[q * n + q];
                let tau = (aqq - app) / (2.0 * apq);
                let t = if tau >= 0.0 {
                    1.0 / (tau + (1.0 + tau * tau).sqrt())
                } else {
                    -1.0 / (-tau + (1.0 + tau * tau).sqrt())
                };
                let c = 1.0 / (1.0 + t * t).sqrt();
                let s = t * c;

                a[p * n + p] = app - t * apq;
                a[q * n + q] = aqq + t * apq;
                a[p * n + q] = 0.0;
                a[q * n + p] = 0.0;

                for k in 0..n {
                    if k != p && k != q {
                        let akp = a[k * n + p];
                        let akq = a[k * n + q];
                        a[k * n + p] = c * akp - s * akq;
                        a[p * n + k] = a[k * n + p];
                        a[k * n + q] = s * akp + c * akq;
                        a[q * n + k] = a[k * n + q];
                    }
                }
                for k in 0..n {
                    let vkp = v[k * n + p];
                    let vkq = v[k * n + q];
                    v[k * n + p] = c * vkp - s * vkq;
                    v[k * n + q] = s * vkp + c * vkq;
                }
            }
        }
        if max_off < 1e-14 {
            break;
        }
    }
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by(|&i, &j| {
        a[j * n + j]
            .partial_cmp(&a[i * n + i])
            .unwrap_or(std::cmp::Ordering::Equal)
    });
    let mut vals = vec![0.0; n];
    let mut vecs = vec![0.0; n * n];
    for (col, &idx) in order.iter().enumerate() {
        vals[col] = a[idx * n + idx];
        for row in 0..n {
            vecs[row * n + col] = v[row * n + idx];
        }
    }
    (vals, vecs)
}

/// Full SVD of square `n x n` matrix `K` via one-sided Jacobi on `K^T K` (exact for small `2r x 2r` core!).
/// Returns `(U [n x n], S [n], V [n x n])` with `K = U diag(S) V^T`.
fn small_svd(k_mat: &[f64], n: usize) -> (Vec<f64>, Vec<f64>, Vec<f64>) {
    // One-sided Jacobi SVD directly on K (avoids squaring condition number!)
    let mut u = k_mat.to_vec();
    let mut v = vec![0.0; n * n];
    for i in 0..n {
        v[i * n + i] = 1.0;
    }
    for _sweep in 0..50 {
        let mut converged = true;
        for p in 0..n {
            for q in (p + 1)..n {
                let mut alpha = 0.0;
                let mut beta = 0.0;
                let mut gamma = 0.0;
                for i in 0..n {
                    let up = u[i * n + p];
                    let uq = u[i * n + q];
                    alpha += up * up;
                    beta += uq * uq;
                    gamma += up * uq;
                }
                if gamma.abs() <= 1e-15 * (alpha * beta).sqrt().max(1e-30) {
                    continue;
                }
                converged = false;
                let zeta = (beta - alpha) / (2.0 * gamma);
                let t = if zeta >= 0.0 {
                    1.0 / (zeta + (1.0 + zeta * zeta).sqrt())
                } else {
                    -1.0 / (-zeta + (1.0 + zeta * zeta).sqrt())
                };
                let c = 1.0 / (1.0 + t * t).sqrt();
                let s = t * c;
                for i in 0..n {
                    let up = u[i * n + p];
                    let uq = u[i * n + q];
                    u[i * n + p] = c * up - s * uq;
                    u[i * n + q] = s * up + c * uq;
                    let vp = v[i * n + p];
                    let vq = v[i * n + q];
                    v[i * n + p] = c * vp - s * vq;
                    v[i * n + q] = s * vp + c * vq;
                }
            }
        }
        if converged {
            break;
        }
    }
    let mut sigma = vec![0.0; n];
    for j in 0..n {
        let mut nrm2 = 0.0;
        for i in 0..n {
            nrm2 += u[i * n + j] * u[i * n + j];
        }
        sigma[j] = nrm2.sqrt();
        if sigma[j] > 1e-15 {
            let inv = 1.0 / sigma[j];
            for i in 0..n {
                u[i * n + j] *= inv;
            }
        }
    }
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by(|&i, &j| {
        sigma[j]
            .partial_cmp(&sigma[i])
            .unwrap_or(std::cmp::Ordering::Equal)
    });
    let mut u_s = vec![0.0; n * n];
    let mut v_s = vec![0.0; n * n];
    let mut s_s = vec![0.0; n];
    for (col, &idx) in order.iter().enumerate() {
        s_s[col] = sigma[idx];
        for row in 0..n {
            u_s[row * n + col] = u[row * n + idx];
            v_s[row * n + col] = v[row * n + idx];
        }
    }
    (u_s, s_s, v_s)
}

// =========================================================================
// Vandereycken (2013) Riemannian Fixed-Rank Manifold M_r Engine
// =========================================================================

#[derive(Clone)]
struct FixedRankPoint {
    m: usize,
    n: usize,
    r: usize,
    u: Vec<f64>,     // m x r
    sigma: Vec<f64>, // r
    v: Vec<f64>,     // n x r
}

#[derive(Clone)]
struct TangentVec {
    m_mat: Vec<f64>, // r x r
    u_p: Vec<f64>,   // m x r (U^T U_p = 0)
    v_p: Vec<f64>,   // n x r (V^T V_p = 0)
}

impl FixedRankPoint {
    fn eval_entry(&self, i: usize, j: usize) -> f64 {
        let mut s = 0.0;
        let r = self.r;
        for k in 0..r {
            s += self.u[i * r + k] * self.sigma[k] * self.v[j * r + k];
        }
        s
    }

    fn eval_tangent_entry(&self, xi: &TangentVec, i: usize, j: usize) -> f64 {
        let r = self.r;
        let mut acc = 0.0;
        // (U M + U_p)_i * V_j + U_i * (V_p)_j
        for k in 0..r {
            let mut um_ik = 0.0;
            for l in 0..r {
                um_ik += self.u[i * r + l] * xi.m_mat[l * r + k];
            }
            acc += (um_ik + xi.u_p[i * r + k]) * self.v[j * r + k]
                + self.u[i * r + k] * xi.v_p[j * r + k];
        }
        acc
    }

    /// Exact O(r*|Omega| + r^2*(m+n)) tangent-space projection of sparse residual Z_Omega!
    fn project_sparse(&self, omega: &[(usize, usize)], z_vals: &[f64]) -> TangentVec {
        let (m, n, r) = (self.m, self.n, self.r);
        let mut zv = vec![0.0; m * r];
        let mut ztu = vec![0.0; n * r];
        for (&(i, j), &val) in omega.iter().zip(z_vals.iter()) {
            for k in 0..r {
                zv[i * r + k] += val * self.v[j * r + k];
                ztu[j * r + k] += val * self.u[i * r + k];
            }
        }
        // M = U^T (Z V)
        let mut m_mat = vec![0.0; r * r];
        for a in 0..r {
            for b in 0..r {
                let mut s = 0.0;
                for i in 0..m {
                    s += self.u[i * r + a] * zv[i * r + b];
                }
                m_mat[a * r + b] = s;
            }
        }
        // U_p = Z V - U M
        let mut u_p = zv;
        for i in 0..m {
            for b in 0..r {
                let mut s = 0.0;
                for a in 0..r {
                    s += self.u[i * r + a] * m_mat[a * r + b];
                }
                u_p[i * r + b] -= s;
            }
        }
        // V_p = Z^T U - V M^T
        let mut v_p = ztu;
        for j in 0..n {
            for a in 0..r {
                let mut s = 0.0;
                for b in 0..r {
                    s += self.v[j * r + b] * m_mat[a * r + b];
                }
                v_p[j * r + a] -= s;
            }
        }
        TangentVec { m_mat, u_p, v_p }
    }

    /// Exact Riemannian inner product <xi1, xi2>_X = <M1, M2> + <Up1, Up2> + <Vp1, Vp2>.
    fn inner(a: &TangentVec, b: &TangentVec) -> f64 {
        let mut s = 0.0;
        for (&x, &y) in a.m_mat.iter().zip(b.m_mat.iter()) {
            s += x * y;
        }
        for (&x, &y) in a.u_p.iter().zip(b.u_p.iter()) {
            s += x * y;
        }
        for (&x, &y) in a.v_p.iter().zip(b.v_p.iter()) {
            s += x * y;
        }
        s
    }

    /// Exact O(r^2*(m+n) + r^3) Retraction R_X(t * xi) via thin QR + 2r x 2r tiny SVD!
    fn retract(&self, xi: &TangentVec, t: f64) -> FixedRankPoint {
        let (m, n, r) = (self.m, self.n, self.r);
        let (qu, ru) = thin_qr(&xi.u_p, m, r);
        let (qv, rv) = thin_qr(&xi.v_p, n, r);

        // 2r x 2r core matrix K = [[diag(S) + t*M, t*Rv^T], [t*Ru, 0]]
        let r2 = 2 * r;
        let mut k_mat = vec![0.0; r2 * r2];
        for i in 0..r {
            k_mat[i * r2 + i] = self.sigma[i];
            for j in 0..r {
                k_mat[i * r2 + j] += t * xi.m_mat[i * r + j];
                k_mat[i * r2 + (r + j)] = t * rv[j * r + i];
                k_mat[(r + i) * r2 + j] = t * ru[i * r + j];
            }
        }
        let (uk, sk, vk) = small_svd(&k_mat, r2);

        // U_+ = U * Uk[0..r, 0..r] + Qu * Uk[r..2r, 0..r]
        let mut u_new = vec![0.0; m * r];
        for i in 0..m {
            for j in 0..r {
                let mut s = 0.0;
                for l in 0..r {
                    s += self.u[i * r + l] * uk[l * r2 + j]
                        + qu[i * r + l] * uk[(r + l) * r2 + j];
                }
                u_new[i * r + j] = s;
            }
        }
        let mut v_new = vec![0.0; n * r];
        for i in 0..n {
            for j in 0..r {
                let mut s = 0.0;
                for l in 0..r {
                    s += self.v[i * r + l] * vk[l * r2 + j]
                        + qv[i * r + l] * vk[(r + l) * r2 + j];
                }
                v_new[i * r + j] = s;
            }
        }
        let sigma_new = sk[0..r].iter().map(|&x| x.max(1e-14)).collect();
        FixedRankPoint {
            m,
            n,
            r,
            u: u_new,
            sigma: sigma_new,
            v: v_new,
        }
    }

    /// Exact O(r^2*(m+n)) Vector Transport T_{X -> X_+}(eta) = P_{T_{X_+} M_r}(eta).
    fn vector_transport(&self, x_new: &FixedRankPoint, eta: &TangentVec) -> TangentVec {
        let (m, n, r) = (self.m, self.n, self.r);
        let matmul_tn = |a: &[f64], b: &[f64], rows: usize| -> Vec<f64> {
            let mut out = vec![0.0; r * r];
            for i in 0..r {
                for j in 0..r {
                    let mut s = 0.0;
                    for row in 0..rows {
                        s += a[row * r + i] * b[row * r + j];
                    }
                    out[i * r + j] = s;
                }
            }
            out
        };
        let au = matmul_tn(&x_new.u, &self.u, m); // U_+^T U
        let av = matmul_tn(&x_new.v, &self.v, n); // V_+^T V
        let bu = matmul_tn(&x_new.u, &eta.u_p, m); // U_+^T U_p
        let bv = matmul_tn(&x_new.v, &eta.v_p, n); // V_+^T V_p

        // M_new = Au * M * Av^T + Bu * Av^T + Au * Bv^T
        let mut au_m = vec![0.0; r * r];
        for i in 0..r {
            for j in 0..r {
                let mut s = 0.0;
                for l in 0..r {
                    s += au[i * r + l] * eta.m_mat[l * r + j];
                }
                au_m[i * r + j] = s;
            }
        }
        let mut m_new = vec![0.0; r * r];
        for i in 0..r {
            for j in 0..r {
                let mut s = 0.0;
                for l in 0..r {
                    s += (au_m[i * r + l] + bu[i * r + l]) * av[j * r + l]
                        + au[i * r + l] * bv[j * r + l];
                }
                m_new[i * r + j] = s;
            }
        }

        // eta * V_+ = U * (M * Av^T + Bv^T) + U_p * Av^T
        let mut coef_u = vec![0.0; r * r];
        for i in 0..r {
            for j in 0..r {
                let mut s = bv[j * r + i];
                for l in 0..r {
                    s += eta.m_mat[i * r + l] * av[j * r + l];
                }
                coef_u[i * r + j] = s;
            }
        }
        let mut u_p_new = vec![0.0; m * r];
        for row in 0..m {
            for j in 0..r {
                let mut s = 0.0;
                for l in 0..r {
                    s += self.u[row * r + l] * coef_u[l * r + j]
                        + eta.u_p[row * r + l] * av[j * r + l]
                        - x_new.u[row * r + l] * m_new[l * r + j];
                }
                u_p_new[row * r + j] = s;
            }
        }

        // eta^T * U_+ = V * (M^T * Au^T + Bu^T) + V_p * Au^T
        let mut coef_v = vec![0.0; r * r];
        for i in 0..r {
            for j in 0..r {
                let mut s = bu[j * r + i];
                for l in 0..r {
                    s += eta.m_mat[l * r + i] * au[j * r + l];
                }
                coef_v[i * r + j] = s;
            }
        }
        let mut v_p_new = vec![0.0; n * r];
        for row in 0..n {
            for j in 0..r {
                let mut s = 0.0;
                for l in 0..r {
                    s += self.v[row * r + l] * coef_v[l * r + j]
                        + eta.v_p[row * r + l] * au[j * r + l]
                        - x_new.v[row * r + l] * m_new[j * r + l];
                }
                v_p_new[row * r + j] = s;
            }
        }

        TangentVec {
            m_mat: m_new,
            u_p: u_p_new,
            v_p: v_p_new,
        }
    }

    fn to_dense(&self) -> Vec<f64> {
        let mut out = vec![0.0; self.m * self.n];
        for i in 0..self.m {
            for j in 0..self.n {
                out[i * self.n + j] = self.eval_entry(i, j);
            }
        }
        out
    }
}

/// Fast randomized range-finder spectral initialization on sparse `P_Omega(A) / p` in O(r*|Omega|).
fn spectral_init_sparse(
    m: usize,
    n: usize,
    r: usize,
    omega: &[(usize, usize)],
    obs: &[f64],
    p_frac: f64,
    rng: &mut Rng,
) -> FixedRankPoint {
    let inv_p = 1.0 / p_frac.max(1e-6);
    let mut v = vec![0.0; n * r];
    for x in v.iter_mut() {
        *x = rng.gauss();
    }
    let (mut vq, _) = thin_qr(&v, n, r);
    let mut uq = vec![0.0; m * r];
    // 6 subspace power iterations on sparse A_Omega / p
    for _ in 0..6 {
        let mut av = vec![0.0; m * r];
        for (&(i, j), &val) in omega.iter().zip(obs.iter()) {
            let sv = val * inv_p;
            for k in 0..r {
                av[i * r + k] += sv * vq[j * r + k];
            }
        }
        let (u_next, _) = thin_qr(&av, m, r);
        uq = u_next;
        let mut atu = vec![0.0; n * r];
        for (&(i, j), &val) in omega.iter().zip(obs.iter()) {
            let sv = val * inv_p;
            for k in 0..r {
                atu[j * r + k] += sv * uq[i * r + k];
            }
        }
        let (v_next, _) = thin_qr(&atu, n, r);
        vq = v_next;
    }
    // Small r x r core B = U^T (A_Omega/p) V
    let mut b_core = vec![0.0; r * r];
    for (&(i, j), &val) in omega.iter().zip(obs.iter()) {
        let sv = val * inv_p;
        for a in 0..r {
            let uia = uq[i * r + a] * sv;
            for b in 0..r {
                b_core[a * r + b] += uia * vq[j * r + b];
            }
        }
    }
    let (ub, sb, vb) = small_svd(&b_core, r);
    let mut u_fin = vec![0.0; m * r];
    for i in 0..m {
        for j in 0..r {
            let mut s = 0.0;
            for l in 0..r {
                s += uq[i * r + l] * ub[l * r + j];
            }
            u_fin[i * r + j] = s;
        }
    }
    let mut v_fin = vec![0.0; n * r];
    for i in 0..n {
        for j in 0..r {
            let mut s = 0.0;
            for l in 0..r {
                s += vq[i * r + l] * vb[l * r + j];
            }
            v_fin[i * r + j] = s;
        }
    }
    let sigma = sb.iter().map(|&x| x.max(1e-6)).collect();
    FixedRankPoint {
        m,
        n,
        r,
        u: u_fin,
        sigma,
        v: v_fin,
    }
}

/// Vandereycken (2013) Riemannian Fixed-Rank Conjugate Gradient (`Riemannian-CG` on M_r).
fn riemannian_cg_complete(
    m: usize,
    n: usize,
    r: usize,
    omega: &[(usize, usize)],
    obs: &[f64],
    max_iters: usize,
    tol: f64,
) -> (FixedRankPoint, usize) {
    let mut rng = Rng(0x2026_09_17);
    let p_frac = (omega.len() as f64) / ((m * n) as f64);
    let mut x = spectral_init_sparse(m, n, r, omega, obs, p_frac, &mut rng);

    let obs_norm = obs.iter().map(|&v| v * v).sum::<f64>().sqrt().max(1e-12);
    let mut res = vec![0.0; omega.len()];
    for (idx, (&(i, j), &a_ij)) in omega.iter().zip(obs.iter()).enumerate() {
        res[idx] = x.eval_entry(i, j) - a_ij;
    }
    let mut grad = x.project_sparse(omega, &res);
    let mut eta = TangentVec {
        m_mat: grad.m_mat.iter().map(|&v| -v).collect(),
        u_p: grad.u_p.iter().map(|&v| -v).collect(),
        v_p: grad.v_p.iter().map(|&v| -v).collect(),
    };
    let mut prev_grad_norm2 = FixedRankPoint::inner(&grad, &grad);

    let mut iters_done = 0usize;
    for it in 0..max_iters {
        iters_done = it + 1;
        let res_norm = res.iter().map(|&v| v * v).sum::<f64>().sqrt();
        if res_norm / obs_norm < tol {
            break;
        }
        // Exact linearized step size t* = -<P_Omega(eta), res> / ||P_Omega(eta)||^2
        let mut num = 0.0;
        let mut den = 0.0;
        for (idx, &(i, j)) in omega.iter().enumerate() {
            let e_ij = x.eval_tangent_entry(&eta, i, j);
            num -= e_ij * res[idx];
            den += e_ij * e_ij;
        }
        let mut t = if den > 1e-24 && num > 0.0 {
            num / den
        } else {
            // Reset to steepest descent
            eta = TangentVec {
                m_mat: grad.m_mat.iter().map(|&v| -v).collect(),
                u_p: grad.u_p.iter().map(|&v| -v).collect(),
                v_p: grad.v_p.iter().map(|&v| -v).collect(),
            };
            let mut n2 = 0.0;
            let mut d2 = 0.0;
            for (idx, &(i, j)) in omega.iter().enumerate() {
                let e_ij = x.eval_tangent_entry(&eta, i, j);
                n2 -= e_ij * res[idx];
                d2 += e_ij * e_ij;
            }
            if d2 > 1e-24 { (n2 / d2).max(1e-6) } else { 1e-2 }
        };

        let f_curr = 0.5 * res_norm * res_norm;
        let slope = FixedRankPoint::inner(&grad, &eta);
        let mut x_next = x.retract(&eta, t);
        let mut res_next = vec![0.0; omega.len()];
        let mut f_next = 0.0;
        for _bt in 0..10 {
            f_next = 0.0;
            for (idx, (&(i, j), &a_ij)) in omega.iter().zip(obs.iter()).enumerate() {
                let r_ij = x_next.eval_entry(i, j) - a_ij;
                res_next[idx] = r_ij;
                f_next += 0.5 * r_ij * r_ij;
            }
            if f_next <= f_curr + 1e-4 * t * slope || f_next < f_curr {
                break;
            }
            t *= 0.5;
            x_next = x.retract(&eta, t);
        }

        let grad_next = x_next.project_sparse(omega, &res_next);
        let grad_next_norm2 = FixedRankPoint::inner(&grad_next, &grad_next);
        let eta_tr = x.vector_transport(&x_next, &eta);
        let grad_tr = x.vector_transport(&x_next, &grad);

        // Polak-Ribiere+ beta with safeguard
        let pr_num = grad_next_norm2 - FixedRankPoint::inner(&grad_next, &grad_tr);
        let beta = (pr_num / prev_grad_norm2.max(1e-30)).clamp(0.0, 2.0);

        let mut eta_next = TangentVec {
            m_mat: grad_next
                .m_mat
                .iter()
                .zip(eta_tr.m_mat.iter())
                .map(|(&g, &e)| -g + beta * e)
                .collect(),
            u_p: grad_next
                .u_p
                .iter()
                .zip(eta_tr.u_p.iter())
                .map(|(&g, &e)| -g + beta * e)
                .collect(),
            v_p: grad_next
                .v_p
                .iter()
                .zip(eta_tr.v_p.iter())
                .map(|(&g, &e)| -g + beta * e)
                .collect(),
        };
        if FixedRankPoint::inner(&grad_next, &eta_next) >= 0.0 {
            eta_next = TangentVec {
                m_mat: grad_next.m_mat.iter().map(|&v| -v).collect(),
                u_p: grad_next.u_p.iter().map(|&v| -v).collect(),
                v_p: grad_next.v_p.iter().map(|&v| -v).collect(),
            };
        }

        x = x_next;
        res = res_next;
        grad = grad_next;
        eta = eta_next;
        prev_grad_norm2 = grad_next_norm2;
        let _ = f_next;
    }
    (x, iters_done)
}

// =========================================================================
// Naive Dense Nuclear-Norm SVT Baseline (Full Dense O(m n min(m,n)) SVD!)
// =========================================================================

/// Properly tuned Dense Proximal-Gradient SVT (Soft-Impute / Mazumder-Hastie-Tibshirani 2010):
/// X_{k+1} = SVT_tau(X_k + P_Omega(A - X_k)) with full O(n^3) dense SVD per iteration.
fn dense_svt_complete(
    m: usize,
    n: usize,
    omega: &[(usize, usize)],
    obs: &[f64],
    iters: usize,
) -> Vec<f64> {
    assert_eq!(m, n);
    let p_frac = (omega.len() as f64) / ((m * n) as f64);
    let obs_norm = obs.iter().map(|&v| v * v).sum::<f64>().sqrt();
    let tau0 = 0.35 * obs_norm / p_frac.sqrt();
    let mut x = vec![0.0; m * n];
    let mut z = vec![0.0; m * n];

    for it in 0..iters {
        // Continuation schedule on tau (standard Soft-Impute warm-start)
        let decay = (0.93f64).powi(it as i32);
        let tau = (tau0 * decay).max(1e-4);
        // Z = X + P_Omega(A - X)
        z.copy_from_slice(&x);
        for (&(i, j), &a_ij) in omega.iter().zip(obs.iter()) {
            z[i * n + j] = a_ij;
        }
        // Full dense O(n^3) Gram Z^T Z + Jacobi eigendecomposition
        let mut ztz = vec![0.0; n * n];
        for i in 0..n {
            for j in i..n {
                let mut s = 0.0;
                for row in 0..m {
                    s += z[row * n + i] * z[row * n + j];
                }
                ztz[i * n + j] = s;
                ztz[j * n + i] = s;
            }
        }
        let (eigs, v) = jacobi_sym_eigen(&ztz, n);
        for val in x.iter_mut() {
            *val = 0.0;
        }
        for k in 0..n {
            let sk = eigs[k].max(0.0).sqrt();
            if sk <= tau {
                continue;
            }
            let w = (sk - tau) / sk;
            let mut zvk = vec![0.0; m];
            for row in 0..m {
                let mut s = 0.0;
                for col in 0..n {
                    s += z[row * n + col] * v[col * n + k];
                }
                zvk[row] = s * w;
            }
            for row in 0..m {
                for col in 0..n {
                    x[row * n + col] += zvk[row] * v[col * n + k];
                }
            }
        }
    }
    x
}

// =========================================================================
// Synthetic BRDF / Lightfield Incoherent & Coherent Matrix Generators
// =========================================================================

fn compute_incoherence_mu(u: &[f64], m: usize, r: usize) -> f64 {
    let mut max_row_sq = 0.0f64;
    for i in 0..m {
        let mut s = 0.0;
        for k in 0..r {
            s += u[i * r + k] * u[i * r + k];
        }
        if s > max_row_sq {
            max_row_sq = s;
        }
    }
    ((m as f64) / (r as f64)) * max_row_sq
}

/// Generates a smooth low-rank 4D BRDF/lightfield matrix with controllable incoherence `alpha in [0, 1]`
/// (`alpha = 0`: pure Fourier/DCT incoherent mu ~ 1.0-1.9; `alpha = 1`: pure canonical spike mu = m/r!).
fn generate_brdf_matrix(m: usize, n: usize, r: usize, spike_alpha: f64) -> (Vec<f64>, f64) {
    let mut u_raw = vec![0.0; m * r];
    let mut v_raw = vec![0.0; n * r];
    for i in 0..m {
        for k in 0..r {
            let dct = ((2.0 * (i as f64) + 1.0) * ((k + 1) as f64) * PI / (2.0 * (m as f64))).cos();
            let spike = if i == k { (m as f64).sqrt() } else { 0.0 };
            u_raw[i * r + k] = (1.0 - spike_alpha) * dct + spike_alpha * spike;
        }
    }
    for j in 0..n {
        for k in 0..r {
            let dct = ((2.0 * (j as f64) + 1.0) * ((k + 1) as f64) * PI / (2.0 * (n as f64))).cos();
            let spike = if j == k { (n as f64).sqrt() } else { 0.0 };
            v_raw[j * r + k] = (1.0 - spike_alpha) * dct + spike_alpha * spike;
        }
    }
    let (u, _) = thin_qr(&u_raw, m, r);
    let (v, _) = thin_qr(&v_raw, n, r);
    let mu_u = compute_incoherence_mu(&u, m, r);
    let mut a = vec![0.0; m * n];
    for i in 0..m {
        for j in 0..n {
            let mut s = 0.0;
            for k in 0..r {
                let sing = 1.0 / (1.0 + 0.35 * (k as f64));
                s += u[i * r + k] * sing * v[j * r + k];
            }
            a[i * n + j] = s;
        }
    }
    (a, mu_u)
}

fn sample_mask(m: usize, n: usize, p_frac: f64, seed: u64) -> Vec<(usize, usize)> {
    let mut rng = Rng(seed);
    let mut all: Vec<(usize, usize)> = Vec::with_capacity(m * n);
    for i in 0..m {
        for j in 0..n {
            all.push((i, j));
        }
    }
    // Fisher-Yates shuffle
    for i in (1..all.len()).rev() {
        let j = (rng.next_u64() as usize) % (i + 1);
        all.swap(i, j);
    }
    let count = ((m * n) as f64 * p_frac).round() as usize;
    all.truncate(count.max(1).min(m * n));
    all
}

fn rel_err_and_psnr(est: &[f64], truth: &[f64]) -> (f64, f64) {
    let mut num = 0.0;
    let mut den = 0.0;
    let mut peak = 0.0f64;
    for (&e, &t) in est.iter().zip(truth.iter()) {
        num += (e - t) * (e - t);
        den += t * t;
        peak = peak.max(t.abs());
    }
    let rel = (num / den.max(1e-30)).sqrt();
    let mse = num / (truth.len() as f64);
    let psnr = if mse < 1e-30 {
        300.0
    } else {
        10.0 * (peak * peak / mse).log10()
    };
    (rel, psnr)
}

fn main() {
    println!("=== ROUND 2 STAGE 1 RUST ORACLE: RIEMANNIAN FIXED-RANK MATRIX COMPLETION (M_r) ===\n");

    // -----------------------------------------------------------------
    // Experiment 1: 48x48 r=4 (30% samples) — Riemannian-CG vs Dense SVT vs Zero-Fill
    // -----------------------------------------------------------------
    {
        let (m, n, r, p_frac) = (48, 48, 4, 0.30);
        let (truth, mu) = generate_brdf_matrix(m, n, r, 0.0);
        let omega = sample_mask(m, n, p_frac, 0xCAFE_4848);
        let obs: Vec<f64> = omega.iter().map(|&(i, j)| truth[i * n + j]).collect();
        let mut zero_fill = vec![0.0; m * n];
        for (&(i, j), &val) in omega.iter().zip(obs.iter()) {
            zero_fill[i * n + j] = val;
        }
        let (zf_err, zf_psnr) = rel_err_and_psnr(&zero_fill, &truth);

        let t0 = Instant::now();
        let (x_rcg, rcg_iters) = riemannian_cg_complete(m, n, r, &omega, &obs, 220, 1e-11);
        let rcg_ms = t0.elapsed().as_secs_f64() * 1e3;
        let (rcg_err, rcg_psnr) = rel_err_and_psnr(&x_rcg.to_dense(), &truth);

        let t1 = Instant::now();
        let x_svt = dense_svt_complete(m, n, &omega, &obs, 60);
        let svt_ms = t1.elapsed().as_secs_f64() * 1e3;
        let (svt_err, svt_psnr) = rel_err_and_psnr(&x_svt, &truth);

        println!("--- Exp 1: 48x48 Rank-4 BRDF/Lightfield (30% Observed = {}/{}, DoF={}, mu={:.2}) ---",
            omega.len(), m * n, r * (m + n - r), mu);
        println!("  Zero-Fill      : rel_err={:.3e}  PSNR={:6.2} dB", zf_err, zf_psnr);
        println!("  Dense SVT (60) : rel_err={:.3e}  PSNR={:6.2} dB  time={:7.2} ms", svt_err, svt_psnr, svt_ms);
        println!("  Riemannian-CG  : rel_err={:.3e}  PSNR={:6.2} dB  time={:7.2} ms  (iters={})",
            rcg_err, rcg_psnr, rcg_ms, rcg_iters);
        println!("  => Speedup vs Dense SVT: {:.1}x | Accuracy gain: {:.1}x | PSNR gain: +{:.2} dB\n",
            svt_ms / rcg_ms.max(1e-6), svt_err / rcg_err.max(1e-15), rcg_psnr - svt_psnr);
    }

    // -----------------------------------------------------------------
    // Experiment 2: 128x128 r=3 (< 10% Samples = 9.5%!) — 4D Lightfield Reconstruction
    // -----------------------------------------------------------------
    {
        let (m, n, r, p_frac) = (128, 128, 3, 0.095);
        let (truth, mu) = generate_brdf_matrix(m, n, r, 0.0);
        let omega = sample_mask(m, n, p_frac, 0xCAFE_1280);
        let obs: Vec<f64> = omega.iter().map(|&(i, j)| truth[i * n + j]).collect();
        let t0 = Instant::now();
        let (x_rcg, rcg_iters) = riemannian_cg_complete(m, n, r, &omega, &obs, 220, 1e-11);
        let rcg_ms = t0.elapsed().as_secs_f64() * 1e3;
        let (rcg_err, rcg_psnr) = rel_err_and_psnr(&x_rcg.to_dense(), &truth);
        println!("--- Exp 2: 128x128 Rank-3 4D Lightfield (< 10% Samples: 9.5% = {}/{}, DoF={}, mu={:.2}) ---",
            omega.len(), m * n, r * (m + n - r), mu);
        println!("  Riemannian-CG  : rel_err={:.3e}  PSNR={:6.2} dB  time={:7.2} ms  (iters={})\n",
            rcg_err, rcg_psnr, rcg_ms, rcg_iters);
    }

    // -----------------------------------------------------------------
    // Experiment 3: Exact Candes-Recht Incoherence Wall (48x48, r=4, p=30%)
    // -----------------------------------------------------------------
    println!("--- Exp 3: Candes-Recht Incoherence Phase Transition (48x48, r=4, p=30%, m/r=12.0) ---");
    for &alpha in &[0.0, 0.3, 0.5, 0.7, 0.85, 0.95, 1.0] {
        let (m, n, r, p_frac) = (48, 48, 4, 0.30);
        let (truth, mu) = generate_brdf_matrix(m, n, r, alpha);
        let omega = sample_mask(m, n, p_frac, 0xBEEF_1234);
        let obs: Vec<f64> = omega.iter().map(|&(i, j)| truth[i * n + j]).collect();
        let (x_rcg, iters) = riemannian_cg_complete(m, n, r, &omega, &obs, 100, 1e-10);
        let (err, psnr) = rel_err_and_psnr(&x_rcg.to_dense(), &truth);
        println!("  spike_alpha={:.2}  mu(U)={:5.2}  rel_err={:.3e}  PSNR={:6.2} dB  iters={}",
            alpha, mu, err, psnr, iters);
    }

    // -----------------------------------------------------------------
    // Experiment 4: Exact Tangent-Space Projection Idempotency & Pythagorean Split
    // -----------------------------------------------------------------
    {
        let (m, n, r) = (16, 16, 3);
        let mut rng = Rng(0x7777);
        let (u, _) = thin_qr(&(0..m * r).map(|_| rng.gauss()).collect::<Vec<_>>(), m, r);
        let (v, _) = thin_qr(&(0..n * r).map(|_| rng.gauss()).collect::<Vec<_>>(), n, r);
        let x = FixedRankPoint { m, n, r, u, sigma: vec![3.0, 2.0, 1.0], v };
        let mut full_omega = Vec::with_capacity(m * n);
        let mut xi_dense = Vec::with_capacity(m * n);
        for i in 0..m {
            for j in 0..n {
                full_omega.push((i, j));
                xi_dense.push(rng.gauss());
            }
        }
        let pt1 = x.project_sparse(&full_omega, &xi_dense);
        let pt1_dense: Vec<f64> = full_omega.iter().map(|&(i, j)| x.eval_tangent_entry(&pt1, i, j)).collect();
        let pt2 = x.project_sparse(&full_omega, &pt1_dense);
        let pt2_dense: Vec<f64> = full_omega.iter().map(|&(i, j)| x.eval_tangent_entry(&pt2, i, j)).collect();
        let idem_err = pt1_dense.iter().zip(pt2_dense.iter()).map(|(a, b)| (a - b) * (a - b)).sum::<f64>().sqrt();
        let norm_xi2: f64 = xi_dense.iter().map(|v| v * v).sum();
        let norm_pt2: f64 = pt1_dense.iter().map(|v| v * v).sum();
        let norm_perp2: f64 = xi_dense.iter().zip(pt1_dense.iter()).map(|(a, b)| (a - b) * (a - b)).sum();
        let pyth_err = (norm_xi2 - (norm_pt2 + norm_perp2)).abs();
        println!("\n--- Exp 4: Exact Tangent-Space Idempotency & Pythagorean Split (16x16, r=3) ---");
        println!("  ||P_T^2(xi) - P_T(xi)||_F = {:.3e} | Pythagorean residual = {:.3e}", idem_err, pyth_err);
    }
}
