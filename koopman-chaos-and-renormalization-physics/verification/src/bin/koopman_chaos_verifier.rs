// Stage 1: Blind Exact Rust Oracle for Continuous-Spectrum Koopman-Perron-Frobenius
// Operator Theory, Measure-Preserving Unitary Koopman (mpEDMD), ResDMD Pseudospectrum
// Certification & Christoffel-Darboux Spectral Measure Projection.
//
// Exposes genuine baseline failures of standard EDMD on measure-preserving nonlinear
// and chaotic dynamical systems (Chirikov Standard Map, Duffing nonlinear shear flow,
// Arnold Cat Map) + honest pure-linear harmonic control.
//
// Compile & run: rustc -O verification/src/bin/koopman_chaos_oracle.rs -o /tmp/koopman_chaos_oracle && /tmp/koopman_chaos_oracle

use std::f64::consts::PI;

#[derive(Clone, Copy)]
struct DetRng {
    state: u64,
}

impl DetRng {
    fn new(seed: u64) -> Self {
        Self { state: seed ^ 0x9E37_79B9_7F4A_7C15 }
    }
    fn next_u64(&mut self) -> u64 {
        let mut x = self.state;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.state = x;
        x
    }
    fn next_f64(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
    }
}

// ---------- Dense Linear Algebra (Pure Rust std, FP64) ----------

fn matmul(a: &[f64], b: &[f64], m: usize, k: usize, n: usize) -> Vec<f64> {
    let mut c = vec![0.0; m * n];
    for i in 0..m {
        for p in 0..k {
            let aip = a[i * k + p];
            if aip == 0.0 {
                continue;
            }
            for j in 0..n {
                c[i * n + j] += aip * b[p * n + j];
            }
        }
    }
    c
}

fn mat_transpose(a: &[f64], m: usize, n: usize) -> Vec<f64> {
    let mut t = vec![0.0; n * m];
    for i in 0..m {
        for j in 0..n {
            t[j * m + i] = a[i * n + j];
        }
    }
    t
}

fn matvec(a: &[f64], x: &[f64], m: usize, n: usize) -> Vec<f64> {
    let mut y = vec![0.0; m];
    for i in 0..m {
        let mut s = 0.0;
        for j in 0..n {
            s += a[i * n + j] * x[j];
        }
        y[i] = s;
    }
    y
}

fn dot(x: &[f64], y: &[f64]) -> f64 {
    let mut s = 0.0;
    for i in 0..x.len() {
        s += x[i] * y[i];
    }
    s
}

fn quad_form(g: &[f64], v: &[f64], n: usize) -> f64 {
    let gv = matvec(g, v, n, n);
    dot(v, &gv)
}

/// Cyclic Jacobi eigendecomposition of real symmetric matrix A (n x n).
/// Returns (eigenvalues, V) where A = V diag(eigs) V^T and columns of V are orthonormal.
fn jacobi_symmetric_eigen(a_in: &[f64], n: usize) -> (Vec<f64>, Vec<f64>) {
    let mut a = a_in.to_vec();
    let mut v = vec![0.0; n * n];
    for i in 0..n {
        v[i * n + i] = 1.0;
    }
    for _sweep in 0..80 {
        let mut max_off = 0.0f64;
        for p in 0..n {
            for q in (p + 1)..n {
                let apq = a[p * n + q].abs();
                if apq > max_off {
                    max_off = apq;
                }
            }
        }
        if max_off < 1e-14 {
            break;
        }
        for p in 0..n {
            for q in (p + 1)..n {
                let apq = a[p * n + q];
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

                for i in 0..n {
                    if i != p && i != q {
                        let aip = a[i * n + p];
                        let aiq = a[i * n + q];
                        let nip = c * aip - s * aiq;
                        let niq = s * aip + c * aiq;
                        a[i * n + p] = nip;
                        a[p * n + i] = nip;
                        a[i * n + q] = niq;
                        a[q * n + i] = niq;
                    }
                }
                a[p * n + p] = c * c * app - 2.0 * s * c * apq + s * s * aqq;
                a[q * n + q] = s * s * app + 2.0 * s * c * apq + c * c * aqq;
                a[p * n + q] = 0.0;
                a[q * n + p] = 0.0;

                for i in 0..n {
                    let vip = v[i * n + p];
                    let viq = v[i * n + q];
                    v[i * n + p] = c * vip - s * viq;
                    v[i * n + q] = s * vip + c * viq;
                }
            }
        }
    }
    let mut eigs = vec![0.0; n];
    for i in 0..n {
        eigs[i] = a[i * n + i];
    }
    (eigs, v)
}

/// Matrix inverse, sqrt, inv_sqrt for SPD matrix G (n x n) with Tikhonov floor.
fn spd_powers(g: &[f64], n: usize, floor: f64) -> (Vec<f64>, Vec<f64>, Vec<f64>) {
    let (eigs, v) = jacobi_symmetric_eigen(g, n);
    let vt = mat_transpose(&v, n, n);
    let mut g_inv = vec![0.0; n * n];
    let mut g_sqrt = vec![0.0; n * n];
    let mut g_inv_sqrt = vec![0.0; n * n];
    for k in 0..n {
        let lam = if eigs[k] > floor { eigs[k] } else { floor };
        let inv = 1.0 / lam;
        let sq = lam.sqrt();
        let isq = 1.0 / sq;
        for i in 0..n {
            let vik = v[i * n + k];
            for j in 0..n {
                let vkj = vt[k * n + j];
                g_inv[i * n + j] += vik * inv * vkj;
                g_sqrt[i * n + j] += vik * sq * vkj;
                g_inv_sqrt[i * n + j] += vik * isq * vkj;
            }
        }
    }
    (g_inv, g_sqrt, g_inv_sqrt)
}

/// Exact Polar orthogonal factor U of M (n x n): M = U P where U^T U = I, P SPD.
/// Computed via M^T M = V D V^T -> U = M V D^{-1/2} V^T, followed by 2 Newton-Schulz
/// polish steps U <- 0.5 U (3I - U^T U) for < 1e-15 orthogonality.
fn polar_orthogonal_factor(m: &[f64], n: usize) -> Vec<f64> {
    let mt = mat_transpose(m, n, n);
    let mtm = matmul(&mt, m, n, n, n);
    let (eigs, v) = jacobi_symmetric_eigen(&mtm, n);
    let vt = mat_transpose(&v, n, n);
    let mut inv_sqrt = vec![0.0; n * n];
    for k in 0..n {
        let lam = if eigs[k] > 1e-14 { eigs[k] } else { 1e-14 };
        let isq = 1.0 / lam.sqrt();
        for i in 0..n {
            let vik = v[i * n + k];
            for j in 0..n {
                inv_sqrt[i * n + j] += vik * isq * vt[k * n + j];
            }
        }
    }
    let mut u = matmul(m, &inv_sqrt, n, n, n);
    for _ in 0..4 {
        let ut = mat_transpose(&u, n, n);
        let utu = matmul(&ut, &u, n, n, n);
        let mut diff = vec![0.0; n * n];
        for i in 0..n {
            for j in 0..n {
                diff[i * n + j] = (if i == j { 3.0 } else { 0.0 }) - utu[i * n + j];
            }
        }
        let u_new = matmul(&u, &diff, n, n, n);
        for idx in 0..(n * n) {
            u[idx] = 0.5 * u_new[idx];
        }
    }
    u
}

/// Solve real linear system A x = b via Gaussian elimination with partial pivoting.
fn solve_linear(a_in: &[f64], b_in: &[f64], n: usize) -> Option<Vec<f64>> {
    let mut a = a_in.to_vec();
    let mut b = b_in.to_vec();
    for col in 0..n {
        let mut piv = col;
        let mut max_v = a[col * n + col].abs();
        for r in (col + 1)..n {
            let v = a[r * n + col].abs();
            if v > max_v {
                max_v = v;
                piv = r;
            }
        }
        if max_v < 1e-15 {
            return None;
        }
        if piv != col {
            for j in col..n {
                a.swap(col * n + j, piv * n + j);
            }
            b.swap(col, piv);
        }
        let diag = a[col * n + col];
        for r in (col + 1)..n {
            let f = a[r * n + col] / diag;
            for j in col..n {
                a[r * n + j] -= f * a[col * n + j];
            }
            b[r] -= f * b[col];
        }
    }
    let mut x = vec![0.0; n];
    for i in (0..n).rev() {
        let mut s = b[i];
        for j in (i + 1)..n {
            s -= a[i * n + j] * x[j];
        }
        x[i] = s / a[i * n + i];
    }
    Some(x)
}

/// Matrix power K^t via binary exponentiation (exact O(n^3 log t) jump).
fn mat_pow(k: &[f64], n: usize, mut exp: usize) -> Vec<f64> {
    let mut res = vec![0.0; n * n];
    for i in 0..n {
        res[i * n + i] = 1.0;
    }
    let mut base = k.to_vec();
    while exp > 0 {
        if exp & 1 == 1 {
            res = matmul(&res, &base, n, n, n);
        }
        exp >>= 1;
        if exp > 0 {
            base = matmul(&base, &base, n, n, n);
        }
    }
    res
}

// ---------- Measure-Preserving Dynamical Systems ----------

/// Chirikov Standard Map on T^2 = [0, 2pi)^2:
///   p_{n+1} = (p_n + K * sin(q_n)) mod 2pi
///   q_{n+1} = (q_n + p_{n+1}) mod 2pi
/// Exact symplectic Jacobian det(J) = 1 everywhere.
/// K = 0: pure shear (integrable); K < 0.9716: KAM tori; K > 0.9716: global chaos.
fn chirikov_step(q: f64, p: f64, k_param: f64) -> (f64, f64) {
    let two_pi = 2.0 * PI;
    let p_next = (p + k_param * q.sin()).rem_euclid(two_pi);
    let q_next = (q + p_next).rem_euclid(two_pi);
    (q_next, p_next)
}

/// Symplectic Velocity-Verlet step for Nonlinear Duffing Oscillator:
///   H(q, p) = p^2 / 2 + q^2 / 2 + eps * q^4 / 4
/// Exact area-preserving (det J = 1); for eps = 0 pure linear harmonic point spectrum,
/// for eps > 0 amplitude-dependent frequency shear -> continuous spectrum!
fn duffing_step(q: f64, p: f64, eps: f64, dt: f64, substeps: usize) -> (f64, f64) {
    let h = dt / (substeps as f64);
    let mut qc = q;
    let mut pc = p;
    for _ in 0..substeps {
        let f0 = -qc - eps * qc * qc * qc;
        let p_half = pc + 0.5 * h * f0;
        qc += h * p_half;
        let f1 = -qc - eps * qc * qc * qc;
        pc = p_half + 0.5 * h * f1;
    }
    (qc, pc)
}

/// Arnold Cat Map on T^2 = [0, 2pi)^2:
///   q_{n+1} = (2*q_n + p_n) mod 2pi
///   p_{n+1} = (q_n + p_n) mod 2pi
/// Pure Lebesgue continuous spectrum (Anosov mixing, det = 1).
fn arnold_cat_step(q: f64, p: f64) -> (f64, f64) {
    let two_pi = 2.0 * PI;
    ((2.0 * q + p).rem_euclid(two_pi), (q + p).rem_euclid(two_pi))
}

// ---------- Observable Dictionaries ----------

/// Fourier dictionary on T^2 with modes |m1|, |m2| <= max_m (excluding (0,0) optional).
/// Returns real trig basis [1, cos(m1 q + m2 p), sin(m1 q + m2 p), ...].
fn torus_fourier_basis(q: f64, p: f64, max_m: i32) -> Vec<f64> {
    let mut phi = Vec::new();
    phi.push(1.0);
    for m1 in 0..=max_m {
        let m2_start = if m1 == 0 { 1 } else { -max_m };
        for m2 in m2_start..=max_m {
            let arg = (m1 as f64) * q + (m2 as f64) * p;
            phi.push(arg.cos());
            phi.push(arg.sin());
        }
    }
    phi
}

/// Polynomial dictionary on R^2 for Duffing / Linear Harmonic oscillator up to degree `deg`.
fn poly_basis_2d(q: f64, p: f64, deg: usize) -> Vec<f64> {
    let mut phi = Vec::new();
    for total in 0..=deg {
        for iq in 0..=total {
            let ip = total - iq;
            phi.push(q.powi(iq as i32) * p.powi(ip as i32));
        }
    }
    phi
}

// ---------- EDMD, mpEDMD, ResDMD & Christoffel-Darboux ----------

struct KoopmanMatrices {
    dim: usize,
    g: Vec<f64>,      // G = (1/M) Psi_X^T Psi_X
    a: Vec<f64>,      // A = (1/M) Psi_X^T Psi_Y
    l: Vec<f64>,      // L = (1/M) Psi_Y^T Psi_Y  (for exact ResDMD!)
    k_edmd: Vec<f64>, // K_EDMD = G^{-1} A  (non-unitary Galerkin!)
    k_mp: Vec<f64>,   // K_mp   = G^{-1/2} Polar(G^{-1/2} A G^{-1/2}) G^{1/2} (exact G-unitary!)
}

fn build_koopman(xs: &[Vec<f64>], ys: &[Vec<f64>], reg: f64) -> KoopmanMatrices {
    let m = xs.len();
    let d = xs[0].len();
    let inv_m = 1.0 / (m as f64);
    let mut g = vec![0.0; d * d];
    let mut a = vec![0.0; d * d];
    let mut l = vec![0.0; d * d];
    for s in 0..m {
        let px = &xs[s];
        let py = &ys[s];
        for i in 0..d {
            let pxi = px[i] * inv_m;
            let pyi = py[i] * inv_m;
            for j in 0..d {
                g[i * d + j] += pxi * px[j];
                a[i * d + j] += pxi * py[j];
                l[i * d + j] += pyi * py[j];
            }
        }
    }
    for i in 0..d {
        g[i * d + i] += reg;
        l[i * d + i] += reg;
    }
    let (g_inv, g_sqrt, g_inv_sqrt) = spd_powers(&g, d, 1e-12);
    let k_edmd = matmul(&g_inv, &a, d, d, d);

    // Measure-preserving Koopman (mpEDMD):
    // In G-orthonormal coordinates, M = G^{-1/2} A G^{-1/2}.
    // Nearest orthogonal matrix U = Polar(M) satisfies U^T U = I.
    // Back in dictionary coordinates: K_mp = G^{-1/2} U G^{1/2},
    // which satisfies K_mp^T G K_mp = G^{1/2} U^T U G^{1/2} = G identically!
    let tmp = matmul(&g_inv_sqrt, &a, d, d, d);
    let m_orth = matmul(&tmp, &g_inv_sqrt, d, d, d);
    let u_polar = polar_orthogonal_factor(&m_orth, d);
    let tmp2 = matmul(&g_inv_sqrt, &u_polar, d, d, d);
    let k_mp = matmul(&tmp2, &g_sqrt, d, d, d);

    KoopmanMatrices { dim: d, g, a, l, k_edmd, k_mp }
}

/// Exact ResDMD relative residual for real-matrix Koopman operator acting on observable vector g_vec
/// with candidate complex eigenvalue lambda = (lr, li):
///   res^2(lambda, g) = g^T (L - lr*(A + A^T) + (lr^2 + li^2)*G) g / (g^T G g)
/// Note: for real g_vec, imag part of g^T A g vanishes, so exact ||K g - lambda g||^2_{L2}
/// equals g^T (L - 2*lr*A + (lr^2 + li^2)*G) g!
/// For general complex eigenvector g = gr + i*gi:
///   ||K(gr+i*gi) - (lr+i*li)(gr+i*gi)||^2
///   = gr^T L gr + gi^T L gi
///     - 2*lr*(gr^T A gr + gi^T A gi) + 2*li*(gr^T A gi - gi^T A gr)
///     + (lr^2 + li^2)*(gr^T G gr + gi^T G gi).
fn resdmd_residual_complex(
    km: &KoopmanMatrices,
    gr: &[f64],
    gi: &[f64],
    lr: f64,
    li: f64,
) -> f64 {
    let d = km.dim;
    let denom = quad_form(&km.g, gr, d) + quad_form(&km.g, gi, d);
    if denom <= 1e-18 {
        return 1.0;
    }
    let term_l = quad_form(&km.l, gr, d) + quad_form(&km.l, gi, d);
    let a_gr = matvec(&km.a, gr, d, d);
    let a_gi = matvec(&km.a, gi, d, d);
    let re_cross = dot(gr, &a_gr) + dot(gi, &a_gi);
    let im_cross = dot(gr, &a_gi) - dot(gi, &a_gr);
    let num = term_l - 2.0 * lr * re_cross - 2.0 * li * im_cross + (lr * lr + li * li) * denom;
    let ratio = if num > 0.0 { num / denom } else { 0.0 };
    ratio.sqrt()
}

/// Compute exact G-norm energy preservation error ||K^T G K - G||_F / ||G||_F.
fn unitarity_defect(k: &[f64], g: &[f64], d: usize) -> f64 {
    let kt = mat_transpose(k, d, d);
    let ktg = matmul(&kt, g, d, d, d);
    let ktgk = matmul(&ktg, k, d, d, d);
    let mut num = 0.0;
    let mut den = 0.0;
    for i in 0..(d * d) {
        let diff = ktgk[i] - g[i];
        num += diff * diff;
        den += g[i] * g[i];
    }
    (num / den.max(1e-30)).sqrt()
}

/// Exact Christoffel-Darboux Kernel K_n(e^{i theta}) = e(theta)^* T_n^{-1} e(theta)
/// from real autocorrelation moments c_0, c_1, ..., c_n (symmetric Toeplitz T_n).
/// Returns (K_n(theta), rho_CD(theta) = (n+1)/K_n(theta)) on a grid of angles theta in [0, 2pi).
fn christoffel_darboux_density(moments: &[f64], n_grid: usize, ridge: f64) -> (Vec<f64>, Vec<f64>) {
    let m = moments.len(); // n + 1
    let mut t_mat = vec![0.0; m * m];
    for i in 0..m {
        for j in 0..m {
            let lag = if i >= j { i - j } else { j - i };
            t_mat[i * m + j] = moments[lag] + if i == j { ridge } else { 0.0 };
        }
    }
    let (t_inv, _, _) = spd_powers(&t_mat, m, 1e-12);
    let mut kn_vals = vec![0.0; n_grid];
    let mut rho_vals = vec![0.0; n_grid];
    for g in 0..n_grid {
        let theta = 2.0 * PI * (g as f64) / (n_grid as f64);
        let mut er = vec![0.0; m];
        let mut ei = vec![0.0; m];
        for k in 0..m {
            let ang = (k as f64) * theta;
            er[k] = ang.cos();
            ei[k] = ang.sin();
        }
        // e(theta)^* T^{-1} e(theta) = er^T T^{-1} er + ei^T T^{-1} ei (since T^{-1} is real symmetric!)
        let kn = quad_form(&t_inv, &er, m) + quad_form(&t_inv, &ei, m);
        kn_vals[g] = kn;
        rho_vals[g] = (m as f64) / kn.max(1e-18);
    }
    (kn_vals, rho_vals)
}

/// Exact empirical autocorrelations c_k = (1/N) sum_{t=0}^{N-1} g(x_t) g(x_{t+k}) from trajectories
/// initialized near the golden-mean KAM torus (p0 = 2*pi*(sqrt(5)-1)/2) to probe KAM breakup!
fn chirikov_kam_torus_moments(k_param: f64, n_lags: usize, n_traj: usize, traj_len: usize) -> Vec<f64> {
    let mut rng = DetRng::new(20261217);
    let mut moments = vec![0.0; n_lags + 1];
    let mut total_samples = 0usize;
    let phi_inv = 0.5 * (5.0f64.sqrt() - 1.0);
    let p_golden = 2.0 * PI * phi_inv;
    for _ in 0..n_traj {
        let mut q = rng.next_f64() * 2.0 * PI;
        let mut p = (p_golden + (rng.next_f64() - 0.5) * 0.15).rem_euclid(2.0 * PI);
        let mut vals = Vec::with_capacity(traj_len + n_lags + 1);
        for _ in 0..(traj_len + n_lags + 1) {
            vals.push(q.cos());
            let (qn, pn) = chirikov_step(q, p, k_param);
            q = qn;
            p = pn;
        }
        for t in 0..traj_len {
            let g0 = vals[t];
            for lag in 0..=n_lags {
                moments[lag] += g0 * vals[t + lag];
            }
            total_samples += 1;
        }
    }
    let inv = 1.0 / (total_samples as f64);
    for v in &mut moments {
        *v *= inv;
    }
    moments
}

/// Run a full Chirikov Standard Map benchmark at coupling K, Fourier order max_m, horizon T.
/// Returns: (edmd_energy_drift, mpedmd_energy_drift, edmd_unitarity_defect, mpedmd_unitarity_defect,
///           resdmd_min_residual, cd_scaling_beta_avg, spectral_entropy_cd)
fn evaluate_chirikov(k_param: f64, max_m: i32, horizon_t: usize) -> (f64, f64, f64, f64, f64, f64, f64) {
    let mut rng = DetRng::new(424242);
    let m_samples = 1200usize;
    let mut xs = Vec::with_capacity(m_samples);
    let mut ys = Vec::with_capacity(m_samples);
    for _ in 0..m_samples {
        let q = rng.next_f64() * 2.0 * PI;
        let p = rng.next_f64() * 2.0 * PI;
        let (qn, pn) = chirikov_step(q, p, k_param);
        xs.push(torus_fourier_basis(q, p, max_m));
        ys.push(torus_fourier_basis(qn, pn, max_m));
    }
    let km = build_koopman(&xs, &ys, 1e-8);
    let d = km.dim;
    let u_edmd = unitarity_defect(&km.k_edmd, &km.g, d);
    let u_mp = unitarity_defect(&km.k_mp, &km.g, d);

    // Observable g = cos(q) (index 1 in basis? Let's locate exact index:
    // index 0 is 1.0; m1=0, m2=1..max_m come first; then m1=1, m2=-max_m..max_m.
    // Let's take g_vec with unit G-norm on a non-constant mode (cos(q), i.e., m1=1, m2=0).
    let mut g_vec = vec![0.0; d];
    let idx_cos_q = 1 + 2 * (max_m as usize) + 2 * (max_m as usize); // m1=0 has max_m pairs, m1=1 has m2=-max_m..0
    let idx = if idx_cos_q < d { idx_cos_q } else { 1 };
    g_vec[idx] = 1.0;
    let e0 = quad_form(&km.g, &g_vec, d).sqrt();

    let ke_t = mat_pow(&km.k_edmd, d, horizon_t);
    let kmp_t = mat_pow(&km.k_mp, d, horizon_t);

    let g_edmd_t = matvec(&ke_t, &g_vec, d, d);
    let g_mp_t = matvec(&kmp_t, &g_vec, d, d);
    let e_edmd_t = quad_form(&km.g, &g_edmd_t, d).sqrt();
    let e_mp_t = quad_form(&km.g, &g_mp_t, d).sqrt();

    let edmd_drift = ((e_edmd_t - e0).abs()) / e0.max(1e-15);
    let mp_drift = ((e_mp_t - e0).abs()) / e0.max(1e-15);

    // ResDMD residual of cos(q) at its Rayleigh quotient lambda = <K g, g>_G / <g, g>_G
    let ag = matvec(&km.a, &g_vec, d, d);
    let rayleigh = dot(&g_vec, &ag) / quad_form(&km.g, &g_vec, d).max(1e-18);
    let zeros = vec![0.0; d];
    let res_cos_q = resdmd_residual_complex(&km, &g_vec, &zeros, rayleigh, 0.0);

    // Christoffel-Darboux scaling exponent beta at peak frequency between n1=8 and n2=24
    let moments = chirikov_kam_torus_moments(k_param, 24, 64, 64);
    let (kn_8, _) = christoffel_darboux_density(&moments[0..9], 128, 1e-6);
    let (kn_24, rho_24) = christoffel_darboux_density(&moments[0..25], 128, 1e-6);
    // Find peak spectral density bin (minimum K_n -> maximum rho_CD)
    let mut peak_idx = 0usize;
    let mut peak_rho = -1.0f64;
    for i in 0..128 {
        if rho_24[i] > peak_rho {
            peak_rho = rho_24[i];
            peak_idx = i;
        }
    }
    let log_ratio_n = (25.0f64 / 9.0f64).ln();
    let peak_beta = (kn_24[peak_idx] / kn_8[peak_idx].max(1e-15)).ln() / log_ratio_n;

    // Normalized spectral entropy of rho_CD
    let sum_rho: f64 = rho_24.iter().sum();
    let mut ent = 0.0;
    for &r in &rho_24 {
        let p = r / sum_rho.max(1e-18);
        if p > 1e-15 {
            ent -= p * p.ln();
        }
    }
    let norm_ent = ent / (128.0f64).ln();

    (edmd_drift, mp_drift, u_edmd, u_mp, res_cos_q, peak_beta, norm_ent)
}

/// Duffing oscillator benchmark: eps = 0 (pure linear harmonic control) vs eps > 0 (nonlinear shear chaos).
fn evaluate_duffing(eps: f64, deg: usize, horizon_t: usize) -> (f64, f64, f64, f64, f64) {
    let mut rng = DetRng::new(987654);
    let m_samples = 1000usize;
    let dt = 0.25;
    let mut xs = Vec::with_capacity(m_samples);
    let mut ys = Vec::with_capacity(m_samples);
    // Sample from an energy-invariant disk/annulus in phase space (exact Liouville measure!)
    // Actually sample uniformly on phase-space shell H(q,p) <= E_max via rejection sampling
    // so the sampling distribution is strictly invariant under the Hamiltonian flow!
    let e_max = 2.0;
    while xs.len() < m_samples {
        let q = (rng.next_f64() * 2.0 - 1.0) * 2.2;
        let p = (rng.next_f64() * 2.0 - 1.0) * 2.2;
        let h_val = 0.5 * p * p + 0.5 * q * q + 0.25 * eps * q * q * q * q;
        if h_val <= e_max {
            let (qn, pn) = duffing_step(q, p, eps, dt, 10);
            xs.push(poly_basis_2d(q, p, deg));
            ys.push(poly_basis_2d(qn, pn, deg));
        }
    }
    let km = build_koopman(&xs, &ys, 1e-10);
    let d = km.dim;
    let u_edmd = unitarity_defect(&km.k_edmd, &km.g, d);
    let u_mp = unitarity_defect(&km.k_mp, &km.g, d);

    // Observable g(q,p) = q (index 1 in poly_basis_2d: [1, p, q, ...])
    let mut g_vec = vec![0.0; d];
    g_vec[2] = 1.0; // q
    let e0 = quad_form(&km.g, &g_vec, d).sqrt();

    let ke_t = mat_pow(&km.k_edmd, d, horizon_t);
    let kmp_t = mat_pow(&km.k_mp, d, horizon_t);
    let e_edmd_t = quad_form(&km.g, &matvec(&ke_t, &g_vec, d, d), d).sqrt();
    let e_mp_t = quad_form(&km.g, &matvec(&kmp_t, &g_vec, d, d), d).sqrt();

    let edmd_drift = (e_edmd_t - e0).abs() / e0.max(1e-15);
    let mp_drift = (e_mp_t - e0).abs() / e0.max(1e-15);

    // ResDMD residual of complex harmonic eigenfunction z = q + i*p at lambda = exp(-i*dt)
    let mut gr = vec![0.0; d];
    let mut gi = vec![0.0; d];
    gr[2] = 1.0; // q
    gi[1] = 1.0; // p
    let res_z = resdmd_residual_complex(&km, &gr, &gi, dt.cos(), -dt.sin());

    (edmd_drift, mp_drift, u_edmd, u_mp, res_z)
}

/// Arnold Cat Map benchmark: pure Lebesgue continuous spectrum!
fn evaluate_arnold_cat(max_m: i32, horizon_t: usize) -> (f64, f64, f64, f64, f64) {
    let mut rng = DetRng::new(135791);
    let m_samples = 1200usize;
    let mut xs = Vec::with_capacity(m_samples);
    let mut ys = Vec::with_capacity(m_samples);
    for _ in 0..m_samples {
        let q = rng.next_f64() * 2.0 * PI;
        let p = rng.next_f64() * 2.0 * PI;
        let (qn, pn) = arnold_cat_step(q, p);
        xs.push(torus_fourier_basis(q, p, max_m));
        ys.push(torus_fourier_basis(qn, pn, max_m));
    }
    let km = build_koopman(&xs, &ys, 1e-8);
    let d = km.dim;
    let u_edmd = unitarity_defect(&km.k_edmd, &km.g, d);
    let u_mp = unitarity_defect(&km.k_mp, &km.g, d);
    let mut g_vec = vec![0.0; d];
    g_vec[1] = 1.0;
    let e0 = quad_form(&km.g, &g_vec, d).sqrt();
    let ke_t = mat_pow(&km.k_edmd, d, horizon_t);
    let kmp_t = mat_pow(&km.k_mp, d, horizon_t);
    let e_edmd_t = quad_form(&km.g, &matvec(&ke_t, &g_vec, d, d), d).sqrt();
    let e_mp_t = quad_form(&km.g, &matvec(&kmp_t, &g_vec, d, d), d).sqrt();
    let edmd_drift = (e_edmd_t - e0).abs() / e0.max(1e-15);
    let mp_drift = (e_mp_t - e0).abs() / e0.max(1e-15);
    let zeros = vec![0.0; d];
    let res_cat = resdmd_residual_complex(&km, &g_vec, &zeros, 0.0, 0.0);
    (edmd_drift, mp_drift, u_edmd, u_mp, res_cat)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() >= 5 && args[1] == "--query" {
        // 4D blind oracle query: [eps, chaos_k, dict_deg, horizon_t]
        let eps: f64 = args[2].parse().unwrap_or(0.5);
        let k_param: f64 = args[3].parse().unwrap_or(1.0);
        let deg: usize = args[4].parse::<f64>().unwrap_or(2.0).round().max(1.0).min(4.0) as usize;
        let horizon_t: usize = if args.len() >= 6 {
            args[5].parse::<f64>().unwrap_or(500.0).round().max(10.0).min(2000.0) as usize
        } else {
            500
        };
        let (ed_c, mpd_c, _ue_c, _ump_c, res_c, beta_c, ent_c) =
            evaluate_chirikov(k_param.max(0.0), deg.min(3) as i32, horizon_t);
        let (ed_d, mpd_d, _ue_d, _ump_d, res_d) =
            evaluate_duffing(eps.max(0.0), deg.max(2).min(4), horizon_t);
        println!(
            "{{\"edmd_drift_chirikov\":{:.12e},\"mp_drift_chirikov\":{:.12e},\"res_chirikov\":{:.12e},\"cd_beta\":{:.12e},\"cd_ent\":{:.12e},\"edmd_drift_duffing\":{:.12e},\"mp_drift_duffing\":{:.12e},\"res_duffing\":{:.12e}}}",
            ed_c, mpd_c, res_c, beta_c, ent_c, ed_d, mpd_d, res_d
        );
        return;
    }

    println!("=== STAGE 1: BLIND EXACT RUST ORACLE (KOOPMAN CONTINUOUS-SPECTRUM CHAOS) ===");
    println!("\n--- 1. Chirikov Standard Map KAM -> Chaos Sweep (T = 1000, max_m = 2, d = 25) ---");
    for &k in &[0.0, 0.3, 0.7, 0.9716, 1.5, 2.5, 4.0] {
        let (ed, mpd, ue, ump, res, beta, ent) = evaluate_chirikov(k, 2, 1000);
        println!(
            "K={:6.4} | EDMD_drift={:.6e} mpEDMD_drift={:.3e} | U_def: EDMD={:.4} mp={:.3e} | ResDMD={:.4} | CD_beta={:.4} CD_ent={:.4}",
            k, ed, mpd, ue, ump, res, beta, ent
        );
    }

    println!("\n--- 2. Duffing Nonlinear Oscillator (eps=0 Linear Control vs eps>0 Continuous Shear, T = 1000, deg = 3) ---");
    for &eps in &[0.0, 0.1, 0.5, 1.0, 2.0, 4.0] {
        let (ed, mpd, ue, ump, res) = evaluate_duffing(eps, 3, 1000);
        println!(
            "eps={:4.2} | EDMD_drift={:.6e} mpEDMD_drift={:.3e} | U_def: EDMD={:.4} mp={:.3e} | ResDMD(q+ip)={:.6e}",
            eps, ed, mpd, ue, ump, res
        );
    }

    println!("\n--- 3. Arnold Cat Map (Pure Lebesgue Continuous Spectrum, T = 1000, max_m = 2) ---");
    let (ed, mpd, ue, ump, res) = evaluate_arnold_cat(2, 1000);
    println!(
        "ArnoldCat | EDMD_drift={:.6e} mpEDMD_drift={:.3e} | U_def: EDMD={:.4} mp={:.3e} | ResDMD={:.4}",
        ed, mpd, ue, ump, res
    );

    println!("\n--- 4. Cayley-Unitary Exact Norm Check (skew-symmetric A -> U = (I-A)^-1 (I+A)) ---");
    let n = 6usize;
    let mut a_skew = vec![0.0; n * n];
    let mut rng = DetRng::new(777);
    for i in 0..n {
        for j in (i + 1)..n {
            let v = (rng.next_f64() - 0.5) * 1.4;
            a_skew[i * n + j] = v;
            a_skew[j * n + i] = -v;
        }
    }
    let mut i_minus_a = vec![0.0; n * n];
    let mut i_plus_a = vec![0.0; n * n];
    for i in 0..n {
        for j in 0..n {
            let id = if i == j { 1.0 } else { 0.0 };
            i_minus_a[i * n + j] = id - a_skew[i * n + j];
            i_plus_a[i * n + j] = id + a_skew[i * n + j];
        }
    }
    let mut u_cayley = vec![0.0; n * n];
    for col in 0..n {
        let mut rhs = vec![0.0; n];
        for r in 0..n {
            rhs[r] = i_plus_a[r * n + col];
        }
        if let Some(x) = solve_linear(&i_minus_a, &rhs, n) {
            for r in 0..n {
                u_cayley[r * n + col] = x[r];
            }
        }
    }
    let mut id_n = vec![0.0; n * n];
    for i in 0..n {
        id_n[i * n + i] = 1.0;
    }
    let cayley_def = unitarity_defect(&u_cayley, &id_n, n);
    let u_2000 = mat_pow(&u_cayley, n, 2000);
    let v0 = vec![1.0, -0.5, 0.3, 0.8, -0.2, 0.4];
    let n0 = dot(&v0, &v0).sqrt();
    let v_2000 = matvec(&u_2000, &v0, n, n);
    let n_2000 = dot(&v_2000, &v_2000).sqrt();
    println!(
        "Cayley6x6 | U_def={:.3e} | T=2000_norm_drift={:.3e}",
        cayley_def,
        (n_2000 - n0).abs() / n0
    );
}
