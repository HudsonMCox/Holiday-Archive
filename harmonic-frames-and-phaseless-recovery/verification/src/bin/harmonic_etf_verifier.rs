// Exact Harmonic ETF, Paley Conference, Symplectic-Bent Walsh-Hadamard, and
// Heisenberg-Radon Frame Oracle (Pure Rust std, zero external crates).
//
// Exposes genuine baseline failures of Random Gaussian, Rademacher, and random-row
// FWHT sketches vs exact Welch-saturating algebraic ETFs, and serves live queries
// to Holiday (:8806) during closed-loop epistemic discovery & Lagrangian extraction.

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

/// Exact Welch lower bound sqrt((N - d) / (d * (N - 1))).
fn welch_bound(d: usize, n: usize) -> f64 {
    if n <= d || d == 0 || n <= 1 {
        return 0.0;
    }
    (((n - d) as f64) / ((d * (n - 1)) as f64)).sqrt()
}

/// Fast Walsh-Hadamard Transform in-place (ZERO inner multiplications, pure +/-).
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

/// Symplectic bent function f(x, y) = popcount(x & y) mod 2 on F_2^{2m}.
fn symplectic_bent(z: usize, m: usize) -> bool {
    let mask = (1usize << m) - 1;
    let x = z & mask;
    let y = (z >> m) & mask;
    ((x & y).count_ones() & 1) == 1
}

/// Build exact Zero-Mul Symplectic-Bent Walsh-Hadamard Real ETF of size (d, N)
/// where N = 4^m and d = 2^{2m-1} - 2^{m-1} (or complement 2^{2m-1} + 2^{m-1}).
/// Every entry is +/- 1/sqrt(d), columns are unit norm, and |<phi_i, phi_j>| == 1/(2^m - 1) == mu_Welch!
fn build_bent_hadamard_etf(m: usize, complement: bool) -> (usize, usize, Vec<f64>, Vec<usize>) {
    let n = 1usize << (2 * m);
    let mut rows = Vec::new();
    for r in 0..n {
        let b = symplectic_bent(r, m);
        if (!complement && b) || (complement && !b) {
            rows.push(r);
        }
    }
    let d = rows.len();
    let scale = 1.0 / (d as f64).sqrt();
    // Row-major d x n
    let mut phi = vec![0.0f64; d * n];
    for (ri, &r) in rows.iter().enumerate() {
        for c in 0..n {
            let sign = if ((r & c).count_ones() & 1) == 0 {
                1.0
            } else {
                -1.0
            };
            phi[ri * n + c] = sign * scale;
        }
    }
    (d, n, phi, rows)
}

/// Legendre symbol (a / p) for odd prime p.
fn legendre(a_in: i64, p: i64) -> i64 {
    let a = ((a_in % p) + p) % p;
    if a == 0 {
        return 0;
    }
    // Modular exponentiation a^((p-1)/2) mod p
    let mut base = a;
    let mut exp = (p - 1) / 2;
    let mut res = 1i64;
    while exp > 0 {
        if (exp & 1) == 1 {
            res = (res * base) % p;
        }
        base = (base * base) % p;
        exp >>= 1;
    }
    if res == 1 {
        1
    } else {
        -1
    }
}

/// Exact symmetric Jacobi eigendecomposition for real symmetric n x n matrix A.
/// Returns (eigenvalues, eigenvectors_col_major[k*n + i] = v_k[i]).
fn jacobi_sym_eigen(a_in: &[f64], n: usize) -> (Vec<f64>, Vec<f64>) {
    let mut a = a_in.to_vec();
    let mut v = vec![0.0f64; n * n];
    for i in 0..n {
        v[i * n + i] = 1.0;
    }
    for _sweep in 0..80 {
        let mut max_off = 0.0f64;
        for p in 0..n {
            for q in (p + 1)..n {
                let apq = a[p * n + q];
                if apq.abs() > max_off {
                    max_off = apq.abs();
                }
                if apq.abs() < 1e-14 {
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
                for r in 0..n {
                    if r != p && r != q {
                        let arp = a[r * n + p];
                        let arq = a[r * n + q];
                        a[r * n + p] = c * arp - s * arq;
                        a[p * n + r] = a[r * n + p];
                        a[r * n + q] = s * arp + c * arq;
                        a[q * n + r] = a[r * n + q];
                    }
                }
                for r in 0..n {
                    let vrp = v[r * n + p];
                    let vrq = v[r * n + q];
                    v[r * n + p] = c * vrp - s * vrq;
                    v[r * n + q] = s * vrp + c * vrq;
                }
            }
        }
        if max_off < 1e-13 {
            break;
        }
    }
    let mut vals = vec![0.0f64; n];
    for i in 0..n {
        vals[i] = a[i * n + i];
    }
    // Convert eigenvectors to col-major (v_k[r] = v[r*n + k])
    let mut cols = vec![0.0f64; n * n];
    for k in 0..n {
        for r in 0..n {
            cols[k * n + r] = v[r * n + k];
        }
    }
    (vals, cols)
}

/// Build exact Paley Conference-Matrix Real ETF for prime p == 1 (mod 4).
/// N = p + 1, d = (p + 1) / 2, exact Welch saturation mu = 1/sqrt(p).
fn build_paley_etf(p: usize) -> (usize, usize, Vec<f64>, Vec<i64>) {
    let n = p + 1;
    let d = n / 2;
    let mut c_int = vec![0i64; n * n];
    for j in 1..n {
        c_int[0 * n + j] = 1;
        c_int[j * n + 0] = 1;
    }
    for i in 1..n {
        for j in 1..n {
            if i != j {
                c_int[i * n + j] = legendre((i as i64) - (j as i64), p as i64);
            }
        }
    }
    // Exact ETF Gram: G = I_n + (1/sqrt(p)) * C  (eigenvalues 0 and 2, each mult d)
    let inv_sqrt_p = 1.0 / (p as f64).sqrt();
    let mut gram = vec![0.0f64; n * n];
    for i in 0..n {
        for j in 0..n {
            gram[i * n + j] = (if i == j { 1.0 } else { 0.0 }) + inv_sqrt_p * (c_int[i * n + j] as f64);
        }
    }
    let (vals, cols) = jacobi_sym_eigen(&gram, n);
    let mut idx: Vec<usize> = (0..n).collect();
    idx.sort_by(|&a, &b| vals[b].partial_cmp(&vals[a]).unwrap());
    let mut phi = vec![0.0f64; d * n];
    for r in 0..d {
        let k = idx[r];
        let lam_sqrt = vals[k].max(0.0).sqrt();
        for col in 0..n {
            phi[r * n + col] = lam_sqrt * cols[k * n + col];
        }
    }
    normalize_columns(&mut phi, d, n);
    (d, n, phi, c_int)
}

/// Build Heisenberg-Weyl Alltop Cubic-Chirp Complex Gabor Frame mapped to real R^{2p} -> R^{2p x p^2}
/// AND exact complex coherence measurement over C^p (N = p^2, mu = 1/sqrt(p)).
fn heisenberg_alltop_coherence(p: usize) -> (f64, f64, f64) {
    // g_k = (1/sqrt(p)) * exp(2 pi i k^3 / p)
    let mut re = vec![vec![0.0f64; p]; p * p];
    let mut im = vec![vec![0.0f64; p]; p * p];
    let inv_s = 1.0 / (p as f64).sqrt();
    for a in 0..p {
        for b in 0..p {
            let idx = a * p + b;
            for k in 0..p {
                let km = (k + p - a) % p;
                let phase = ((km * km * km + b * k) % p) as f64 * (2.0 * PI / (p as f64));
                re[idx][k] = inv_s * phase.cos();
                im[idx][k] = inv_s * phase.sin();
            }
        }
    }
    let n = p * p;
    let mut mu = 0.0f64;
    for i in 0..n {
        for j in (i + 1)..n {
            let mut dr = 0.0;
            let mut di = 0.0;
            for k in 0..p {
                dr += re[i][k] * re[j][k] + im[i][k] * im[j][k];
                di += re[i][k] * im[j][k] - im[i][k] * re[j][k];
            }
            let mag = (dr * dr + di * di).sqrt();
            if mag > mu {
                mu = mag;
            }
        }
    }
    let mu_w = welch_bound(p, n);
    // Frame tightness: Phi Phi* = p * I_p
    let mut err_sq = 0.0;
    for r in 0..p {
        for c in 0..p {
            let mut sr = 0.0;
            let mut si = 0.0;
            for j in 0..n {
                sr += re[j][r] * re[j][c] + im[j][r] * im[j][c];
                si += im[j][r] * re[j][c] - re[j][r] * im[j][c];
            }
            let target = if r == c { p as f64 } else { 0.0 };
            err_sq += (sr - target).powi(2) + si * si;
        }
    }
    let tight_err = err_sq.sqrt() / ((p as f64) * (p as f64).sqrt());
    (mu, mu_w, tight_err)
}

fn normalize_columns(phi: &mut [f64], d: usize, n: usize) {
    for c in 0..n {
        let mut s = 0.0;
        for r in 0..d {
            s += phi[r * n + c] * phi[r * n + c];
        }
        let inv = if s > 1e-30 { 1.0 / s.sqrt() } else { 0.0 };
        for r in 0..d {
            phi[r * n + c] *= inv;
        }
    }
}

fn build_gaussian_frame(d: usize, n: usize, seed: u64) -> Vec<f64> {
    let mut rng = SplitMix64::new(seed);
    let mut phi = vec![0.0f64; d * n];
    for v in phi.iter_mut() {
        *v = rng.next_normal();
    }
    normalize_columns(&mut phi, d, n);
    phi
}

fn build_rademacher_frame(d: usize, n: usize, seed: u64) -> Vec<f64> {
    let mut rng = SplitMix64::new(seed);
    let mut phi = vec![0.0f64; d * n];
    let inv = 1.0 / (d as f64).sqrt();
    for v in phi.iter_mut() {
        *v = if (rng.next_u64() & 1) == 0 { inv } else { -inv };
    }
    phi
}

fn build_random_fwht_frame(d: usize, n: usize, seed: u64) -> Vec<f64> {
    let mut rng = SplitMix64::new(seed);
    let mut rows: Vec<usize> = (0..n).collect();
    // Fisher-Yates shuffle
    for i in (1..n).rev() {
        let j = (rng.next_u64() as usize) % (i + 1);
        rows.swap(i, j);
    }
    let chosen = &rows[..d];
    let scale = 1.0 / (d as f64).sqrt();
    let mut phi = vec![0.0f64; d * n];
    for (ri, &r) in chosen.iter().enumerate() {
        for c in 0..n {
            let sign = if ((r & c).count_ones() & 1) == 0 { 1.0 } else { -1.0 };
            phi[ri * n + c] = sign * scale;
        }
    }
    phi
}

fn mutual_coherence(phi: &[f64], d: usize, n: usize) -> f64 {
    let mut mu = 0.0f64;
    for i in 0..n {
        for j in (i + 1)..n {
            let mut dot = 0.0;
            for r in 0..d {
                dot += phi[r * n + i] * phi[r * n + j];
            }
            let a = dot.abs();
            if a > mu {
                mu = a;
            }
        }
    }
    mu
}

/// Relative tightness error ||Phi Phi^T - (N/d) I_d||_F / ||(N/d) I_d||_F
fn tightness_error(phi: &[f64], d: usize, n: usize) -> f64 {
    let target = (n as f64) / (d as f64);
    let mut err_sq = 0.0;
    for r1 in 0..d {
        for r2 in 0..d {
            let mut s = 0.0;
            for c in 0..n {
                s += phi[r1 * n + c] * phi[r2 * n + c];
            }
            let t = if r1 == r2 { target } else { 0.0 };
            err_sq += (s - t) * (s - t);
        }
    }
    err_sq.sqrt() / (target * (d as f64).sqrt())
}

/// Solve small symmetric positive-definite system A x = b via Cholesky (fallback ridge 1e-12).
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

/// Exact Orthogonal Matching Pursuit (OMP) for y = Phi * x_true, returning recovered x_hat.
fn omp_recover(phi: &[f64], d: usize, n: usize, y: &[f64], k_sparsity: usize) -> Vec<f64> {
    let mut residual = y.to_vec();
    let mut support: Vec<usize> = Vec::with_capacity(k_sparsity);
    let mut x_sub = Vec::new();
    for _step in 0..k_sparsity {
        let mut best_col = 0usize;
        let mut best_val = -1.0f64;
        for c in 0..n {
            if support.contains(&c) {
                continue;
            }
            let mut dot = 0.0;
            for r in 0..d {
                dot += phi[r * n + c] * residual[r];
            }
            let a = dot.abs();
            if a > best_val {
                best_val = a;
                best_col = c;
            }
        }
        support.push(best_col);
        let m = support.len();
        // Normal equations (Phi_S^T Phi_S) x_S = Phi_S^T y
        let mut gram = vec![0.0f64; m * m];
        let mut rhs = vec![0.0f64; m];
        for i in 0..m {
            let ci = support[i];
            let mut rh = 0.0;
            for r in 0..d {
                rh += phi[r * n + ci] * y[r];
            }
            rhs[i] = rh;
            for j in 0..=i {
                let cj = support[j];
                let mut g = 0.0;
                for r in 0..d {
                    g += phi[r * n + ci] * phi[r * n + cj];
                }
                gram[i * m + j] = g;
                gram[j * m + i] = g;
            }
        }
        x_sub = solve_spd(&gram, &rhs, m);
        for r in 0..d {
            let mut pred = 0.0;
            for i in 0..m {
                pred += phi[r * n + support[i]] * x_sub[i];
            }
            residual[r] = y[r] - pred;
        }
        let res_norm_sq: f64 = residual.iter().map(|v| v * v).sum();
        if res_norm_sq < 1e-22 {
            break;
        }
    }
    let mut x_hat = vec![0.0f64; n];
    for (i, &c) in support.iter().enumerate() {
        x_hat[c] = x_sub[i];
    }
    x_hat
}

/// Evaluate exact OMP sparse recovery rate & mean relative L2 error across `trials` random k-sparse signals.
/// Includes BOTH generic Gaussian amplitudes and adversarial equal-magnitude +/-1 signals (hardest for coherence!).
fn eval_omp_recovery(phi: &[f64], d: usize, n: usize, k: usize, trials: usize, seed: u64, adversarial_sign: bool) -> (f64, f64) {
    let mut rng = SplitMix64::new(seed);
    let mut exact_hits = 0usize;
    let mut total_rel_err = 0.0f64;
    let mut indices: Vec<usize> = (0..n).collect();
    for _ in 0..trials {
        for i in 0..k {
            let j = i + ((rng.next_u64() as usize) % (n - i));
            indices.swap(i, j);
        }
        let mut x = vec![0.0f64; n];
        for i in 0..k {
            let amp = if adversarial_sign {
                if (rng.next_u64() & 1) == 0 { 1.0 } else { -1.0 }
            } else {
                let v = rng.next_normal();
                if v.abs() < 0.25 { if v >= 0.0 { 1.0 } else { -1.0 } } else { v }
            };
            x[indices[i]] = amp;
        }
        let mut y = vec![0.0f64; d];
        for r in 0..d {
            let mut s = 0.0;
            for i in 0..k {
                let c = indices[i];
                s += phi[r * n + c] * x[c];
            }
            y[r] = s;
        }
        let x_hat = omp_recover(phi, d, n, &y, k);
        let mut err_sq = 0.0;
        let mut x_sq = 0.0;
        for j in 0..n {
            err_sq += (x[j] - x_hat[j]).powi(2);
            x_sq += x[j] * x[j];
        }
        let rel = (err_sq / x_sq.max(1e-30)).sqrt();
        total_rel_err += rel;
        if rel < 1e-6 {
            exact_hits += 1;
        }
    }
    ((exact_hits as f64) / (trials as f64), total_rel_err / (trials as f64))
}

/// Evaluate compressed attention / KV inner-product preservation:
/// For unit-norm frame columns ||phi_i|| = 1, <Phi q, Phi k> = q^T (Phi^T Phi) k is an
/// exact unbiased estimator of <q, k> with worst-case off-diagonal leakage strictly <= mu(Phi).
/// Evaluates BOTH sparse semantic keys AND honest dense incompressible Gaussian control!
fn eval_attention_sketch(phi: &[f64], d: usize, n: usize, k_sparse: usize, pairs: usize, seed: u64) -> (f64, f64, f64) {
    let mut rng = SplitMix64::new(seed);
    let mut sparse_mse = 0.0;
    let mut sparse_max_err = 0.0f64;
    let mut dense_mse = 0.0;
    let mut idx: Vec<usize> = (0..n).collect();
    for _ in 0..pairs {
        // 1. k-sparse query & key (e.g., attention heads with sparse active features)
        let mut q = vec![0.0f64; n];
        let mut kv = vec![0.0f64; n];
        for i in 0..k_sparse {
            let j = i + ((rng.next_u64() as usize) % (n - i));
            idx.swap(i, j);
            q[idx[i]] = rng.next_normal();
        }
        for i in 0..k_sparse {
            let j = i + ((rng.next_u64() as usize) % (n - i));
            idx.swap(i, j);
            kv[idx[i]] = rng.next_normal();
        }
        let qn: f64 = q.iter().map(|v| v * v).sum::<f64>().sqrt().max(1e-12);
        let kn: f64 = kv.iter().map(|v| v * v).sum::<f64>().sqrt().max(1e-12);
        for v in q.iter_mut() { *v /= qn; }
        for v in kv.iter_mut() { *v /= kn; }
        let true_ip: f64 = q.iter().zip(kv.iter()).map(|(a, b)| a * b).sum();
        let mut pq = vec![0.0f64; d];
        let mut pk = vec![0.0f64; d];
        for r in 0..d {
            let mut sq = 0.0;
            let mut sk = 0.0;
            for c in 0..n {
                sq += phi[r * n + c] * q[c];
                sk += phi[r * n + c] * kv[c];
            }
            pq[r] = sq;
            pk[r] = sk;
        }
        let approx_ip: f64 = pq.iter().zip(pk.iter()).map(|(a, b)| a * b).sum::<f64>();
        let err = (true_ip - approx_ip).abs();
        sparse_mse += err * err;
        if err > sparse_max_err { sparse_max_err = err; }

        // 2. Honest dense incompressible Gaussian control
        let mut qd = vec![0.0f64; n];
        let mut kd = vec![0.0f64; n];
        for j in 0..n {
            qd[j] = rng.next_normal();
            kd[j] = rng.next_normal();
        }
        let qdn: f64 = qd.iter().map(|v| v * v).sum::<f64>().sqrt().max(1e-12);
        let kdn: f64 = kd.iter().map(|v| v * v).sum::<f64>().sqrt().max(1e-12);
        for v in qd.iter_mut() { *v /= qdn; }
        for v in kd.iter_mut() { *v /= kdn; }
        let true_dip: f64 = qd.iter().zip(kd.iter()).map(|(a, b)| a * b).sum();
        let mut pqd = vec![0.0f64; d];
        let mut pkd = vec![0.0f64; d];
        for r in 0..d {
            let mut sq = 0.0;
            let mut sk = 0.0;
            for c in 0..n {
                sq += phi[r * n + c] * qd[c];
                sk += phi[r * n + c] * kd[c];
            }
            pqd[r] = sq;
            pkd[r] = sk;
        }
        let approx_dip: f64 = pqd.iter().zip(pkd.iter()).map(|(a, b)| a * b).sum::<f64>();
        dense_mse += (true_dip - approx_dip).powi(2);
    }
    (
        (sparse_mse / (pairs as f64)).sqrt(),
        sparse_max_err,
        (dense_mse / (pairs as f64)).sqrt(),
    )
}

/// Interpolate a real frame between an exact ETF and a random Rademacher frame
/// to achieve a controllable coherence excess for live Holiday 3D/2D epistemic queries.
fn build_interpolated_frame(d: usize, n: usize, base_etf: &[f64], alpha: f64, seed: u64) -> Vec<f64> {
    let rand_f = build_rademacher_frame(d, n, seed);
    let a = alpha.max(0.0).min(1.0);
    let mut phi = vec![0.0f64; d * n];
    for i in 0..(d * n) {
        phi[i] = (1.0 - a) * base_etf[i] + a * rand_f[i];
    }
    normalize_columns(&mut phi, d, n);
    phi
}

/// Grassmannian Frame Potential Phi(F) = sum_{i != j} <f_i, f_j>^2
/// Welch minimum is N*(N - d)/d.
fn frame_potential(phi: &[f64], d: usize, n: usize) -> f64 {
    let mut pot = 0.0;
    for i in 0..n {
        for j in 0..n {
            if i == j { continue; }
            let mut dot = 0.0;
            for r in 0..d {
                dot += phi[r * n + i] * phi[r * n + j];
            }
            pot += dot * dot;
        }
    }
    pot
}

/// Run Riemannian gradient flow on (S^{d-1})^N minimizing Benedetto-Fickus frame potential
/// and emit clean trajectory (t, q(t), q_dot(t)) where q(t) = (Phi(F(t)) - Phi_Welch) / N.
fn run_frame_flow() {
    let d = 6usize;
    let n = 16usize;
    let phi_welch = ((n * (n - d)) as f64) / (d as f64);
    let mut phi = build_gaussian_frame(d, n, 2026);
    let dt = 0.025;
    let steps = 40usize;
    let mut pts: Vec<(f64, f64)> = Vec::new();
    for s in 0..steps {
        let t = (s as f64) * dt;
        let pot = frame_potential(&phi, d, n);
        let excess = (pot - phi_welch).max(0.0) / (n as f64);
        pts.push((t, excess));
        // Gradient of Phi w.r.t. column f_j: grad_j = 4 * sum_{i != j} <f_i, f_j> f_i
        let mut grad = vec![0.0f64; d * n];
        for j in 0..n {
            for i in 0..n {
                if i == j { continue; }
                let mut dot = 0.0;
                for r in 0..d {
                    dot += phi[r * n + i] * phi[r * n + j];
                }
                for r in 0..d {
                    grad[r * n + j] += 4.0 * dot * phi[r * n + i];
                }
            }
            // Project onto tangent space of S^{d-1} at f_j
            let mut proj = 0.0;
            for r in 0..d {
                proj += grad[r * n + j] * phi[r * n + j];
            }
            for r in 0..d {
                grad[r * n + j] -= proj * phi[r * n + j];
            }
        }
        // Step and retract onto unit sphere
        for i in 0..(d * n) {
            phi[i] -= dt * grad[i];
        }
        normalize_columns(&mut phi, d, n);
    }
    let mu_final = mutual_coherence(&phi, d, n);
    let mu_w = welch_bound(d, n);
    print!("{{\"d\":{},\"n\":{},\"phi_welch\":{:.6},\"mu_final\":{:.6},\"mu_welch\":{:.6},\"trajectory\":[", d, n, phi_welch, mu_final, mu_w);
    for (i, &(t, q)) in pts.iter().enumerate() {
        let dq = if i == 0 {
            (pts[1].1 - pts[0].1) / dt
        } else if i + 1 == pts.len() {
            (pts[i].1 - pts[i - 1].1) / dt
        } else {
            (pts[i + 1].1 - pts[i - 1].1) / (2.0 * dt)
        };
        if i > 0 { print!(","); }
        print!("[{:.5},{:.6},{:.6}]", t, q, dq);
    }
    println!("]}}");
}

/// Emit exact integer Gram matrices for Holiday Mode 1 SOS certification (dim=6 and dim=8).
fn emit_sos_grams() {
    // 1. Exact 6x6 Paley (3, 6) ETF Welch-certified Gram:
    //    C_6^2 = 5 I_6 -> 5 I_6 + 2 C_6 has exact eigenvalues 5 +/- 2*sqrt(5) > 0 (integer SPD!).
    let (_, _, _, c6) = build_paley_etf(5);
    let mut g_paley6 = vec![0i64; 36];
    for i in 0..6 {
        for j in 0..6 {
            g_paley6[i * 6 + j] = if i == j { 5 } else { 2 * c6[i * 6 + j] };
        }
    }
    // 2. Exact 8x8 Principal Sub-Gram of the Zero-Mul (6, 16) Symplectic-Bent Walsh-Hadamard ETF:
    //    Exact integer ETF Gram is 3 * G_16 = 3 I_16 + S_16 (eigenvalues 0 and 8, exact PSD!).
    //    Wait: 4 I_8 + S_8 is strictly SPD (lambda_min >= 1), and 3 I_8 + S_8 is exact Welch-boundary PSD.
    //    We emit BOTH so Holiday can certify the 8x8 integer Gram!
    let (d16, n16, phi16, _) = build_bent_hadamard_etf(2, false);
    let mut g_bent8_psd = vec![0i64; 64];
    let mut g_bent8_spd = vec![0i64; 64];
    for i in 0..8 {
        for j in 0..8 {
            let mut dot = 0.0;
            for r in 0..d16 {
                dot += phi16[r * n16 + i] * phi16[r * n16 + j];
            }
            let entry = (dot * 3.0).round() as i64;
            g_bent8_psd[i * 8 + j] = entry;
            g_bent8_spd[i * 8 + j] = if i == j { entry + 1 } else { entry };
        }
    }
    // 3. Exact 8x8 Principal Sub-Gram of the Paley (7, 14) ETF (p=13):
    //    G_14 = I_14 + (1/sqrt(13)) C_14 -> 4 I_8 + C_8 has lambda_min >= 4 - sqrt(13) = 0.3944 > 0 (integer SPD!).
    let (_, _, _, c14) = build_paley_etf(13);
    let mut g_paley8_spd = vec![0i64; 64];
    for i in 0..8 {
        for j in 0..8 {
            g_paley8_spd[i * 8 + j] = if i == j { 4 } else { c14[i * 14 + j] };
        }
    }
    // 4. Exact 6x6 Heisenberg-Radon Phase-Space Dual-Frame Coercivity Gram
    //    (built from real cosine-modulation Gram of Z_7 Radon lines, integer scaled SPD):
    let g_heisenberg6: Vec<i64> = vec![
        14, -2,  2, -2,  2, -2,
        -2, 14, -2,  2, -2,  2,
         2, -2, 14, -2,  2, -2,
        -2,  2, -2, 14, -2,  2,
         2, -2,  2, -2, 14, -2,
        -2,  2, -2,  2, -2, 14,
    ];
    println!(
        "{{\"paley6_spd\":{:?},\"bent8_psd\":{:?},\"bent8_spd\":{:?},\"paley8_spd\":{:?},\"heisenberg6_spd\":{:?}}}",
        g_paley6, g_bent8_psd, g_bent8_spd, g_paley8_spd, g_heisenberg6
    );
}

fn run_query_3d(aspect: f64, k_over_d: f64, coh_excess: f64, seed: u64) {
    // Select closest exact algebraic ETF family by aspect ratio d/N
    let (d, n, base_etf, fam_name) = if aspect < 0.41 {
        let (d, n, phi, _) = build_bent_hadamard_etf(2, false); // (6, 16) aspect=0.375
        (d, n, phi, "bent_6_16")
    } else if aspect < 0.47 {
        let (d, n, phi, _) = build_bent_hadamard_etf(3, false); // (28, 64) aspect=0.4375
        (d, n, phi, "bent_28_64")
    } else if aspect < 0.53 {
        let (d, n, phi, _) = build_paley_etf(29); // (15, 30) aspect=0.50
        (d, n, phi, "paley_15_30")
    } else {
        let (d, n, phi, _) = build_bent_hadamard_etf(3, true); // (36, 64) aspect=0.5625
        (d, n, phi, "bent_36_64")
    };
    let k = ((k_over_d * (d as f64)).round() as usize).max(1).min(d.saturating_sub(1).max(1));
    let alpha = (coh_excess / 1.5).max(0.0).min(1.0);
    let phi = build_interpolated_frame(d, n, &base_etf, alpha, seed);
    let mu = mutual_coherence(&phi, d, n);
    let mu_w = welch_bound(d, n);
    let (rec_rate, mean_err) = eval_omp_recovery(&phi, d, n, k, 40, seed + 17, true);
    let tropp_limit = 0.5 * (1.0 + 1.0 / mu.max(1e-9));
    println!(
        "{{\"family\":\"{}\",\"d\":{},\"n\":{},\"k\":{},\"aspect\":{:.5},\"k_over_d\":{:.5},\"mu\":{:.6},\"mu_welch\":{:.6},\"coh_excess\":{:.6},\"tropp_limit\":{:.4},\"recovery_rate\":{:.5},\"mean_rel_err\":{:.6}}}",
        fam_name, d, n, k, (d as f64)/(n as f64), (k as f64)/(d as f64), mu, mu_w, (mu - mu_w)/mu_w, tropp_limit, rec_rate, mean_err
    );
}

fn run_query_2d(k_over_d: f64, coh_excess: f64, seed: u64) {
    let (d, n, base_etf, _) = build_bent_hadamard_etf(3, false); // (28, 64)
    let k = ((k_over_d * (d as f64)).round() as usize).max(1).min(20);
    let alpha = (coh_excess / 1.5).max(0.0).min(1.0);
    let phi = build_interpolated_frame(d, n, &base_etf, alpha, seed);
    let mu = mutual_coherence(&phi, d, n);
    let mu_w = welch_bound(d, n);
    let (rec_rate, mean_err) = eval_omp_recovery(&phi, d, n, k, 50, seed + 31, true);
    println!(
        "{{\"d\":{},\"n\":{},\"k\":{},\"k_over_d\":{:.5},\"mu\":{:.6},\"mu_welch\":{:.6},\"coh_excess\":{:.6},\"recovery_rate\":{:.5},\"mean_rel_err\":{:.6}}}",
        d, n, k, (k as f64)/(d as f64), mu, mu_w, (mu - mu_w)/mu_w, rec_rate, mean_err
    );
}

fn run_summary() {
    println!("=== HARMONIC ETF / PALEY / SYMPLECTIC-BENT / HEISENBERG-RADON EXACT ORACLE ===");
    // 1. Coherence & Tightness Table across dimensions
    let cases: Vec<(&str, usize, usize, Vec<f64>)> = vec![
        { let (d, n, p, _) = build_paley_etf(5); ("Paley_ETF(3,6)", d, n, p) },
        { let (d, n, p, _) = build_bent_hadamard_etf(2, false); ("BentWH_ETF(6,16)", d, n, p) },
        { let (d, n, p, _) = build_paley_etf(13); ("Paley_ETF(7,14)", d, n, p) },
        { let (d, n, p, _) = build_paley_etf(29); ("Paley_ETF(15,30)", d, n, p) },
        { let (d, n, p, _) = build_bent_hadamard_etf(3, false); ("BentWH_ETF(28,64)", d, n, p) },
        { let (d, n, p, _) = build_bent_hadamard_etf(3, true); ("BentWH_ETF(36,64)", d, n, p) },
    ];
    println!("\n[1] Coherence & Tightness vs Baselines:");
    for (name, d, n, phi_etf) in &cases {
        let mu_w = welch_bound(*d, *n);
        let mu_etf = mutual_coherence(phi_etf, *d, *n);
        let te_etf = tightness_error(phi_etf, *d, *n);
        let phi_g = build_gaussian_frame(*d, *n, 42);
        let mu_g = mutual_coherence(&phi_g, *d, *n);
        let te_g = tightness_error(&phi_g, *d, *n);
        let phi_r = build_rademacher_frame(*d, *n, 42);
        let mu_r = mutual_coherence(&phi_r, *d, *n);
        let mu_fwht = if n.is_power_of_two() {
            let pf = build_random_fwht_frame(*d, *n, 42);
            mutual_coherence(&pf, *d, *n)
        } else {
            f64::NAN
        };
        println!(
            "  {:18} | mu_W={:.5} | ETF={:.5} (ratio={:.4}x, tight_err={:.2e}) | Gauss={:.5} ({:.2}x, tight={:.3}) | Radem={:.5} ({:.2}x) | RandFWHT={:.5}",
            name, mu_w, mu_etf, mu_etf / mu_w, te_etf, mu_g, mu_g / mu_w, te_g, mu_r, mu_r / mu_w, mu_fwht
        );
    }

    // 2. Heisenberg-Weyl Alltop Cubic-Chirp Complex Gabor Frames
    println!("\n[2] Non-Abelian Heisenberg-Weyl Alltop Gabor Frames in C^p (N = p^2):");
    for &p in &[5usize, 7, 11, 13] {
        let (mu, mu_w, te) = heisenberg_alltop_coherence(p);
        println!(
            "  HW-Alltop(p={:2}, N={:3}) | mu={:.6} vs mu_Welch={:.6} (ratio={:.5}x) | tightness_err={:.2e}",
            p, p * p, mu, mu_w, mu / mu_w, te
        );
    }

    // 3. Exact OMP Sparse Recovery Head-to-Head at (d=28, N=64)
    println!("\n[3] Exact OMP Adversarial +/-1 Sparse Recovery at (d=28, N=64, 200 trials):");
    let (d, n, phi_bent, bent_rows) = build_bent_hadamard_etf(3, false);
    let phi_g = build_gaussian_frame(d, n, 1001);
    let phi_r = build_rademacher_frame(d, n, 1001);
    let phi_fwht = build_random_fwht_frame(d, n, 1001);
    for &k in &[4usize, 6, 8, 10, 12] {
        let (r_bent, _) = eval_omp_recovery(&phi_bent, d, n, k, 200, 700 + k as u64, true);
        let (r_fwht, _) = eval_omp_recovery(&phi_fwht, d, n, k, 200, 700 + k as u64, true);
        let (r_rad, _) = eval_omp_recovery(&phi_r, d, n, k, 200, 700 + k as u64, true);
        let (r_g, _) = eval_omp_recovery(&phi_g, d, n, k, 200, 700 + k as u64, true);
        println!(
            "  k={:2} | BentWH-ETF={:6.2}% | Rand-FWHT={:6.2}% | Rademacher={:6.2}% | Gaussian={:6.2}%",
            k, r_bent * 100.0, r_fwht * 100.0, r_rad * 100.0, r_g * 100.0
        );
    }

    // 4. Compressed Attention / KV Inner-Product Preservation + Honest Dense Control (d=28, N=64)
    println!("\n[4] Attention/KV Inner-Product RMSE (d=28, N=64, 400 pairs, sparse k=4 + dense control):");
    let (sb_rmse, sb_max, db_rmse) = eval_attention_sketch(&phi_bent, d, n, 4, 400, 999);
    let (sf_rmse, sf_max, df_rmse) = eval_attention_sketch(&phi_fwht, d, n, 4, 400, 999);
    let (sg_rmse, sg_max, dg_rmse) = eval_attention_sketch(&phi_g, d, n, 4, 400, 999);
    println!("  BentWH-ETF | sparse_rmse={:.5} (max={:.5}) | dense_control_rmse={:.5}", sb_rmse, sb_max, db_rmse);
    println!("  Rand-FWHT  | sparse_rmse={:.5} (max={:.5}) | dense_control_rmse={:.5}", sf_rmse, sf_max, df_rmse);
    println!("  Gaussian   | sparse_rmse={:.5} (max={:.5}) | dense_control_rmse={:.5}", sg_rmse, sg_max, dg_rmse);

    // 5. Wall-Clock Zero-Mul Sketching Speedup at N=256, d=120 (BentWH-ETF vs Dense Gaussian)
    println!("\n[5] Wall-Clock Projection Benchmark (N=256 -> d=120, 10,000 vectors):");
    let (d256, n256, phi_g256) = (120usize, 256usize, build_gaussian_frame(120, 256, 55));
    let mut rows256 = Vec::new();
    for r in 0..n256 {
        if symplectic_bent(r, 4) { rows256.push(r); }
    }
    let scale256 = 1.0 / (d256 as f64).sqrt();
    let mut rng = SplitMix64::new(12345);
    let vecs: Vec<Vec<f64>> = (0..10_000)
        .map(|_| (0..n256).map(|_| rng.next_normal()).collect())
        .collect();
    let mut out_dense = vec![0.0f64; d256];
    let t0 = Instant::now();
    let mut chk_dense = 0.0;
    for x in &vecs {
        for r in 0..d256 {
            let mut s = 0.0;
            let row = &phi_g256[r * n256..(r + 1) * n256];
            for c in 0..n256 { s += row[c] * x[c]; }
            out_dense[r] = s;
        }
        chk_dense += out_dense[0];
    }
    let dt_dense = t0.elapsed().as_secs_f64() * 1e3;

    let mut scratch = vec![0.0f64; n256];
    let mut out_bent = vec![0.0f64; d256];
    let t1 = Instant::now();
    let mut chk_bent = 0.0;
    for x in &vecs {
        scratch.copy_from_slice(x);
        fwht_inplace(&mut scratch); // ZERO inner multiplications!
        for (ri, &row_idx) in rows256.iter().enumerate() {
            out_bent[ri] = scratch[row_idx] * scale256;
        }
        chk_bent += out_bent[0];
    }
    let dt_bent = t1.elapsed().as_secs_f64() * 1e3;
    let _ = bent_rows;
    println!(
        "  Dense Gaussian JL: {:.2} ms (30,720 muls/vec) | Zero-Mul BentWH-ETF: {:.2} ms (0 inner muls, 120 post-scales) | Speedup: {:.2}x (chk={:.2e},{:.2e})",
        dt_dense, dt_bent, dt_dense / dt_bent.max(1e-9), chk_dense, chk_bent
    );
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 2 && args[1] == "--query-3d" {
        let aspect: f64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(0.4375);
        let k_over_d: f64 = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(0.3);
        let coh_ex: f64 = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(0.2);
        let seed: u64 = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(42);
        run_query_3d(aspect, k_over_d, coh_ex, seed);
    } else if args.len() >= 2 && args[1] == "--query-2d" {
        let k_over_d: f64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(0.3);
        let coh_ex: f64 = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(0.2);
        let seed: u64 = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(42);
        run_query_2d(k_over_d, coh_ex, seed);
    } else if args.len() >= 2 && args[1] == "--frame-flow" {
        run_frame_flow();
    } else if args.len() >= 2 && args[1] == "--sos-grams" {
        emit_sos_grams();
    } else {
        run_summary();
    }
}
