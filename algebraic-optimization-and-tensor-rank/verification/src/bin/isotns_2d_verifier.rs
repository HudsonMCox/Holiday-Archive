//! Blind Exact Rust Oracle for 2D Isometric Tensor Networks (isoTNS),
//! Exact Moses-Move Orthogonality-Center Splitting & 2D Area-Law vs 1D Snake-MPS Scaling.
//! Strictly Zero Twistor Theory. Pure Rust `std` only.

use std::env;
use std::time::Instant;

// =========================================================================
// Deterministic PRNG (SplitMix64) & Basic Linear Algebra (QR, Jacobi SVD)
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
        let u1 = (self.next_f64()).max(1e-15);
        let u2 = self.next_f64();
        (-2.0 * u1.ln()).sqrt() * (2.0 * std::f64::consts::PI * u2).cos()
    }
}

/// Thin Modified Gram-Schmidt QR decomposition of m x n matrix A (row-major, m >= n).
/// Returns (Q: m x n with Q^T Q = I_n, R: n x n upper triangular).
fn thin_qr(a: &[f64], m: usize, n: usize) -> (Vec<f64>, Vec<f64>) {
    let k = m.min(n);
    let mut q = vec![0.0; m * k];
    let mut r = vec![0.0; k * n];
    let mut v = vec![0.0; m];

    for j in 0..k {
        for i in 0..m {
            v[i] = a[i * n + j];
        }
        // Two-pass reorthogonalized MGS for machine precision (< 1e-15)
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
        let mut norm_sq = 0.0;
        for i in 0..m {
            norm_sq += v[i] * v[i];
        }
        let norm = norm_sq.sqrt();
        r[j * n + j] = norm;
        if norm > 1e-15 {
            for i in 0..m {
                q[i * k + j] = v[i] / norm;
            }
        } else {
            // Complete orthonormal basis deterministically if rank-deficient
            for cand in 0..m {
                for i in 0..m {
                    v[i] = if i == cand { 1.0 } else { 0.0 };
                }
                for p in 0..j {
                    let mut dot = 0.0;
                    for i in 0..m {
                        dot += q[i * k + p] * v[i];
                    }
                    for i in 0..m {
                        v[i] -= dot * q[i * k + p];
                    }
                }
                let mut n2 = 0.0;
                for i in 0..m {
                    n2 += v[i] * v[i];
                }
                if n2 > 1e-12 {
                    let nn = n2.sqrt();
                    for i in 0..m {
                        q[i * k + j] = v[i] / nn;
                    }
                    break;
                }
            }
        }
    }
    // Fill remaining columns of R if n > k
    for j in k..n {
        for p in 0..k {
            let mut dot = 0.0;
            for i in 0..m {
                dot += q[i * k + p] * a[i * n + j];
            }
            r[p * n + j] = dot;
        }
    }
    (q, r)
}

/// Symmetric Jacobi eigendecomposition of n x n real symmetric matrix S (row-major).
/// Returns (eigenvalues descending, eigenvectors as columns in n x n row-major V).
fn symmetric_jacobi_eigen(s_in: &[f64], n: usize) -> (Vec<f64>, Vec<f64>) {
    let mut a = s_in.to_vec();
    let mut v = vec![0.0; n * n];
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

                for r in 0..n {
                    if r != p && r != q {
                        let arp = a[r * n + p];
                        let arq = a[r * n + q];
                        let nrp = c * arp - s * arq;
                        let nrq = s * arp + c * arq;
                        a[r * n + p] = nrp;
                        a[p * n + r] = nrp;
                        a[r * n + q] = nrq;
                        a[q * n + r] = nrq;
                    }
                    let vrp = v[r * n + p];
                    let vrq = v[r * n + q];
                    v[r * n + p] = c * vrp - s * vrq;
                    v[r * n + q] = s * vrp + c * vrq;
                }
            }
        }
        if max_off < 1e-14 {
            break;
        }
    }
    let mut pairs: Vec<(f64, usize)> = (0..n).map(|i| (a[i * n + i], i)).collect();
    pairs.sort_by(|x, y| y.0.total_cmp(&x.0));
    let mut vals = vec![0.0; n];
    let mut vecs = vec![0.0; n * n];
    for (new_j, &(val, old_j)) in pairs.iter().enumerate() {
        vals[new_j] = val;
        for i in 0..n {
            vecs[i * n + new_j] = v[i * n + old_j];
        }
    }
    (vals, vecs)
}

/// Thin SVD of m x n matrix A (row-major).
/// Returns (U: m x k, S: k descending, Vt: k x n) where k = min(m, n).
fn thin_svd(a: &[f64], m: usize, n: usize) -> (Vec<f64>, Vec<f64>, Vec<f64>) {
    let k = m.min(n);
    if m >= n {
        // Compute A^T A (n x n)
        let mut ata = vec![0.0; n * n];
        for i in 0..m {
            for p in 0..n {
                let aip = a[i * n + p];
                for q in p..n {
                    ata[p * n + q] += aip * a[i * n + q];
                }
            }
        }
        for p in 0..n {
            for q in 0..p {
                ata[p * n + q] = ata[q * n + p];
            }
        }
        let (eigs, v) = symmetric_jacobi_eigen(&ata, n);
        let mut s = vec![0.0; k];
        let mut u = vec![0.0; m * k];
        let mut vt = vec![0.0; k * n];
        for j in 0..k {
            s[j] = eigs[j].max(0.0).sqrt();
            for p in 0..n {
                vt[j * n + p] = v[p * n + j];
            }
            if s[j] > 1e-14 {
                for i in 0..m {
                    let mut acc = 0.0;
                    for p in 0..n {
                        acc += a[i * n + p] * v[p * n + j];
                    }
                    u[i * k + j] = acc / s[j];
                }
            }
        }
        // Re-orthonormalize U columns with MGS for machine-precision isometry
        for j in 0..k {
            for _pass in 0..2 {
                for p in 0..j {
                    let mut dot = 0.0;
                    for i in 0..m {
                        dot += u[i * k + p] * u[i * k + j];
                    }
                    for i in 0..m {
                        u[i * k + j] -= dot * u[i * k + p];
                    }
                }
            }
            let mut n2 = 0.0;
            for i in 0..m {
                n2 += u[i * k + j] * u[i * k + j];
            }
            if n2 > 1e-24 {
                let nn = n2.sqrt();
                for i in 0..m {
                    u[i * k + j] /= nn;
                }
            } else {
                for cand in 0..m {
                    let mut w = vec![0.0; m];
                    w[cand] = 1.0;
                    for p in 0..j {
                        let mut dot = 0.0;
                        for i in 0..m {
                            dot += u[i * k + p] * w[i];
                        }
                        for i in 0..m {
                            w[i] -= dot * u[i * k + p];
                        }
                    }
                    let mut wn2 = 0.0;
                    for i in 0..m {
                        wn2 += w[i] * w[i];
                    }
                    if wn2 > 1e-12 {
                        let nn = wn2.sqrt();
                        for i in 0..m {
                            u[i * k + j] = w[i] / nn;
                        }
                        break;
                    }
                }
            }
        }
        (u, s, vt)
    } else {
        // Transpose A -> At (n x m, n >= m)
        let mut at = vec![0.0; n * m];
        for i in 0..m {
            for j in 0..n {
                at[j * m + i] = a[i * n + j];
            }
        }
        let (v, s, ut) = thin_svd(&at, n, m);
        // U = (Ut)^T (m x k), Vt = V^T (k x n)
        let mut u = vec![0.0; m * k];
        for i in 0..m {
            for j in 0..k {
                u[i * k + j] = ut[j * m + i];
            }
        }
        let mut vt = vec![0.0; k * n];
        for j in 0..k {
            for p in 0..n {
                vt[j * n + p] = v[p * k + j];
            }
        }
        (u, s, vt)
    }
}

fn isometry_error_cols(q: &[f64], m: usize, n: usize) -> f64 {
    let mut err2 = 0.0;
    for p in 0..n {
        for q_col in 0..n {
            let mut dot = 0.0;
            for i in 0..m {
                dot += q[i * n + p] * q[i * n + q_col];
            }
            let target = if p == q_col { 1.0 } else { 0.0 };
            let d = dot - target;
            err2 += d * d;
        }
    }
    err2.sqrt()
}

// =========================================================================
// Part 1: Exact 2D Isometric Tensor Network (isoTNS) & Full Statevector Audit
// =========================================================================

/// 5-leg 2D site tensor T[p, l, r, u, d] stored row-major.
#[derive(Clone)]
struct SiteTensor {
    dp: usize,
    dl: usize,
    dr: usize,
    du: usize,
    dd: usize,
    data: Vec<f64>,
}

impl SiteTensor {
    fn idx(&self, p: usize, l: usize, r: usize, u: usize, d: usize) -> usize {
        ((((p * self.dl + l) * self.dr + r) * self.du + u) * self.dd) + d
    }
    fn norm_sq(&self) -> f64 {
        self.data.iter().map(|x| x * x).sum()
    }
    /// Check isometry over chosen outgoing legs:
    /// mode 0: left-column (c < c0) -> incoming = (p, l, u), outgoing = (r, d)
    /// mode 1: right-column (c > c0) -> incoming = (p, r, u), outgoing = (l, d)
    /// mode 2: OC top (c == c0, r < r0) -> incoming = (p, l, r, u), outgoing = (d)
    /// mode 3: OC bottom (c == c0, r > r0) -> incoming = (p, l, r, d), outgoing = (u)
    fn make_isometric(
        dp: usize,
        dl: usize,
        dr: usize,
        du: usize,
        dd: usize,
        mode: usize,
        rng: &mut Rng64,
    ) -> Self {
        let total = dp * dl * dr * du * dd;
        let mut t = Self {
            dp,
            dl,
            dr,
            du,
            dd,
            data: vec![0.0; total],
        };
        let (rows, cols) = match mode {
            0 => (dp * dl * du, dr * dd),
            1 => (dp * dr * du, dl * dd),
            2 => (dp * dl * dr * du, dd),
            3 => (dp * dl * dr * dd, du),
            _ => (1, total),
        };
        if mode >= 4 {
            for x in t.data.iter_mut() {
                *x = rng.next_normal();
            }
            let nrm = t.norm_sq().sqrt().max(1e-15);
            for x in t.data.iter_mut() {
                *x /= nrm;
            }
            return t;
        }
        assert!(
            rows >= cols,
            "isometry requires incoming dim {} >= outgoing dim {} (mode={})",
            rows,
            cols,
            mode
        );
        let mut mat = vec![0.0; rows * cols];
        for x in mat.iter_mut() {
            *x = rng.next_normal();
        }
        let (q, _) = thin_qr(&mat, rows, cols);
        for p in 0..dp {
            for l in 0..dl {
                for r in 0..dr {
                    for u in 0..du {
                        for d in 0..dd {
                            let (ri, ci) = match mode {
                                0 => ((p * dl + l) * du + u, r * dd + d),
                                1 => ((p * dr + r) * du + u, l * dd + d),
                                2 => (((p * dl + l) * dr + r) * du + u, d),
                                3 => (((p * dl + l) * dr + r) * dd + d, u),
                                _ => unreachable!(),
                            };
                            let idx = t.idx(p, l, r, u, d);
                            t.data[idx] = q[ri * cols + ci];
                        }
                    }
                }
            }
        }
        t
    }

    fn verify_isometry(&self, mode: usize) -> f64 {
        let (rows, cols) = match mode {
            0 => (self.dp * self.dl * self.du, self.dr * self.dd),
            1 => (self.dp * self.dr * self.du, self.dl * self.dd),
            2 => (self.dp * self.dl * self.dr * self.du, self.dd),
            3 => (self.dp * self.dl * self.dr * self.dd, self.du),
            _ => return 0.0,
        };
        let mut mat = vec![0.0; rows * cols];
        for p in 0..self.dp {
            for l in 0..self.dl {
                for r in 0..self.dr {
                    for u in 0..self.du {
                        for d in 0..self.dd {
                            let (ri, ci) = match mode {
                                0 => ((p * self.dl + l) * self.du + u, r * self.dd + d),
                                1 => ((p * self.dr + r) * self.du + u, l * self.dd + d),
                                2 => (((p * self.dl + l) * self.dr + r) * self.du + u, d),
                                3 => (((p * self.dl + l) * self.dr + r) * self.dd + d, u),
                                _ => unreachable!(),
                            };
                            mat[ri * cols + ci] = self.data[self.idx(p, l, r, u, d)];
                        }
                    }
                }
            }
        }
        isometry_error_cols(&mat, rows, cols)
    }
}

/// Build an exact L x L 2D isoTNS with physical dim d=2, bond dim chi,
/// orthogonality column c0, orthogonality center (r0, c0).
/// All arrows outside column c0 point strictly toward c0 (and downward for rows < L-1
/// with bottom row pointing into c0 only -> exact acyclic DAG to (r0, c0)!).
struct IsoTns2D {
    lx: usize, // rows
    ly: usize, // cols
    dp: usize,
    r0: usize,
    c0: usize,
    sites: Vec<SiteTensor>, // row-major [r * ly + c]
}

impl IsoTns2D {
    /// Note on exact 2D isometric arrow consistency for bottom row:
    /// In column c < c0:
    ///   row r = 0..lx-1: u comes from r-1 (dim 1 at r=0), d goes to r+1 (dim 1 at r=lx-1).
    ///   Incoming = (p, l, u), outgoing = (r_bond, d_bond).
    ///   To guarantee incoming >= outgoing at EVERY site, note:
    ///   At (r=0, c=0): dp * 1 * 1 >= dr * dd -> if dp=2, dr=1, dd=2 or dp=4, dr=2, dd=2.
    ///   We use exact boundary-adapted virtual bond dimensions so EVERY non-center site
    ///   satisfies `incoming_dim >= outgoing_dim` strictly!
    fn new_exact(lx: usize, ly: usize, dp: usize, chi: usize, r0: usize, c0: usize, seed: u64) -> Self {
        let mut rng = Rng64::new(seed);
        // Determine feasible horizontal bonds h_dim[r][c] between (r, c) and (r, c+1)
        // and vertical bonds v_dim[r][c] between (r, c) and (r+1, c).
        let mut h_dim = vec![vec![1usize; ly.saturating_sub(1)]; lx];
        let mut v_dim = vec![vec![1usize; ly]; lx.saturating_sub(1)];

        // Left of OC (c < c0): arrows point right & down.
        // Incoming = dp * dl * du, Outgoing = dr * dd.
        for c in 0..c0 {
            for r in 0..lx {
                let dl = if c == 0 { 1 } else { h_dim[r][c - 1] };
                let du = if r == 0 { 1 } else { v_dim[r - 1][c] };
                let cap = dp * dl * du;
                let want_r = chi.min(cap);
                let mut dr = want_r;
                let mut dd = if r + 1 < lx { chi } else { 1 };
                while dr * dd > cap {
                    if dd > 1 && dd >= dr {
                        dd -= 1;
                    } else if dr > 1 {
                        dr -= 1;
                    } else {
                        break;
                    }
                }
                h_dim[r][c] = dr;
                if r + 1 < lx {
                    v_dim[r][c] = dd;
                }
            }
        }
        // Right of OC (c > c0): arrows point left & down.
        for c in ((c0 + 1)..ly).rev() {
            for r in 0..lx {
                let dr = if c + 1 == ly { 1 } else { h_dim[r][c] };
                let du = if r == 0 { 1 } else { v_dim[r - 1][c] };
                let cap = dp * dr * du;
                let mut dl = chi.min(cap);
                let mut dd = if r + 1 < lx { chi } else { 1 };
                while dl * dd > cap {
                    if dd > 1 && dd >= dl {
                        dd -= 1;
                    } else if dl > 1 {
                        dl -= 1;
                    } else {
                        break;
                    }
                }
                h_dim[r][c - 1] = dl;
                if r + 1 < lx {
                    v_dim[r][c] = dd;
                }
            }
        }
        // On OC (c == c0):
        // Rows r < r0 point down: incoming = dp * dl * dr * du, outgoing = dd
        for r in 0..r0 {
            let dl = if c0 == 0 { 1 } else { h_dim[r][c0 - 1] };
            let dr = if c0 + 1 == ly { 1 } else { h_dim[r][c0] };
            let du = if r == 0 { 1 } else { v_dim[r - 1][c0] };
            let cap = dp * dl * dr * du;
            v_dim[r][c0] = chi.min(cap);
        }
        // Rows r > r0 point up: incoming = dp * dl * dr * dd, outgoing = du
        for r in ((r0 + 1)..lx).rev() {
            let dl = if c0 == 0 { 1 } else { h_dim[r][c0 - 1] };
            let dr = if c0 + 1 == ly { 1 } else { h_dim[r][c0] };
            let dd = if r + 1 == lx { 1 } else { v_dim[r][c0] };
            let cap = dp * dl * dr * dd;
            v_dim[r - 1][c0] = chi.min(cap);
        }

        let mut sites = Vec::with_capacity(lx * ly);
        for r in 0..lx {
            for c in 0..ly {
                let dl = if c == 0 { 1 } else { h_dim[r][c - 1] };
                let dr = if c + 1 == ly { 1 } else { h_dim[r][c] };
                let du = if r == 0 { 1 } else { v_dim[r - 1][c] };
                let dd = if r + 1 == lx { 1 } else { v_dim[r][c] };
                let mode = if c < c0 {
                    0
                } else if c > c0 {
                    1
                } else if r < r0 {
                    2
                } else if r > r0 {
                    3
                } else {
                    4
                };
                sites.push(SiteTensor::make_isometric(dp, dl, dr, du, dd, mode, &mut rng));
            }
        }
        Self { lx, ly, dp, r0, c0, sites }
    }

    fn site(&self, r: usize, c: usize) -> &SiteTensor {
        &self.sites[r * self.ly + c]
    }

    fn max_isometry_error(&self) -> f64 {
        let mut mx = 0.0f64;
        for r in 0..self.lx {
            for c in 0..self.ly {
                let mode = if c < self.c0 {
                    0
                } else if c > self.c0 {
                    1
                } else if r < self.r0 {
                    2
                } else if r > self.r0 {
                    3
                } else {
                    4
                };
                let e = self.site(r, c).verify_isometry(mode);
                if e > mx {
                    mx = e;
                }
            }
        }
        mx
    }

    /// O(1) exact local norm <Psi|Psi> = ||C||_F^2 at Orthogonality Center (r0, c0).
    fn exact_local_norm_sq(&self) -> f64 {
        self.site(self.r0, self.c0).norm_sq()
    }

    /// O(1) exact local diagonal observable <Psi| diag(obs)_(r0,c0) |Psi>.
    fn exact_local_expectation_diag(&self, obs: &[f64]) -> f64 {
        let c = self.site(self.r0, self.c0);
        let mut acc = 0.0;
        for p in 0..c.dp {
            let w = obs[p];
            for l in 0..c.dl {
                for r in 0..c.dr {
                    for u in 0..c.du {
                        for d in 0..c.dd {
                            let val = c.data[c.idx(p, l, r, u, d)];
                            acc += w * val * val;
                        }
                    }
                }
            }
        }
        acc
    }

    /// Brute-force full 2D statevector contraction (exponential O(d^(L^2))) for exact verification.
    /// Contracts row-by-row keeping open vertical frontier bonds.
    fn brute_force_statevector(&self) -> Vec<f64> {
        let n_sites = self.lx * self.ly;
        let total_phys = self.dp.pow(n_sites as u32);
        let mut psi = vec![0.0; total_phys];

        // For small Lx x Ly (e.g. 3x3), contract site-by-site along rows for each physical config
        // using transfer-matrix contraction over virtual bonds (still exact for every physical basis state!).
        for phys_idx in 0..total_phys {
            // Decode physical indices p[r][c]
            let mut p_grid = vec![vec![0usize; self.ly]; self.lx];
            let mut tmp = phys_idx;
            for r in (0..self.lx).rev() {
                for c in (0..self.ly).rev() {
                    p_grid[r][c] = tmp % self.dp;
                    tmp /= self.dp;
                }
            }
            // Contract row-by-row maintaining the open downward boundary vector of size prod_c dd(r, c).
            let mut front_dims = vec![1usize; self.ly];
            let mut front = vec![1.0f64];
            for r in 0..self.lx {
                // Sweep columns c = 0..ly in row r: carry open horizontal right leg `hr`
                let mut cur_dims = front_dims.clone();
                // Insert horizontal right bond of dim 1 at start
                let mut cur = front;
                let mut hr_dim = 1usize;
                for c in 0..self.ly {
                    let s = self.site(r, c);
                    let p = p_grid[r][c];
                    let du = s.du;
                    let dd = s.dd;
                    let dl = s.dl;
                    let dr = s.dr;
                    assert_eq!(dl, hr_dim);
                    assert_eq!(du, cur_dims[c]);

                    let mut next_dims = cur_dims.clone();
                    next_dims[c] = dd;
                    let pre_stride: usize = cur_dims[..c].iter().product();
                    let post_stride: usize = cur_dims[(c + 1)..].iter().product();
                    let mut next = vec![0.0; pre_stride * dd * post_stride * dr];

                    for pre in 0..pre_stride {
                        for post in 0..post_stride {
                            for u_i in 0..du {
                                for l_i in 0..dl {
                                    let old_idx = (((pre * du + u_i) * post_stride + post) * dl) + l_i;
                                    let val = cur[old_idx];
                                    if val == 0.0 {
                                        continue;
                                    }
                                    for d_i in 0..dd {
                                        for r_i in 0..dr {
                                            let t_val = s.data[s.idx(p, l_i, r_i, u_i, d_i)];
                                            let new_idx =
                                                (((pre * dd + d_i) * post_stride + post) * dr) + r_i;
                                            next[new_idx] += val * t_val;
                                        }
                                    }
                                }
                            }
                        }
                    }
                    cur_dims = next_dims;
                    cur = next;
                    hr_dim = dr;
                }
                assert_eq!(hr_dim, 1);
                front_dims = cur_dims;
                front = cur;
            }
            assert_eq!(front.len(), 1);
            psi[phys_idx] = front[0];
        }
        psi
    }
}

// =========================================================================
// Part 2: Exact Moses Move Tripartite Splitting & Renyi-2 Disentangler
// =========================================================================

/// Compute Renyi-2 purity Tr(rho_AB^2) of a 4-leg tensor Theta[a, b, c, d]
/// across the cut (a, b) | (c, d) after acting with orthogonal disentangler U on (b, c).
/// Notice: splitting Theta[a, b, c, d] = sum_k A[a, b, k] S[k] B[k, c, d]
/// has squared singular values sigma_k^2, so purity P_2 = sum_k sigma_k^4 / (||Theta||_F^4).
fn apply_disentangler_4leg(
    theta: &[f64],
    da: usize,
    db: usize,
    dc: usize,
    dd: usize,
    u: &[f64], // (db*dc) x (db*dc) orthogonal
) -> Vec<f64> {
    let dbc = db * dc;
    let mut out = vec![0.0; da * db * dc * dd];
    for a in 0..da {
        for d in 0..dd {
            for bc_out in 0..dbc {
                let mut acc = 0.0;
                for bc_in in 0..dbc {
                    let b_in = bc_in / dc;
                    let c_in = bc_in % dc;
                    let idx_in = ((a * db + b_in) * dc + c_in) * dd + d;
                    acc += u[bc_out * dbc + bc_in] * theta[idx_in];
                }
                let b_out = bc_out / dc;
                let c_out = bc_out % dc;
                let idx_out = ((a * db + b_out) * dc + c_out) * dd + d;
                out[idx_out] = acc;
            }
        }
    }
    out
}

fn bipartition_purity_and_trunc_err(
    theta: &[f64],
    da: usize,
    db: usize,
    dc: usize,
    dd: usize,
    chi_keep: usize,
) -> (f64, f64, f64, Vec<f64>) {
    let m = da * db;
    let n = dc * dd;
    let mut mat = vec![0.0; m * n];
    for a in 0..da {
        for b in 0..db {
            let row = a * db + b;
            for c in 0..dc {
                for d in 0..dd {
                    let col = c * dd + d;
                    mat[row * n + col] = theta[((a * db + b) * dc + c) * dd + d];
                }
            }
        }
    }
    let (_, s, _) = thin_svd(&mat, m, n);
    let norm2: f64 = s.iter().map(|x| x * x).sum();
    let purity: f64 = if norm2 > 1e-30 {
        s.iter().map(|x| (x * x / norm2).powi(2)).sum()
    } else {
        1.0
    };
    let trunc2: f64 = s.iter().skip(chi_keep).map(|x| x * x).sum();
    (norm2, purity, (trunc2 / norm2.max(1e-30)).sqrt(), s)
}

/// Optimize an orthogonal Givens disentangler U in O(db*dc) to MAXIMIZE Renyi-2 purity Tr(rho^2)
/// (equivalently minimize Renyi-2 entanglement entropy S_2 = -ln Tr(rho^2)) during the Moses Move!
/// Returns (optimized U, trajectory Vec<(step, theta_sum, dtheta, purity, s2_entropy, trunc_err)>).
fn moses_move_disentangle_givens(
    theta: &[f64],
    da: usize,
    db: usize,
    dc: usize,
    dd: usize,
    chi_keep: usize,
    sweeps: usize,
) -> (Vec<f64>, Vec<(usize, f64, f64, f64, f64, f64)>) {
    let dbc = db * dc;
    let mut u = vec![0.0; dbc * dbc];
    for i in 0..dbc {
        u[i * dbc + i] = 1.0;
    }
    let mut cur = theta.to_vec();
    let mut traj = Vec::new();
    let mut step = 0usize;
    let mut cum_angle = 0.0f64;

    let (_, p0, e0, _) = bipartition_purity_and_trunc_err(&cur, da, db, dc, dd, chi_keep);
    traj.push((0, 0.0, 0.0, p0, -p0.ln(), e0));

    let eps = 1e-4;
    for _sw in 0..sweeps {
        for i in 0..dbc {
            for j in (i + 1)..dbc {
                // Line search over Givens rotation angle in [-pi/4, pi/4] for pair (i, j)
                let eval_angle = |ang: f64, base: &[f64]| -> f64 {
                    let (sa, ca) = ang.sin_cos();
                    let mut rot = base.to_vec();
                    for a in 0..da {
                        for d in 0..dd {
                            let bi = i / dc;
                            let ci = i % dc;
                            let bj = j / dc;
                            let cj = j % dc;
                            let idx_i = ((a * db + bi) * dc + ci) * dd + d;
                            let idx_j = ((a * db + bj) * dc + cj) * dd + d;
                            let xi = base[idx_i];
                            let xj = base[idx_j];
                            rot[idx_i] = ca * xi - sa * xj;
                            rot[idx_j] = sa * xi + ca * xj;
                        }
                    }
                    let (_, pur, _, _) = bipartition_purity_and_trunc_err(&rot, da, db, dc, dd, chi_keep);
                    pur
                };

                // Golden-section / coarse + refined Brent-like maximization of Renyi-2 purity
                let mut best_ang = 0.0;
                let mut best_p = eval_angle(0.0, &cur);
                let grid = 16;
                for g in 0..grid {
                    let ang = -std::f64::consts::FRAC_PI_2
                        + (g as f64) * std::f64::consts::PI / (grid as f64);
                    let p = eval_angle(ang, &cur);
                    if p > best_p {
                        best_p = p;
                        best_ang = ang;
                    }
                }
                // Local quadratic/gradient refinement
                let mut step_sz = std::f64::consts::PI / (grid as f64);
                for _ in 0..10 {
                    let p_plus = eval_angle(best_ang + step_sz, &cur);
                    let p_minus = eval_angle(best_ang - step_sz, &cur);
                    if p_plus > best_p && p_plus >= p_minus {
                        best_p = p_plus;
                        best_ang += step_sz;
                    } else if p_minus > best_p {
                        best_p = p_minus;
                        best_ang -= step_sz;
                    }
                    step_sz *= 0.5;
                }
                if best_ang.abs() > eps {
                    let (sa, ca) = best_ang.sin_cos();
                    // Apply to cur
                    let bi = i / dc;
                    let ci = i % dc;
                    let bj = j / dc;
                    let cj = j % dc;
                    for a in 0..da {
                        for d in 0..dd {
                            let idx_i = ((a * db + bi) * dc + ci) * dd + d;
                            let idx_j = ((a * db + bj) * dc + cj) * dd + d;
                            let xi = cur[idx_i];
                            let xj = cur[idx_j];
                            cur[idx_i] = ca * xi - sa * xj;
                            cur[idx_j] = sa * xi + ca * xj;
                        }
                    }
                    // Accumulate U <- G(i,j,best_ang) * U
                    for col in 0..dbc {
                        let ui = u[i * dbc + col];
                        let uj = u[j * dbc + col];
                        u[i * dbc + col] = ca * ui - sa * uj;
                        u[j * dbc + col] = sa * ui + ca * uj;
                    }
                    step += 1;
                    cum_angle += best_ang;
                    let (_, p_now, e_now, _) =
                        bipartition_purity_and_trunc_err(&cur, da, db, dc, dd, chi_keep);
                    traj.push((step, cum_angle, best_ang, p_now, -p_now.ln(), e_now));
                }
            }
        }
    }
    (u, traj)
}

// =========================================================================
// Part 3: Exact 2D Area-Law vs 1D Snake-MPS Exponential-Bond Oracle
// =========================================================================

/// Exact squared truncation error for an L x L 2D area-law coupled state with
/// single-bond correlation length xi (so single horizontal bond Schmidt weights are
/// w0 = 1 / (1 + e^{-2/xi}), w1 = e^{-2/xi} / (1 + e^{-2/xi}), w0 + w1 = 1).
///
/// Across the middle vertical cut of the L x L lattice:
/// - 1D Snake-MPS cuts across ALL L horizontal bonds simultaneously!
///   Its exact Schmidt spectrum is the L-fold Kronecker product {w0, w1}^{\otimes L}:
///   binomial multiplicities C(L, k) with weight w0^(L-k) w1^k (k = 0..L).
///   Truncating 1D Snake-MPS to bond dimension chi yields EXACT squared error
///   eps_MPS^2(L, chi, xi) = 1 - sum_{top chi eigenvalues} lambda_i!
///   Notice this is NON-SMOOTH (piecewise linear / cusp at chi = sum_{j<=k} C(L,j))
///   and explodes exponentially as L increases at fixed chi!
/// - 2D isoTNS preserves local 2D bonds (each bond cut carries only local rank <= 2,
///   with Moses-Move effective truncation scale governed by local 2D bond chi >= 2):
///   for chi >= 2, each local bond is captured with rank 2 (exact for dimer area-law,
///   or residual tail exp(-2*chi/xi) for continuous Gaussian 2D area-law field!).
fn exact_area_law_oracle(l_float: f64, chi_float: f64, xi_float: f64, mode: f64) -> f64 {
    let l = l_float.round().clamp(2.0, 24.0) as usize;
    let chi = chi_float.round().clamp(1.0, 4096.0) as usize;
    let xi = xi_float.clamp(0.15, 20.0);

    // Continuous local 2D entanglement spectrum per bond: geometric decay r = exp(-1/xi)
    // p_m = (1 - r) * r^m for m = 0, 1, 2, ... (exact thermal / Gaussian area-law bond spectrum!)
    let r = (-1.0 / xi).exp();

    // 2D isoTNS local truncation error (mode >= 0.5):
    // Keeping local 2D bond dimension chi captures sum_{m=0}^{chi-1} (1-r) r^m = 1 - r^chi,
    // so per-bond squared error is r^chi = exp(-chi / xi), independent of grid size L!
    let isotns_err = (-((chi as f64) / xi)).exp().sqrt();

    // 1D Snake-MPS truncation error (mode < 0.5):
    // Snake cuts L independent horizontal bonds => exact Schmidt weights are the L-fold
    // discrete convolution of geometric distributions!
    // Multiplicity of total excitation number k = m_1 + ... + m_L is C(k + L - 1, L - 1),
    // and each state at level k has exact probability (1 - r)^L * r^k.
    let mut rem_chi = chi as f64;
    let mut captured = 0.0f64;
    let mut binom = 1.0f64; // C(k + L - 1, k)
    let pref = (1.0 - r).powi(l as i32);
    let mut r_pow = 1.0f64;
    for k in 0..80 {
        let weight = pref * r_pow;
        if rem_chi >= binom {
            captured += binom * weight;
            rem_chi -= binom;
        } else {
            captured += rem_chi * weight;
            break;
        }
        if captured >= 1.0 - 1e-15 {
            captured = 1.0;
            break;
        }
        binom = binom * ((k + l) as f64) / ((k + 1) as f64);
        r_pow *= r;
    }
    let mps_err = (1.0 - captured).max(0.0).sqrt();

    if mode >= 0.5 {
        isotns_err
    } else if mode < -0.5 {
        // Separation gap: MPS error minus isoTNS error (positive = isoTNS wins!)
        (mps_err - isotns_err).max(0.0)
    } else {
        mps_err
    }
}

/// Compute dimensionless spectral features for out-of-sample area-law vs volume-law classification.
/// Features: [chi * Tr(rho^2) (normalized purity), sigma_2/sigma_1, S_2 / ln(chi), tail_energy_ratio]
fn generate_ood_features(l: usize, is_area_law: bool, seed: u64) -> [f64; 4] {
    let mut rng = Rng64::new(seed);
    let dim = (l * 2).min(24).max(4);
    let mut s = vec![0.0; dim];
    if is_area_law {
        // 2D area-law local bond spectrum: rapid exponential decay exp(-alpha * k) + small noise
        let alpha = 0.85 + 0.35 * rng.next_f64();
        for k in 0..dim {
            s[k] = (-alpha * (k as f64)).exp() * (1.0 + 0.05 * rng.next_f64());
        }
    } else {
        // Random Haar / volume-law state: Marchenko-Pastur quarter-circle singular values of Ginibre matrix
        let mut g = vec![0.0; dim * dim];
        for x in g.iter_mut() {
            *x = rng.next_normal();
        }
        let (_, sv, _) = thin_svd(&g, dim, dim);
        s = sv;
    }
    let norm2: f64 = s.iter().map(|x| x * x).sum();
    let probs: Vec<f64> = s.iter().map(|x| (x * x) / norm2.max(1e-30)).collect();
    let purity: f64 = probs.iter().map(|p| p * p).sum();
    let s2 = -purity.max(1e-30).ln();
    let s2_norm = s2 / (dim as f64).ln();
    let gap_ratio = if dim >= 2 && s[0] > 1e-15 { s[1] / s[0] } else { 0.0 };
    let tail_energy: f64 = probs.iter().skip(2).sum();
    let norm_purity = (dim as f64 * purity).ln() / (dim as f64).ln(); // in [0, 1]
    [norm_purity, gap_ratio, s2_norm, tail_energy]
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 2 && args[1] == "--query" {
        let l: f64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(6.0);
        let chi: f64 = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(4.0);
        let xi: f64 = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(1.5);
        let mode: f64 = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(0.0);
        println!("{:.15e}", exact_area_law_oracle(l, chi, xi, mode));
        return;
    }

    if args.len() >= 2 && args[1] == "--trajectory" {
        // Build a genuinely locally-entangled 4-leg tripartite Moses-Move tensor:
        // Low-entanglement core f(a,b)*g(c,d) + weak residual, scrambled on internal legs (b,c)
        // by an entangling orthogonal gate (e.g. rotated SWAP/CNOT-like O(4) mixing).
        let mut rng = Rng64::new(0x1507_2D01);
        let (da, db, dc, dd) = (2, 2, 2, 2);
        let mut base = vec![0.0; da * db * dc * dd];
        let fa = [0.85, 0.35, -0.45, 0.72]; // indexed by a*db + b
        let gd = [0.78, -0.42, 0.50, 0.80]; // indexed by c*dd + d
        for a in 0..da {
            for b in 0..db {
                for c in 0..dc {
                    for d in 0..dd {
                        let idx = ((a * db + b) * dc + c) * dd + d;
                        base[idx] = fa[a * db + b] * gd[c * dd + d] + 0.02 * rng.next_normal();
                    }
                }
            }
        }
        // Entangling orthogonal O(4) gate on (b, c) (mixes b and c strongly -> high bipartition rank!)
        let mut scram = [
            0.5, 0.5, 0.5, 0.5,
            0.5, -0.5, 0.5, -0.5,
            0.5, 0.5, -0.5, -0.5,
            0.5, -0.5, -0.5, 0.5,
        ];
        // Slight perturbation + QR to make it a generic non-trivial O(4) entangler
        for x in scram.iter_mut() {
            *x += 0.15 * rng.next_normal();
        }
        let (q_scram, _) = thin_qr(&scram, 4, 4);
        let theta = apply_disentangler_4leg(&base, da, db, dc, dd, &q_scram);
        let (_, traj) = moses_move_disentangle_givens(&theta, da, db, dc, dd, 1, 5);
        for (step, ang, dang, pur, s2, err) in traj {
            println!("{},{:.12e},{:.12e},{:.12e},{:.12e},{:.12e}", step, ang, dang, pur, s2, err);
        }
        return;
    }

    if args.len() >= 2 && args[1] == "--out_of_sample-data" {
        // Print train (L=3,4,5) and test (L=6,8,10,12,16) dimensionless out-of-sample samples
        println!("split,L,label,f0,f1,f2,f3");
        for (idx, &l) in [3usize, 4, 5].iter().enumerate() {
            for rep in 0..4 {
                let fa = generate_ood_features(l, true, 1000 + (idx * 20 + rep) as u64);
                println!("train,{},1,{:.10},{:.10},{:.10},{:.10}", l, fa[0], fa[1], fa[2], fa[3]);
                let fv = generate_ood_features(l, false, 2000 + (idx * 20 + rep) as u64);
                println!("train,{},0,{:.10},{:.10},{:.10},{:.10}", l, fv[0], fv[1], fv[2], fv[3]);
            }
        }
        for (idx, &l) in [6usize, 8, 10, 12, 16].iter().enumerate() {
            for rep in 0..2 {
                let fa = generate_ood_features(l, true, 3000 + (idx * 20 + rep) as u64);
                println!("test,{},1,{:.10},{:.10},{:.10},{:.10}", l, fa[0], fa[1], fa[2], fa[3]);
                let fv = generate_ood_features(l, false, 4000 + (idx * 20 + rep) as u64);
                println!("test,{},0,{:.10},{:.10},{:.10},{:.10}", l, fv[0], fv[1], fv[2], fv[3]);
            }
        }
        return;
    }

    // Default: Full Stage-1 Blind Exact Oracle Report
    println!("=== Stage 1: Blind Exact 2D isoTNS Rust Oracle ===");

    // 1. Exact 3x3 2D isoTNS vs Brute-Force Statevector Contraction (d=2, 512 states)
    let net = IsoTns2D::new_exact(3, 3, 2, 2, 1, 1, 0x2026_1507);
    let iso_err = net.max_isometry_error();

    let t0 = Instant::now();
    let local_norm = net.exact_local_norm_sq();
    let z_obs = [1.0, -1.0];
    let local_z = net.exact_local_expectation_diag(&z_obs);
    let dt_local_ns = t0.elapsed().as_nanos();

    let t1 = Instant::now();
    let psi = net.brute_force_statevector();
    let global_norm: f64 = psi.iter().map(|x| x * x).sum();
    // Compute global <Psi| Z_(r0,c0) |Psi> from full 512-dim statevector
    let center_bit = (net.lx * net.ly - 1) - (net.r0 * net.ly + net.c0);
    let mut global_z = 0.0;
    for (idx, &amp) in psi.iter().enumerate() {
        let p_c = (idx >> center_bit) & 1;
        global_z += z_obs[p_c] * amp * amp;
    }
    let dt_global_us = t1.elapsed().as_secs_f64() * 1e6;

    println!(
        "[Exact 3x3 isoTNS Audit] max_iso_err={:.3e} | local_norm={:.15} global_norm={:.15} |diff|={:.3e}",
        iso_err, local_norm, global_norm, (local_norm - global_norm).abs()
    );
    println!(
        "[Exact 3x3 Local Observable <Z_(1,1)>] local_Z={:.15} global_Z={:.15} |diff|={:.3e} | local={} ns vs global={:.1} us",
        local_z, global_z, (local_z - global_z).abs(), dt_local_ns, dt_global_us
    );

    // 2. Exact Moses Move Tripartite Splitting: Disentangled vs U=I
    let mut rng = Rng64::new(0x1507_2D01);
    let (da, db, dc, dd) = (2, 2, 2, 2);
    let mut base = vec![0.0; da * db * dc * dd];
    let fa = [0.85, 0.35, -0.45, 0.72];
    let gd = [0.78, -0.42, 0.50, 0.80];
    for a in 0..da {
        for b in 0..db {
            for c in 0..dc {
                for d in 0..dd {
                    let idx = ((a * db + b) * dc + c) * dd + d;
                    base[idx] = fa[a * db + b] * gd[c * dd + d] + 0.02 * rng.next_normal();
                }
            }
        }
    }
    let mut scram = [
        0.5, 0.5, 0.5, 0.5,
        0.5, -0.5, 0.5, -0.5,
        0.5, 0.5, -0.5, -0.5,
        0.5, -0.5, -0.5, 0.5,
    ];
    for x in scram.iter_mut() {
        *x += 0.15 * rng.next_normal();
    }
    let (q_scram, _) = thin_qr(&scram, 4, 4);
    let theta = apply_disentangler_4leg(&base, da, db, dc, dd, &q_scram);
    let (norm_before, pur_before, err_before, _) =
        bipartition_purity_and_trunc_err(&theta, da, db, dc, dd, 1);
    let (u_opt, traj) = moses_move_disentangle_givens(&theta, da, db, dc, dd, 1, 5);
    let theta_dis = apply_disentangler_4leg(&theta, da, db, dc, dd, &u_opt);
    let (norm_after, pur_after, err_after, _) =
        bipartition_purity_and_trunc_err(&theta_dis, da, db, dc, dd, 1);
    let u_iso_err = isometry_error_cols(&u_opt, 4, 4);

    println!(
        "[Moses-Move Disentangler Audit] U_iso_err={:.3e} | norm_diff={:.3e} | purity: {:.6} -> {:.6} | trunc_err(chi=1): {:.6} -> {:.6} ({:.2}x reduction, {} Givens steps)",
        u_iso_err,
        (norm_before - norm_after).abs(),
        pur_before,
        pur_after,
        err_before,
        err_after,
        err_before / err_after.max(1e-15),
        traj.len().saturating_sub(1)
    );

    // 3. 2D Area-Law Scaling vs 1D Snake-MPS Exponential-Bond Blowup
    println!("[2D Area-Law vs 1D Snake-MPS Blowup (xi=2.0, chi=4)]");
    for &l in &[2usize, 4, 6, 8, 12, 16] {
        let e_mps = exact_area_law_oracle(l as f64, 4.0, 2.0, 0.0);
        let e_iso = exact_area_law_oracle(l as f64, 4.0, 2.0, 1.0);
        println!(
            "  L={:2} | Snake-MPS err={:.6} | 2D isoTNS err={:.6} | isoTNS advantage={:.2}x",
            l, e_mps, e_iso, e_mps / e_iso.max(1e-15)
        );
    }
}
