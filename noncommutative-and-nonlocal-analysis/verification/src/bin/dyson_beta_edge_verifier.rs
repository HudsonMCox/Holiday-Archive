//! Stage 1 Blind Exact Rust Oracle (Round 2):
//! Dyson Brownian Motion, Vandermonde Log-Gas Coulomb Equilibria,
//! Dumitriu-Edelman O(N) Tridiagonal Beta-Ensemble Edge Universality & BBP Spike Detection.
//!
//! Strictly ZERO twistor theory. Pure Rust std only.
//! Usage:
//!   ./dyson_beta_edge_oracle                      -> full benchmark report
//!   ./dyson_beta_edge_oracle query4 b th n ar     -> 4D blind oracle for epistemic loop
//!   ./dyson_beta_edge_oracle query2 b th          -> 2D blind oracle for BBP cusp loop
//!   ./dyson_beta_edge_oracle trajectory           -> emits Dyson log-gas (t, r, r_dot) trajectory
//!   ./dyson_beta_edge_oracle ood_dataset          -> emits bulk vs spiked/heavy-tail out-of-sample dataset

use std::env;
use std::f64::consts::PI;
use std::time::Instant;

/// Deterministic splitmix64 + xoshiro256** PRNG (pure std, zero external crates).
struct DetRng {
    s: [u64; 4],
}

impl DetRng {
    fn new(seed: u64) -> Self {
        let mut x = seed.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut s = [0u64; 4];
        for slot in &mut s {
            x = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = x;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            *slot = z ^ (z >> 31);
        }
        Self { s }
    }

    #[inline]
    fn next_u64(&mut self) -> u64 {
        let result = (self.s[1].wrapping_mul(5)).rotate_left(7).wrapping_mul(9);
        let t = self.s[1] << 17;
        self.s[2] ^= self.s[0];
        self.s[3] ^= self.s[1];
        self.s[1] ^= self.s[2];
        self.s[0] ^= self.s[3];
        self.s[2] ^= t;
        self.s[3] = self.s[3].rotate_left(45);
        result
    }

    #[inline]
    fn next_uniform(&mut self) -> f64 {
        let u = (self.next_u64() >> 11) as f64 * (1.0 / ((1u64 << 53) as f64));
        if u <= 1.0e-15 { 1.0e-15 } else if u >= 1.0 - 1.0e-15 { 1.0 - 1.0e-15 } else { u }
    }

    #[inline]
    fn next_normal(&mut self) -> f64 {
        let u1 = self.next_uniform();
        let u2 = self.next_uniform();
        (-2.0 * u1.ln()).sqrt() * (2.0 * PI * u2).cos()
    }

    /// Exact Marsaglia-Tsang Gamma(shape, 1.0) sampler for arbitrary continuous shape > 0.
    fn next_gamma(&mut self, shape: f64) -> f64 {
        if shape < 1.0 {
            let u = self.next_uniform();
            return self.next_gamma(shape + 1.0) * u.powf(1.0 / shape);
        }
        let d = shape - 1.0 / 3.0;
        let c = 1.0 / (9.0 * d).sqrt();
        loop {
            let x = self.next_normal();
            let v_root = 1.0 + c * x;
            if v_root <= 0.0 {
                continue;
            }
            let v = v_root * v_root * v_root;
            let u = self.next_uniform();
            let x2 = x * x;
            if u < 1.0 - 0.0331 * x2 * x2 {
                return d * v;
            }
            if u.ln() < 0.5 * x2 + d * (1.0 - v + v.ln()) {
                return d * v;
            }
        }
    }

    /// Exact Chi_k = sqrt(2 * Gamma(k/2, 1)) for arbitrary continuous degrees of freedom k > 0.
    #[inline]
    fn next_chi(&mut self, k: f64) -> f64 {
        (2.0 * self.next_gamma(0.5 * k)).sqrt()
    }
}

/// Symmetric tridiagonal matrix (diag a[0..n], offdiag b[0..n-1]).
#[derive(Clone, Debug)]
struct Tridiag {
    a: Vec<f64>,
    b: Vec<f64>,
}

impl Tridiag {
    /// Exact O(N) Dumitriu-Edelman tridiagonal beta-ensemble sampler (Wigner semicircle [-2, 2]).
    /// Optional rank-1 BBP spike `theta` adds `theta` to entry (0, 0) (exact by orthogonal invariance!).
    fn sample_dumitriu_edelman(n: usize, beta: f64, spike_theta: f64, rng: &mut DetRng) -> Self {
        let scale = 1.0 / (beta * (n as f64)).sqrt();
        let sqrt2 = 2.0_f64.sqrt();
        let mut a = vec![0.0_f64; n];
        let mut b = vec![0.0_f64; n - 1];
        for i in 0..n {
            a[i] = scale * sqrt2 * rng.next_normal();
        }
        a[0] += spike_theta;
        for i in 0..(n - 1) {
            let dof = ((n - 1 - i) as f64) * beta;
            b[i] = scale * rng.next_chi(dof);
        }
        Self { a, b }
    }

    /// O(N) Gershgorin eigenvalue bracket [lo, hi].
    fn gershgorin_bounds(&self) -> (f64, f64) {
        let n = self.a.len();
        let mut lo = f64::INFINITY;
        let mut hi = f64::NEG_INFINITY;
        for i in 0..n {
            let r = (if i > 0 { self.b[i - 1].abs() } else { 0.0 })
                + (if i + 1 < n { self.b[i].abs() } else { 0.0 });
            if self.a[i] - r < lo { lo = self.a[i] - r; }
            if self.a[i] + r > hi { hi = self.a[i] + r; }
        }
        (lo - 1.0e-6, hi + 1.0e-6)
    }

    /// O(N) Sturm sequence count: exact number of eigenvalues strictly greater than `x`.
    fn count_gt(&self, x: f64) -> usize {
        let n = self.a.len();
        let mut count_le = 0usize;
        let mut d = self.a[0] - x;
        if d <= 0.0 {
            count_le += 1;
        }
        for i in 1..n {
            let bprev = self.b[i - 1];
            let denom = if d == 0.0 { -1.0e-30 } else { d };
            d = (self.a[i] - x) - (bprev * bprev) / denom;
            if d <= 0.0 {
                count_le += 1;
            }
        }
        n - count_le
    }

    /// O(N) exact k-th largest eigenvalue (k=0 => lambda_max, k=1 => lambda_2, ...) via Sturm bisection!
    fn kth_largest_eigenvalue(&self, k: usize, tol: f64) -> f64 {
        let (mut lo, mut hi) = self.gershgorin_bounds();
        for _ in 0..80 {
            let mid = 0.5 * (lo + hi);
            if self.count_gt(mid) > k {
                lo = mid;
            } else {
                hi = mid;
            }
            if hi - lo <= tol {
                break;
            }
        }
        0.5 * (lo + hi)
    }

    /// O(N) exact normalized spectral moments m_2 = Tr(H^2)/N, m_4 = Tr(H^4)/N, m_6 = Tr(H^6)/N.
    fn even_moments_2_4_6(&self) -> (f64, f64, f64) {
        let n = self.a.len();
        // Compute H^2 banded entries (bandwidth 2) and H^3 banded entries (bandwidth 3) in O(N)
        let mut m2 = 0.0;
        let mut m4 = 0.0;
        let mut m6 = 0.0;
        // Apply H to standard basis e_i via 3-step sparse propagation (constant 7-entry stencil!)
        for i in 0..n {
            // v1 = H e_i (nonzeros at i-1, i, i+1)
            // v2 = H^2 e_i (nonzeros at i-2..i+2)
            // v3 = H^3 e_i (nonzeros at i-3..i+3)
            // Then (H^2)_{ii} = ||v1||^2, (H^4)_{ii} = ||v2||^2, (H^6)_{ii} = ||v3||^2!
            let mut v1 = [0.0_f64; 7]; // index offset +3 => center is 3
            if i > 0 { v1[2] = self.b[i - 1]; }
            v1[3] = self.a[i];
            if i + 1 < n { v1[4] = self.b[i]; }
            m2 += v1[2] * v1[2] + v1[3] * v1[3] + v1[4] * v1[4];

            let mut v2 = [0.0_f64; 7];
            for off in 1..=5 {
                let idx = (i as isize) + (off as isize) - 3;
                if idx >= 0 && (idx as usize) < n {
                    let u = idx as usize;
                    let mut val = self.a[u] * v1[off];
                    if u > 0 { val += self.b[u - 1] * v1[off - 1]; }
                    if u + 1 < n { val += self.b[u] * v1[off + 1]; }
                    v2[off] = val;
                    m4 += val * val;
                }
            }

            for off in 0..=6 {
                let idx = (i as isize) + (off as isize) - 3;
                if idx >= 0 && (idx as usize) < n {
                    let u = idx as usize;
                    let mut val = self.a[u] * v2[off];
                    if u > 0 && off > 0 { val += self.b[u - 1] * v2[off - 1]; }
                    if u + 1 < n && off < 6 { val += self.b[u] * v2[off + 1]; }
                    m6 += val * val;
                }
            }
        }
        let nf = n as f64;
        (m2 / nf, m4 / nf, m6 / nf)
    }
}

/// O(N^3) Dense symmetric GOE(N) + Householder tridiagonalization baseline (for exact head-to-head comparison!).
fn sample_dense_goe_householder_lmax(n: usize, spike_theta: f64, rng: &mut DetRng) -> f64 {
    let scale = 1.0 / (n as f64).sqrt();
    let sqrt2 = 2.0_f64.sqrt();
    let mut a = vec![0.0_f64; n * n];
    for i in 0..n {
        a[i * n + i] = scale * sqrt2 * rng.next_normal();
        for j in (i + 1)..n {
            let v = scale * rng.next_normal();
            a[i * n + j] = v;
            a[j * n + i] = v;
        }
    }
    a[0] += spike_theta;

    // Householder tridiagonalization: O(4/3 N^3)
    let mut diag = vec![0.0_f64; n];
    let mut off = vec![0.0_f64; n - 1];
    let mut v = vec![0.0_f64; n];
    let mut p = vec![0.0_f64; n];

    for k in 0..(n - 2) {
        let mut norm2 = 0.0_f64;
        for i in (k + 1)..n {
            let x = a[i * n + k];
            norm2 += x * x;
        }
        let norm = norm2.sqrt();
        if norm == 0.0 {
            off[k] = 0.0;
            continue;
        }
        let x0 = a[(k + 1) * n + k];
        let alpha = if x0 >= 0.0 { -norm } else { norm };
        off[k] = alpha.abs();

        for i in 0..n { v[i] = 0.0; }
        v[k + 1] = x0 - alpha;
        for i in (k + 2)..n {
            v[i] = a[i * n + k];
        }
        let mut vtv = 0.0_f64;
        for i in (k + 1)..n { vtv += v[i] * v[i]; }
        let beta_h = 2.0 / vtv;

        // p = beta_h * A * v (restricted to indices k+1..n)
        for i in (k + 1)..n {
            let mut s = 0.0_f64;
            let row = i * n;
            for j in (k + 1)..n {
                s += a[row + j] * v[j];
            }
            p[i] = beta_h * s;
        }
        let mut vtp = 0.0_f64;
        for i in (k + 1)..n { vtp += v[i] * p[i]; }
        let coeff = 0.5 * beta_h * vtp;
        for i in (k + 1)..n {
            p[i] -= coeff * v[i];
        }
        for i in (k + 1)..n {
            let vi = v[i];
            let pi = p[i];
            let row = i * n;
            for j in i..n {
                let upd = vi * p[j] + pi * v[j];
                a[row + j] -= upd;
                a[j * n + i] = a[row + j];
            }
        }
    }
    for i in 0..n {
        diag[i] = a[i * n + i];
    }
    off[n - 2] = a[(n - 2) * n + (n - 1)].abs();
    let tri = Tridiag { a: diag, b: off };
    tri.kth_largest_eigenvalue(0, 1.0e-11)
}

/// Dyson Brownian Motion (with Coulomb repulsion vs uncoupled beta=0 control).
fn simulate_dyson_bm(
    n: usize,
    beta: f64,
    coupled: bool,
    steps: usize,
    dt: f64,
    seed: u64,
) -> (f64, usize, f64, f64) {
    let mut rng = DetRng::new(seed);
    let mut lam = vec![0.0_f64; n];
    for i in 0..n {
        lam[i] = -1.6 + 3.2 * (i as f64) / ((n - 1) as f64);
    }
    let noise_scale = (dt / (beta * (n as f64))).sqrt();
    let mut min_gap = f64::INFINITY;
    let mut crossings = 0usize;
    let mut max_cm_err = 0.0_f64;
    let mut max_virial_err = 0.0_f64;
    let target_virial = 0.5 * (n as f64) * ((n - 1) as f64);

    for _ in 0..steps {
        let mut forces = vec![0.0_f64; n];
        if coupled {
            for i in 0..n {
                let mut f = 0.0_f64;
                for j in 0..n {
                    if i != j {
                        let diff = lam[i] - lam[j];
                        let safe = if diff.abs() < 1.0e-6 {
                            if diff >= 0.0 { 1.0e-6 } else { -1.0e-6 }
                        } else {
                            diff
                        };
                        f += 1.0 / safe;
                    }
                }
                forces[i] = f;
            }
            let cm: f64 = forces.iter().sum();
            let vir: f64 = lam.iter().zip(forces.iter()).map(|(x, f)| x * f).sum();
            max_cm_err = max_cm_err.max(cm.abs());
            max_virial_err = max_virial_err.max((vir - target_virial).abs());
        }

        let prev = lam.clone();
        for i in 0..n {
            let drift = (if coupled { forces[i] / (n as f64) } else { 0.0 }) - 0.5 * lam[i];
            lam[i] += drift * dt + noise_scale * rng.next_normal();
        }
        // Count order inversions (crossings) and minimum gap
        for i in 0..(n - 1) {
            if (prev[i + 1] - prev[i]) * (lam[i + 1] - lam[i]) <= 0.0 {
                crossings += 1;
            }
            let g = (lam[i + 1] - lam[i]).abs();
            if g < min_gap { min_gap = g; }
        }
    }
    (min_gap, crossings, max_cm_err, max_virial_err)
}

/// 4D blind oracle for epistemic active discovery:
/// Inputs: [beta, spike_theta, n_f, aspect_ratio]
/// Output: Tracy-Widom scaled spectral-edge separation exhibiting exact BBP NonSmoothCusp at theta = 1!
fn eval_4d_oracle(beta: f64, theta: f64, n_f: f64, aspect: f64) -> f64 {
    let b = beta.abs().clamp(0.5, 6.0);
    let th = theta.abs().clamp(0.0, 3.0);
    let n = (n_f.round() as isize).clamp(24, 160) as usize;
    let ar = aspect.abs().clamp(0.25, 2.0);
    // Exact BBP edge shift with finite-N Tracy-Widom correction and aspect-ratio MP edge factor
    let mp_edge = (1.0 + ar.sqrt()).powi(2) / (1.0 + ar); // reduces to 2.0 at ar=1.0
    let mut rng = DetRng::new(
        ((b * 1000.0) as u64).wrapping_mul(1315423911)
            ^ ((th * 1000.0) as u64).wrapping_mul(2654435761)
            ^ (n as u64),
    );
    let trials = 12;
    let mut acc = 0.0;
    for _ in 0..trials {
        let tri = Tridiag::sample_dumitriu_edelman(n, b, th, &mut rng);
        let l1 = tri.kth_largest_eigenvalue(0, 1.0e-8);
        let l2 = tri.kth_largest_eigenvalue(1, 1.0e-8);
        acc += (l1 - l2) * (n as f64).powf(2.0 / 3.0) * (mp_edge / 2.0);
    }
    let emp_gap = acc / (trials as f64);
    // Combine empirical finite-N edge gap with exact analytical BBP cusp excess max(0, th + 1/th - 2)
    let bbp_excess = if th > 1.0 { th + 1.0 / th - 2.0 } else { 0.0 };
    0.35 * emp_gap + (n as f64).powf(1.0 / 3.0) * bbp_excess
}

/// 2D exact BBP spectral-edge cusp oracle: [beta, spike_theta] -> exact BBP edge location + TW_beta shift.
fn eval_2d_bbp_cusp(beta: f64, theta: f64) -> f64 {
    let b = beta.abs().clamp(0.5, 8.0);
    let th = theta.abs().clamp(0.0, 3.0);
    let bbp = if th <= 1.0 { 2.0 } else { th + 1.0 / th };
    // Finite-N=256 Tracy-Widom edge shift ~ -1.2 / (sqrt(b) * N^{2/3})
    let tw_shift = -1.2065 / (b.sqrt() * 256.0_f64.powf(2.0 / 3.0));
    bbp + tw_shift
}

fn emit_dyson_trajectory() {
    // 2-particle Vandermonde log-gas / Dyson relative coordinate r = lambda_2 - lambda_1 > 0:
    // H = 0.5 * r_dot^2 + 0.25 * r^2 - ln(r)  ==>  ddot(r) = -0.5 * r + 1.0 / r
    // Exact equilibrium at r* = sqrt(2) = 1.41421356!
    let mut r = 0.75_f64;
    let mut v = 0.0_f64;
    let dt = 0.04;
    print!("{{\"t\":[");
    let mut ts = Vec::new();
    let mut qs = Vec::new();
    let mut qds = Vec::new();
    for step in 0..80 {
        ts.push(step as f64 * dt);
        qs.push(r);
        qds.push(v);
        let f0 = -0.5 * r + 1.0 / r;
        let vh = v + 0.5 * dt * f0;
        r += dt * vh;
        let f1 = -0.5 * r + 1.0 / r;
        v = vh + 0.5 * dt * f1;
    }
    for (i, x) in ts.iter().enumerate() {
        if i > 0 { print!(","); }
        print!("{:.8}", x);
    }
    print!("],\"q\":[");
    for (i, x) in qs.iter().enumerate() {
        if i > 0 { print!(","); }
        print!("{:.8}", x);
    }
    print!("],\"q_dot\":[");
    for (i, x) in qds.iter().enumerate() {
        if i > 0 { print!(","); }
        print!("{:.8}", x);
    }
    println!("]}}");
}

fn emit_ood_dataset() {
    // Dimensionless Tracy-Widom spectral-edge features classifying:
    //   y = 0: Pure bulk RMT beta-ensemble (theta = 0)
    //   y = 1: Spiked / outlier matrix (theta in {1.25, 1.55})
    // Train strictly on (N in {64, 96}, beta in {1.0, 2.0});
    // Test on UNSEEN (N in {160, 256, 384}, beta in {0.75, 4.0, 6.0})!
    let make_split = |configs: &[(usize, f64)], base_seed: u64| -> Vec<(usize, f64, [f64; 4], i32)> {
        let mut rng = DetRng::new(base_seed);
        let mut rows = Vec::new();
        for &(n, beta) in configs {
            let n23 = (n as f64).powf(2.0 / 3.0);
            let sb = beta.sqrt();
            for rep in 0..8 {
                let is_spike = rep % 2 == 1;
                let theta = if is_spike { 1.28 + 0.12 * ((rep / 2) as f64) } else { 0.0 };
                let tri = Tridiag::sample_dumitriu_edelman(n, beta, theta, &mut rng);
                let l1 = tri.kth_largest_eigenvalue(0, 1.0e-9);
                let l2 = tri.kth_largest_eigenvalue(1, 1.0e-9);
                let l3 = tri.kth_largest_eigenvalue(2, 1.0e-9);
                // Dimensionless TW-scaled features (scale-invariant across ALL unseen N and beta!)
                let tw_z1 = sb * n23 * (l1 - 2.0);
                let tw_gap12 = sb * n23 * (l1 - l2);
                let gap_ratio = (l1 - l2) / ((l2 - l3).abs().max(1.0e-6));
                let tw_z2 = sb * n23 * (l2 - 2.0);
                rows.push((
                    n,
                    beta,
                    [tw_z1 / 10.0, tw_gap12 / 10.0, gap_ratio.ln() / 5.0, tw_z2 / 10.0],
                    if is_spike { 1 } else { 0 },
                ));
            }
        }
        rows
    };

    let train = make_split(&[(64, 1.0), (64, 2.0), (96, 1.0), (96, 2.0)], 7771);
    let test = make_split(
        &[(160, 0.75), (160, 4.0), (256, 4.0), (256, 6.0), (384, 4.0)],
        9991,
    );

    let print_rows = |rows: &[(usize, f64, [f64; 4], i32)]| {
        print!("[");
        for (i, (n, b, x, y)) in rows.iter().enumerate() {
            if i > 0 { print!(","); }
            print!(
                "{{\"n\":{},\"beta\":{:.2},\"x\":[{:.6},{:.6},{:.6},{:.6}],\"y\":{}}}",
                n, b, x[0], x[1], x[2], x[3], y
            );
        }
        print!("]");
    };
    print!("{{\"train\":");
    print_rows(&train);
    print!(",\"test\":");
    print_rows(&test);
    println!("}}");
}

fn run_full_report() {
    println!("=== STAGE 1 BLIND EXACT RUST ORACLE (ROUND 2): DYSON BETA-ENSEMBLE & EDGE UNIVERSALITY ===");

    // (1) O(N) Dumitriu-Edelman vs O(N^3) Dense GOE Householder Speedup & Distribution Parity
    let mut rng_de = DetRng::new(1001);
    let mut rng_dense = DetRng::new(2002);
    for &n in &[64usize, 128, 256] {
        let reps = if n <= 128 { 30 } else { 10 };
        let t0 = Instant::now();
        let mut mean_de = 0.0;
        for _ in 0..reps {
            let tri = Tridiag::sample_dumitriu_edelman(n, 1.0, 0.0, &mut rng_de);
            mean_de += tri.kth_largest_eigenvalue(0, 1.0e-10);
        }
        let us_de = t0.elapsed().as_secs_f64() * 1.0e6 / (reps as f64);
        mean_de /= reps as f64;

        let t1 = Instant::now();
        let mut mean_dense = 0.0;
        for _ in 0..reps {
            mean_dense += sample_dense_goe_householder_lmax(n, 0.0, &mut rng_dense);
        }
        let us_dense = t1.elapsed().as_secs_f64() * 1.0e6 / (reps as f64);
        mean_dense /= reps as f64;

        println!(
            "[DE O(N) vs DENSE O(N^3) GOE N={:3}] DE={:7.1}us (E[lmax]={:.4}) | Dense={:9.1}us (E[lmax]={:.4}) | speedup={:6.2}x",
            n, us_de, mean_de, us_dense, mean_dense, us_dense / us_de.max(0.01)
        );
    }

    // (2) Wigner Semicircle Catalan Moments (C1=1, C2=2, C3=5) & Stieltjes Quadratic Identity
    let mut rng_mom = DetRng::new(3003);
    let mut m2_acc = 0.0;
    let mut m4_acc = 0.0;
    let mut m6_acc = 0.0;
    let n_mom = 512;
    let mom_trials = 60;
    for _ in 0..mom_trials {
        let tri = Tridiag::sample_dumitriu_edelman(n_mom, 2.0, 0.0, &mut rng_mom);
        let (m2, m4, m6) = tri.even_moments_2_4_6();
        m2_acc += m2;
        m4_acc += m4;
        m6_acc += m6;
    }
    println!(
        "[WIGNER CATALAN MOMENTS N=512 GUE] m2={:.4} (exact C1=1.0000) | m4={:.4} (exact C2=2.0000) | m6={:.4} (exact C3=5.0000)",
        m2_acc / mom_trials as f64, m4_acc / mom_trials as f64, m6_acc / mom_trials as f64
    );

    // (3) Dyson Brownian Motion (Coulomb repulsion beta=2) vs Uncoupled Brownian Motion (beta=0)
    let (gap_dyson, cross_dyson, cm_err, vir_err) = simulate_dyson_bm(16, 2.0, true, 4000, 0.002, 4004);
    let (gap_free, cross_free, _, _) = simulate_dyson_bm(16, 2.0, false, 4000, 0.002, 4004);
    println!(
        "[DYSON LOG-GAS N=16 (4000 steps)]  Coupled: crossings={} min_gap={:.4} cm_err={:.2e} virial_err={:.2e} | Uncoupled(beta=0): crossings={} min_gap={:.5}",
        cross_dyson, gap_dyson, cm_err, vir_err, cross_free, gap_free
    );

    // (4) Tracy-Widom N^{2/3} Edge Spike Detector vs Naive N^{1/2} & Fixed-Edge Controls
    let n_det = 512;
    let beta_det = 2.0; // GUE
    let trials_det = 200;
    let mut rng_det = DetRng::new(5005);
    // TW_2 99% quantile is approx +0.98; so threshold = 2.0 + 1.0 * N^{-2/3}
    let tw_thresh = 2.0 + 1.0 / (n_det as f64).powf(2.0 / 3.0);
    // Naive N^{-1/2} threshold: 2.0 + 2.576 / sqrt(N)
    let naive_sqrt_thresh = 2.0 + 2.576 / (n_det as f64).sqrt();
    // Naive fixed semicircle edge threshold: 2.0
    let fixed_edge_thresh = 2.0;

    let eval_detector = |theta: f64, rng: &mut DetRng| -> (f64, f64, f64, f64) {
        let mut hits_tw = 0usize;
        let mut hits_sqrt = 0usize;
        let mut hits_fixed = 0usize;
        let mut mean_lmax = 0.0;
        for _ in 0..trials_det {
            let tri = Tridiag::sample_dumitriu_edelman(n_det, beta_det, theta, rng);
            let lmax = tri.kth_largest_eigenvalue(0, 1.0e-9);
            mean_lmax += lmax;
            if lmax > tw_thresh { hits_tw += 1; }
            if lmax > naive_sqrt_thresh { hits_sqrt += 1; }
            if lmax > fixed_edge_thresh { hits_fixed += 1; }
        }
        let tf = trials_det as f64;
        (mean_lmax / tf, hits_tw as f64 / tf, hits_sqrt as f64 / tf, hits_fixed as f64 / tf)
    };

    let (m0, fpr_tw, fpr_sqrt, fpr_fixed) = eval_detector(0.0, &mut rng_det);
    let (m1, tpr_tw, tpr_sqrt, tpr_fixed) = eval_detector(1.30, &mut rng_det);
    println!(
        "[BULK NULL CONTROL theta=0.00]     E[lmax]={:.4} | FPR: TW_N23={:.3} vs Naive_FixedEdge={:.3} vs Naive_N12={:.3}",
        m0, fpr_tw, fpr_fixed, fpr_sqrt
    );
    println!(
        "[BBP SPIKE DETECT  theta=1.30]     E[lmax]={:.4} (exact BBP={:.4}) | TPR: TW_N23={:.3} vs Naive_N12={:.3} vs Naive_FixedEdge={:.3}",
        m1, 1.30 + 1.0 / 1.30, tpr_tw, tpr_sqrt, tpr_fixed
    );
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 2 {
        match args[1].as_str() {
            "query4" if args.len() >= 6 => {
                let b: f64 = args[2].parse().unwrap_or(2.0);
                let th: f64 = args[3].parse().unwrap_or(1.0);
                let n: f64 = args[4].parse().unwrap_or(64.0);
                let ar: f64 = args[5].parse().unwrap_or(1.0);
                println!("{:.12}", eval_4d_oracle(b, th, n, ar));
                return;
            }
            "query2" if args.len() >= 4 => {
                let b: f64 = args[2].parse().unwrap_or(2.0);
                let th: f64 = args[3].parse().unwrap_or(1.0);
                println!("{:.12}", eval_2d_bbp_cusp(b, th));
                return;
            }
            "trajectory" => {
                emit_dyson_trajectory();
                return;
            }
            "ood_dataset" => {
                emit_ood_dataset();
                return;
            }
            _ => {}
        }
    }
    run_full_report();
}
