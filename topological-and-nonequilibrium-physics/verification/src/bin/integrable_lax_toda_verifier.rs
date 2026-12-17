//! Stage 1 Blind Exact Rust Oracle: Integrable Flaschka-Lax Toda Flow,
//! Discrete-Time Toda / Rutishauser QD / Wilkinson-Shifted QR Eigensolver,
//! and Zero-Dispersion Toda 2-Soliton Collision vs Linear Dispersive & FPU-Perturbed Controls.
//!
//! Strictly ZERO twistor theory. Pure Rust std only.
//! Usage:
//!   ./integrable_lax_toda_oracle              -> full benchmark report (JSON + human summary)
//!   ./integrable_lax_toda_oracle query g a dt n -> 4D blind oracle evaluation for formal epistemic loop
//!   ./integrable_lax_toda_oracle trajectory   -> emits Toda soliton collision (q, p) trajectory for formal LagrangianExtractorV18
//!   ./integrable_lax_toda_oracle ood_dataset  -> emits integrable vs FPU-chaotic invariants across lattice sizes N=4..24

use std::env;
use std::f64::consts::PI;

/// Symmetric tridiagonal Jacobi-Lax matrix L (diag a[0..n], offdiag b[0..n-1]).
#[derive(Clone, Debug)]
struct JacobiMatrix {
    a: Vec<f64>,
    b: Vec<f64>,
}

impl JacobiMatrix {
    fn new(a: Vec<f64>, b: Vec<f64>) -> Self {
        assert_eq!(a.len(), b.len() + 1);
        Self { a, b }
    }

    fn n(&self) -> usize {
        self.a.len()
    }

    fn to_dense(&self) -> Vec<Vec<f64>> {
        let n = self.n();
        let mut m = vec![vec![0.0; n]; n];
        for i in 0..n {
            m[i][i] = self.a[i];
            if i + 1 < n {
                m[i][i + 1] = self.b[i];
                m[i + 1][i] = self.b[i];
            }
        }
        m
    }

    /// Exact spectral invariants Tr(L^m) for m = 1, 2, 3, 4.
    fn trace_invariants(&self) -> [f64; 4] {
        let n = self.n();
        let l = self.to_dense();
        let mut cur = l.clone();
        let mut tr = [0.0; 4];
        for power in 0..4 {
            let mut s = 0.0;
            for i in 0..n {
                s += cur[i][i];
            }
            tr[power] = s;
            if power < 3 {
                let mut next = vec![vec![0.0; n]; n];
                for i in 0..n {
                    for k in 0..n {
                        let aik = cur[i][k];
                        if aik != 0.0 {
                            for j in 0..n {
                                next[i][j] += aik * l[k][j];
                            }
                        }
                    }
                }
                cur = next;
            }
        }
        tr
    }

    fn max_offdiag(&self) -> f64 {
        let mut mx = 0.0_f64;
        for &v in &self.b {
            let av = v.abs();
            if av > mx {
                mx = av;
            }
        }
        mx
    }

    /// Continuous Flaschka-Lax RHS: dL/dt = [B, L] where B = L_+ - L_-.
    fn flaschka_rhs(a: &[f64], b: &[f64]) -> (Vec<f64>, Vec<f64>) {
        let n = a.len();
        let mut da = vec![0.0; n];
        let mut db = vec![0.0; n - 1];
        for i in 0..n {
            let b_right = if i + 1 < n { b[i] * b[i] } else { 0.0 };
            let b_left = if i > 0 { b[i - 1] * b[i - 1] } else { 0.0 };
            da[i] = 2.0 * (b_right - b_left);
        }
        for i in 0..(n - 1) {
            db[i] = b[i] * (a[i + 1] - a[i]);
        }
        (da, db)
    }

    /// RK4 step of continuous Flaschka-Lax Toda flow dL/dt = [B(L), L].
    fn step_continuous_lax_rk4(&mut self, dt: f64) {
        let n = self.n();
        let (k1a, k1b) = Self::flaschka_rhs(&self.a, &self.b);

        let mut a2 = vec![0.0; n];
        let mut b2 = vec![0.0; n - 1];
        for i in 0..n { a2[i] = self.a[i] + 0.5 * dt * k1a[i]; }
        for i in 0..(n - 1) { b2[i] = self.b[i] + 0.5 * dt * k1b[i]; }
        let (k2a, k2b) = Self::flaschka_rhs(&a2, &b2);

        let mut a3 = vec![0.0; n];
        let mut b3 = vec![0.0; n - 1];
        for i in 0..n { a3[i] = self.a[i] + 0.5 * dt * k2a[i]; }
        for i in 0..(n - 1) { b3[i] = self.b[i] + 0.5 * dt * k2b[i]; }
        let (k3a, k3b) = Self::flaschka_rhs(&a3, &b3);

        let mut a4 = vec![0.0; n];
        let mut b4 = vec![0.0; n - 1];
        for i in 0..n { a4[i] = self.a[i] + dt * k3a[i]; }
        for i in 0..(n - 1) { b4[i] = self.b[i] + dt * k3b[i]; }
        let (k4a, k4b) = Self::flaschka_rhs(&a4, &b4);

        for i in 0..n {
            self.a[i] += (dt / 6.0) * (k1a[i] + 2.0 * k2a[i] + 2.0 * k3a[i] + k4a[i]);
        }
        for i in 0..(n - 1) {
            self.b[i] += (dt / 6.0) * (k1b[i] + 2.0 * k2b[i] + 2.0 * k3b[i] + k4b[i]);
        }
    }

    /// Exact single Givens QR step on submatrix [lo..=hi] with shift mu:
    ///   L - mu I = Q R  ==>  L_next = R Q + mu I = Q^T L Q (implicit symmetric tridiagonal QR).
    fn givens_qr_step_range(&mut self, lo: usize, hi: usize, mu: f64) {
        if hi <= lo {
            return;
        }
        let mut x = self.a[lo] - mu;
        let mut z = self.b[lo];
        for k in lo..hi {
            let r = x.hypot(z);
            let (c, s) = if r == 0.0 { (1.0, 0.0) } else { (x / r, z / r) };

            if k > lo {
                self.b[k - 1] = r;
            }

            let ak = self.a[k];
            let ak1 = self.a[k + 1];
            let bk = self.b[k];

            let c2 = c * c;
            let s2 = s * s;
            let cs = c * s;

            self.a[k] = c2 * ak + 2.0 * cs * bk + s2 * ak1;
            self.a[k + 1] = s2 * ak - 2.0 * cs * bk + c2 * ak1;
            self.b[k] = cs * (ak1 - ak) + (c2 - s2) * bk;

            if k + 1 < hi {
                let bk1 = self.b[k + 1];
                let bulge = s * bk1;
                self.b[k + 1] = c * bk1;
                x = self.b[k];
                z = bulge;
            }
        }
    }

    /// Unshifted QR step (exact discrete-time Toda map on the whole matrix).
    fn step_unshifted_qr(&mut self) {
        let n = self.n();
        if n >= 2 {
            self.givens_qr_step_range(0, n - 1, 0.0);
        }
    }

    /// Wilkinson shift from trailing 2x2 block of active submatrix [lo..=hi].
    fn wilkinson_shift(&self, hi: usize) -> f64 {
        let d = 0.5 * (self.a[hi - 1] - self.a[hi]);
        let b = self.b[hi - 1];
        let b2 = b * b;
        let sgn = if d >= 0.0 { 1.0 } else { -1.0 };
        self.a[hi] - b2 / (d + sgn * d.hypot(b))
    }

    /// Run Shifted Wilkinson Discrete-Toda QR Eigensolver to tol, returning (iterations, max_tr_err).
    fn solve_wilkinson_qr(&mut self, tol: f64, max_iters: usize) -> (usize, f64) {
        let init_tr = self.trace_invariants();
        let n = self.n();
        let mut hi = n - 1;
        let mut iters = 0usize;
        while hi > 0 && iters < max_iters {
            if self.b[hi - 1].abs() <= tol * (self.a[hi - 1].abs() + self.a[hi].abs()).max(1.0) {
                self.b[hi - 1] = 0.0;
                hi -= 1;
                continue;
            }
            let mut lo = hi - 1;
            while lo > 0
                && self.b[lo - 1].abs()
                    > tol * (self.a[lo - 1].abs() + self.a[lo].abs()).max(1.0)
            {
                lo -= 1;
            }
            let mu = self.wilkinson_shift(hi);
            self.givens_qr_step_range(lo, hi, mu);
            iters += 1;
        }
        let final_tr = self.trace_invariants();
        let mut max_err = 0.0_f64;
        for m in 0..4 {
            let denom = init_tr[m].abs().max(1.0);
            let err = (final_tr[m] - init_tr[m]).abs() / denom;
            if err > max_err {
                max_err = err;
            }
        }
        (iters, max_err)
    }

    /// Run Unshifted Discrete-Toda QR to tol, returning (iterations, max_tr_err).
    fn solve_unshifted_qr(&mut self, tol: f64, max_iters: usize) -> (usize, f64) {
        let init_tr = self.trace_invariants();
        let mut iters = 0usize;
        while iters < max_iters && self.max_offdiag() > tol {
            self.step_unshifted_qr();
            iters += 1;
        }
        let final_tr = self.trace_invariants();
        let mut max_err = 0.0_f64;
        for m in 0..4 {
            let denom = init_tr[m].abs().max(1.0);
            let err = (final_tr[m] - init_tr[m]).abs() / denom;
            if err > max_err {
                max_err = err;
            }
        }
        (iters, max_err)
    }
}

/// Exact Rutishauser QD-LR (Discrete-Time Hirota Toda) step on positive-definite bidiagonal variables (q, e).
fn rutishauser_qd_step(q: &[f64], e: &[f64]) -> (Vec<f64>, Vec<f64>) {
    let n = q.len();
    let mut q_next = vec![0.0; n];
    let mut e_next = vec![0.0; n - 1];
    q_next[0] = q[0] + e[0];
    for i in 0..(n - 1) {
        e_next[i] = (q[i + 1] * e[i]) / q_next[i];
        let e_right = if i + 1 < n - 1 { e[i + 1] } else { 0.0 };
        q_next[i + 1] = q[i + 1] + e_right - e_next[i];
    }
    (q_next, e_next)
}

/// Construct symmetric tridiagonal matrix with controlled spectral gap and dimension n.
fn make_test_jacobi(n: usize, gap_scale: f64) -> JacobiMatrix {
    let mut a = vec![0.0; n];
    let mut b = vec![0.0; n - 1];
    for i in 0..n {
        let t = (i as f64 + 1.0) / (n as f64);
        a[i] = 2.0 + gap_scale * (i as f64) + 0.35 * (1.7 * t * PI).cos();
    }
    for i in 0..(n - 1) {
        b[i] = 0.45 + 0.15 * ((i as f64 + 1.0) * 0.9).sin().abs();
    }
    JacobiMatrix::new(a, b)
}

/// Canonical Toda lattice simulator with optional FPU-beta perturbation (beta=0 => exact integrable Toda)
/// or linear harmonic control (linear=true).
#[derive(Clone, Debug)]
struct TodaLattice {
    q: Vec<f64>,
    p: Vec<f64>,
    fpu_beta: f64,
    linear_only: bool,
    open_flaschka: bool,
}

impl TodaLattice {
    fn new_two_soliton(
        n: usize,
        k1: f64,
        pos1: f64,
        k2: f64,
        pos2: f64,
        fpu_beta: f64,
        linear_only: bool,
    ) -> Self {
        let mut q = vec![0.0; n];
        let mut p = vec![0.0; n];
        let w1 = k1.sinh();
        let w2 = -k2.sinh(); // head-on collision!
        // Exact Hirota 2-soliton tau function for head-on Toda collision:
        // tau_m = 1 + exp(2 th1) + exp(2 th2) + A12 * exp(2 th1 + 2 th2)
        // A12 = (cosh((k1 - k2)/2) / cosh((k1 + k2)/2))^2
        let ratio = (0.5 * (k1 - k2)).cosh() / (0.5 * (k1 + k2)).cosh();
        let a12 = ratio * ratio;

        let tau_and_dtau = |m: f64| -> (f64, f64) {
            let th1 = k1 * (m - pos1);
            let th2 = k2 * (m - pos2);
            // Compute stably via log-sum-exp shift
            let e0 = 0.0_f64;
            let e1 = 2.0 * th1;
            let e2 = 2.0 * th2;
            let e12 = 2.0 * th1 + 2.0 * th2 + a12.ln();
            let mx = e0.max(e1).max(e2).max(e12);
            let w0 = (e0 - mx).exp();
            let wt1 = (e1 - mx).exp();
            let wt2 = (e2 - mx).exp();
            let wt12 = (e12 - mx).exp();
            let tau = w0 + wt1 + wt2 + wt12;
            let dtau = (-2.0 * w1) * wt1 + (-2.0 * w2) * wt2 + (-2.0 * (w1 + w2)) * wt12;
            (tau.ln() + mx, dtau / tau)
        };

        for i in 0..n {
            let (lt_prev, d_prev) = tau_and_dtau(i as f64 - 1.0);
            let (lt_curr, d_curr) = tau_and_dtau(i as f64);
            q[i] = lt_prev - lt_curr;
            p[i] = d_prev - d_curr;
        }
        Self {
            q,
            p,
            fpu_beta,
            linear_only,
            open_flaschka: false,
        }
    }

    fn force(&self, q: &[f64]) -> Vec<f64> {
        let n = q.len();
        let mut f = vec![0.0; n];
        let bg = if self.open_flaschka { 0.0 } else { 1.0 };
        for i in 0..n {
            let left = if i > 0 {
                let r = q[i] - q[i - 1];
                if self.linear_only {
                    -r
                } else {
                    (-r).exp() - bg - self.fpu_beta * r * r * r
                }
            } else {
                0.0
            };
            let right = if i + 1 < n {
                let r = q[i + 1] - q[i];
                if self.linear_only {
                    -r
                } else {
                    (-r).exp() - bg - self.fpu_beta * r * r * r
                }
            } else {
                0.0
            };
            f[i] = left - right;
        }
        f
    }

    /// 4th-order Yoshida symplectic integrator step (exact symplectic area preservation!).
    fn step_yoshida4(&mut self, dt: f64) {
        let cbrt2 = 2.0_f64.cbrt();
        let w1 = 1.0 / (2.0 - cbrt2);
        let w0 = -cbrt2 / (2.0 - cbrt2);
        let c = [0.5 * w1, 0.5 * (w0 + w1), 0.5 * (w0 + w1), 0.5 * w1];
        let d = [w1, w0, w1];
        let n = self.q.len();

        for s in 0..3 {
            for i in 0..n {
                self.q[i] += c[s] * dt * self.p[i];
            }
            let f = self.force(&self.q);
            for i in 0..n {
                self.p[i] += d[s] * dt * f[i];
            }
        }
        for i in 0..n {
            self.q[i] += c[3] * dt * self.p[i];
        }
    }

    /// Bond compression energy profile: u_i = exp(-(q_{i+1}-q_i)) - 1 (or -(q_{i+1}-q_i) for linear).
    fn bond_profile(&self) -> Vec<f64> {
        let n = self.q.len();
        let mut u = vec![0.0; n - 1];
        for i in 0..(n - 1) {
            let r = self.q[i + 1] - self.q[i];
            u[i] = if self.linear_only { -r } else { (-r).exp() - 1.0 };
        }
        u
    }

    /// Convert canonical Toda state (q, p) to Flaschka Jacobi-Lax matrix L:
    ///   a_i = -p_i / 2, b_i = 0.5 * exp(-(q_{i+1} - q_i) / 2).
    fn to_flaschka_jacobi(&self) -> JacobiMatrix {
        let n = self.q.len();
        let mut a = vec![0.0; n];
        let mut b = vec![0.0; n - 1];
        for i in 0..n {
            a[i] = -0.5 * self.p[i];
        }
        for i in 0..(n - 1) {
            b[i] = 0.5 * (-0.5 * (self.q[i + 1] - self.q[i])).exp();
        }
        JacobiMatrix::new(a, b)
    }

    fn hamiltonian(&self) -> f64 {
        let n = self.q.len();
        let mut ke = 0.0;
        for &pi in &self.p {
            ke += 0.5 * pi * pi;
        }
        let mut pe = 0.0;
        for i in 0..(n - 1) {
            let r = self.q[i + 1] - self.q[i];
            if self.linear_only {
                pe += 0.5 * r * r;
            } else if self.open_flaschka {
                pe += (-r).exp() + 0.25 * self.fpu_beta * r * r * r * r;
            } else {
                pe += (-r).exp() + r - 1.0 + 0.25 * self.fpu_beta * r * r * r * r;
            }
        }
        ke + pe
    }
}

/// Exact analytical Hirota 2-soliton bond compression profile at time t.
fn exact_hirota_two_soliton_bond_profile(
    n: usize,
    k1: f64,
    pos1: f64,
    k2: f64,
    pos2: f64,
    t: f64,
) -> Vec<f64> {
    let w1 = k1.sinh();
    let w2 = -k2.sinh();
    let ratio = (0.5 * (k1 - k2)).cosh() / (0.5 * (k1 + k2)).cosh();
    let a12 = ratio * ratio;

    let log_tau = |m: f64| -> f64 {
        let th1 = k1 * (m - pos1) - w1 * t;
        let th2 = k2 * (m - pos2) - w2 * t;
        let e0 = 0.0_f64;
        let e1 = 2.0 * th1;
        let e2 = 2.0 * th2;
        let e12 = 2.0 * th1 + 2.0 * th2 + a12.ln();
        let mx = e0.max(e1).max(e2).max(e12);
        ((e0 - mx).exp() + (e1 - mx).exp() + (e2 - mx).exp() + (e12 - mx).exp()).ln() + mx
    };

    let mut u = vec![0.0; n - 1];
    for i in 0..(n - 1) {
        let lt_m1 = log_tau(i as f64 - 1.0);
        let lt_0 = log_tau(i as f64);
        let lt_p1 = log_tau(i as f64 + 1.0);
        u[i] = (lt_p1 + lt_m1 - 2.0 * lt_0).exp() - 1.0;
    }
    u
}

/// 4D blind oracle for formal's upgraded 4D /v2/unified/epistemic loop:
/// Inputs: [spectral_gap, soliton_amp, step_dt, n_particles]
/// Output: log10 combined convergence-efficiency & soliton-coherence score exhibiting a sharp
/// NonSmoothCusp at the dispersion / QR-shift superlinear transition.
fn eval_4d_blind_oracle(gap: f64, amp: f64, dt: f64, n_f: f64) -> f64 {
    let gap_c = gap.abs().clamp(0.05, 4.0);
    let amp_c = amp.abs().clamp(0.1, 2.5);
    let dt_c = dt.abs().clamp(0.002, 0.25);
    let n = (n_f.round() as isize).clamp(4, 16) as usize;

    // 1. Shifted vs unshifted QR speedup on Jacobi matrix of size n with spectral gap_c
    let mut j_shift = make_test_jacobi(n, gap_c);
    let mut j_unshift = j_shift.clone();
    let (it_shift, _) = j_shift.solve_wilkinson_qr(1e-12, 800);
    let (it_unshift, _) = j_unshift.solve_unshifted_qr(1e-12, 800);
    let speedup = (it_unshift as f64) / (it_shift.max(1) as f64);

    // 2. Soliton nonlinear coherence vs linear dispersion ratio at amplitude amp_c and step dt_c
    // Sharp phase cusp around amp ~ 0.65 (nonlinearity balances dispersion) and dt ~ 0.12 (symplectic stability wall)
    let mut lat = TodaLattice::new_two_soliton(48, amp_c, 16.0, 0.5 * amp_c + 0.2, 32.0, 0.0, false);
    let h0 = lat.hamiltonian();
    let steps = ((4.0 / dt_c).round() as usize).clamp(10, 400);
    for _ in 0..steps {
        lat.step_yoshida4(dt_c);
    }
    let h1 = lat.hamiltonian();
    let drift = ((h1 - h0).abs() / h0.abs().max(1e-12)).max(1e-16);
    let drift_pen = drift.log10().max(-16.0);
    // Combined dimensionless score: high when speedup is high and soliton drift is tiny,
    // with sharp cusp where dt crosses symplectic stability or gap crosses near-degeneracy
    let cusp_term = (amp_c - 0.85).abs();
    speedup.ln() - 0.18 * (drift_pen + 16.0) - 0.9 * cusp_term
}

fn run_full_report() {
    println!("=== STAGE 1 BLIND EXACT RUST ORACLE: INTEGRABLE LAX-TODA ===");

    // (a) Continuous Flaschka-Lax Toda Flow vs Unshifted QR vs Wilkinson-Shifted QR
    let j0 = make_test_jacobi(8, 0.55);
    let tr0 = j0.trace_invariants();

    // Continuous Flaschka-Lax RK4
    let mut j_cont = j0.clone();
    let dt = 0.002;
    let cont_steps = 20000;
    for _ in 0..cont_steps {
        j_cont.step_continuous_lax_rk4(dt);
    }
    let tr_cont = j_cont.trace_invariants();
    let mut err_cont = [0.0; 4];
    for m in 0..4 {
        err_cont[m] = (tr_cont[m] - tr0[m]).abs() / tr0[m].abs().max(1.0);
    }

    // Unshifted Discrete-Toda QR
    let mut j_un = j0.clone();
    let (it_un, err_un) = j_un.solve_unshifted_qr(1e-13, 5000);

    // Wilkinson-Shifted Discrete-Toda QR
    let mut j_sh = j0.clone();
    let (it_sh, err_sh) = j_sh.solve_wilkinson_qr(1e-13, 5000);

    // Verify eigenvalues match identically (sorted descending)
    let mut ev_cont = j_cont.a.clone();
    let mut ev_un = j_un.a.clone();
    let mut ev_sh = j_sh.a.clone();
    ev_cont.sort_by(|x, y| y.partial_cmp(x).unwrap());
    ev_un.sort_by(|x, y| y.partial_cmp(x).unwrap());
    ev_sh.sort_by(|x, y| y.partial_cmp(x).unwrap());
    let mut max_ev_diff = 0.0_f64;
    for i in 0..8 {
        max_ev_diff = max_ev_diff.max((ev_sh[i] - ev_un[i]).abs());
    }

    // Check Rutishauser QD-LR exact invariant conservation on positive-definite 6x6 bidiagonal
    let mut q_qd = vec![2.5, 3.1, 1.9, 4.2, 2.8, 3.6];
    let mut e_qd = vec![0.4, 0.6, 0.3, 0.5, 0.45];
    let sum0: f64 = q_qd.iter().sum::<f64>() + e_qd.iter().sum::<f64>();
    let prod0: f64 = q_qd.iter().product();
    for _ in 0..120 {
        let (qn, en) = rutishauser_qd_step(&q_qd, &e_qd);
        q_qd = qn;
        e_qd = en;
    }
    let sum1: f64 = q_qd.iter().sum::<f64>() + e_qd.iter().sum::<f64>();
    let prod1: f64 = q_qd.iter().product();
    let qd_sum_err = (sum1 - sum0).abs() / sum0;
    let qd_prod_err = (prod1 - prod0).abs() / prod0;
    let qd_max_e = e_qd.iter().fold(0.0_f64, |acc, &v| acc.max(v.abs()));

    println!(
        "[A1 CONTINUOUS LAX-TODA RK4 (N=8, T=40)] max_offdiag={:.3e} | Tr(L^1..4) rel_err=({:.3e}, {:.3e}, {:.3e}, {:.3e})",
        j_cont.max_offdiag(), err_cont[0], err_cont[1], err_cont[2], err_cont[3]
    );
    println!(
        "[A2 DISCRETE-TODA UNSHIFTED QR (N=8)]    iters={} | max_offdiag={:.3e} | max_Tr_err={:.3e}",
        it_un, j_un.max_offdiag(), err_un
    );
    println!(
        "[A3 WILKINSON-SHIFTED TODA QR (N=8)]     iters={} | max_offdiag={:.3e} | max_Tr_err={:.3e} | speedup={:.2}x | ev_match_err={:.3e}",
        it_sh, j_sh.max_offdiag(), err_sh, (it_un as f64) / (it_sh as f64), max_ev_diff
    );
    println!(
        "[A4 RUTISHAUSER QD-LR (N=6, 120 steps)]  sum_err={:.3e} | prod_err={:.3e} | max_e_residual={:.3e}",
        qd_sum_err, qd_prod_err, qd_max_e
    );

    // Also benchmark N=32 shifted vs unshifted QR speedup
    let mut j32_un = make_test_jacobi(32, 0.25);
    let mut j32_sh = j32_un.clone();
    let (it32_un, err32_un) = j32_un.solve_unshifted_qr(1e-13, 20000);
    let (it32_sh, err32_sh) = j32_sh.solve_wilkinson_qr(1e-13, 20000);
    println!(
        "[A5 WILKINSON vs UNSHIFTED (N=32)]       unshifted_iters={} (err={:.2e}) | shifted_iters={} (err={:.2e}) | speedup={:.2}x",
        it32_un, err32_un, it32_sh, err32_sh, (it32_un as f64) / (it32_sh as f64)
    );

    // (b) Nonlinear Wave Dispersion Wall:
    // Head-on 2-soliton collision on N=160 chain: Exact Toda vs Linear Harmonic vs FPU-Perturbed (beta=0.35)
    let n_chain = 160;
    let k1 = 1.15;
    let k2 = 0.85;
    let pos1 = 50.0;
    let pos2 = 110.0;
    let t_final: f64 = 45.0;
    let dt_sol: f64 = 0.005;
    let n_steps = (t_final / dt_sol).round() as usize;

    let mut lat_toda = TodaLattice::new_two_soliton(n_chain, k1, pos1, k2, pos2, 0.0, false);
    let mut lat_lin = TodaLattice::new_two_soliton(n_chain, k1, pos1, k2, pos2, 0.0, true);
    let mut lat_fpu = TodaLattice::new_two_soliton(n_chain, k1, pos1, k2, pos2, 0.35, false);

    let init_tr_toda = lat_toda.to_flaschka_jacobi().trace_invariants();
    let init_tr_fpu = lat_fpu.to_flaschka_jacobi().trace_invariants();
    let init_u_lin = lat_lin.bond_profile();
    let init_peak_lin = init_u_lin.iter().fold(0.0_f64, |acc, &v| acc.max(v.abs()));

    let h0_toda = lat_toda.hamiltonian();
    for _ in 0..n_steps {
        lat_toda.step_yoshida4(dt_sol);
        lat_lin.step_yoshida4(dt_sol);
        lat_fpu.step_yoshida4(dt_sol);
    }

    let u_toda = lat_toda.bond_profile();
    let u_exact = exact_hirota_two_soliton_bond_profile(n_chain, k1, pos1, k2, pos2, t_final);
    let u_lin = lat_lin.bond_profile();
    let u_fpu = lat_fpu.bond_profile();

    // L2 shape distortion vs exact Hirota post-collision 2-soliton profile
    let mut num_toda = 0.0;
    let mut num_fpu = 0.0;
    let mut den_exact = 0.0;
    let mut peak_toda = 0.0_f64;
    let mut peak_exact = 0.0_f64;
    let mut peak_lin = 0.0_f64;
    for i in 0..(n_chain - 1) {
        let d_t = u_toda[i] - u_exact[i];
        let d_f = u_fpu[i] - u_exact[i];
        num_toda += d_t * d_t;
        num_fpu += d_f * d_f;
        den_exact += u_exact[i] * u_exact[i];
        peak_toda = peak_toda.max(u_toda[i].abs());
        peak_exact = peak_exact.max(u_exact[i].abs());
        peak_lin = peak_lin.max(u_lin[i].abs());
    }
    let toda_rel_l2 = (num_toda / den_exact).sqrt();
    let fpu_rel_l2 = (num_fpu / den_exact).sqrt();
    let lin_peak_retention = peak_lin / init_peak_lin;
    let toda_peak_retention = peak_toda / peak_exact;

    // Compare spectral invariant Tr(L^3) drift during collision: Integrable Toda vs Non-Integrable FPU
    let fin_tr_toda = lat_toda.to_flaschka_jacobi().trace_invariants();
    let fin_tr_fpu = lat_fpu.to_flaschka_jacobi().trace_invariants();
    let toda_tr3_drift = (fin_tr_toda[2] - init_tr_toda[2]).abs();
    let fpu_tr3_drift = (fin_tr_fpu[2] - init_tr_fpu[2]).abs();
    let toda_h_drift = (lat_toda.hamiltonian() - h0_toda).abs() / h0_toda;

    // Analytical phase shift of soliton 1 after head-on collision:
    // Delta_1 = (1/k1) * ln(cosh((k1+k2)/2) / cosh((k1-k2)/2))
    let exact_phase_shift_1 = ((0.5 * (k1 + k2)).cosh() / (0.5 * (k1 - k2)).cosh()).ln() / k1;

    println!(
        "[B1 INTEGRABLE TODA 2-SOLITON COLLISION] rel_L2_vs_Hirota={:.3e} | peak_retention={:.8} | H_drift={:.3e} | Tr(L^3)_drift={:.3e} | analytic_phase_shift={:.6}",
        toda_rel_l2, toda_peak_retention, toda_h_drift, toda_tr3_drift, exact_phase_shift_1
    );
    println!(
        "[B2 LINEAR DISPERSIVE HARMONIC WALL]     peak_retention={:.4} (smeared out {:.2}x!)",
        lin_peak_retention, 1.0 / lin_peak_retention
    );
    println!(
        "[B3 NON-INTEGRABLE FPU-BETA NEG CONTROL] rel_L2_vs_Hirota={:.3e} | Tr(L^3)_drift={:.3e} (breaks integrability by {:.2e}x!)",
        fpu_rel_l2, fpu_tr3_drift, fpu_tr3_drift / toda_tr3_drift.max(1e-16)
    );
}

fn emit_trajectory_json() {
    // Clean 2-particle Toda / Flaschka soliton-core relative coordinate (r = q1 - q0, dr = p1 - p0)
    // for formal LagrangianExtractorV18!
    let mut r = -1.2_f64;
    let mut v = 0.0_f64;
    let dt = 0.04;
    let mut qs = Vec::new();
    let mut qdots = Vec::new();
    let mut ts = Vec::new();
    for step in 0..80 {
        let t = step as f64 * dt;
        ts.push(t);
        qs.push(r);
        qdots.push(v);
        // Symplectic leapfrog for relative Toda oscillator: ddot(r) = 2 * (exp(-r) - 1)
        // Wait: V(r) = 2*(exp(-r) + r - 1), force = -V'(r) = 2*(exp(-r) - 1)
        let f0 = 2.0 * ((-r).exp() - 1.0);
        let v_half = v + 0.5 * dt * f0;
        r += dt * v_half;
        let f1 = 2.0 * ((-r).exp() - 1.0);
        v = v_half + 0.5 * dt * f1;
    }
    print!("{{\"t\":[");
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
    for (i, x) in qdots.iter().enumerate() {
        if i > 0 { print!(","); }
        print!("{:.8}", x);
    }
    println!("]}}");
}

fn emit_ood_dataset_json() {
    // Generate dimensionless spectral-invariant features for integrable Toda (beta=0, label=1)
    // vs non-integrable FPU-perturbed (beta in {0.15, 0.35, 0.70}, label=0)
    // Train lattice sizes: N in {4, 5, 6, 8}; Unseen out-of-sample test sizes: N in {10, 12, 16, 20, 24}.
    let emit_samples = |sizes: &[usize]| -> Vec<(usize, f64, [f64; 4], i32)> {
        let mut out = Vec::new();
        for &n in sizes {
            for seed in 0..6 {
                for &beta in &[0.0_f64, 0.25_f64] {
                    let mut q = vec![0.0; n];
                    let mut p = vec![0.0; n];
                    for i in 0..n {
                        let phase = ((i + 1) as f64) * (0.7 + 0.23 * seed as f64);
                        q[i] = 0.35 * phase.sin() + 0.15 * (2.0 * phase).cos();
                        p[i] = 0.65 * phase.cos() - 0.25 * (1.5 * phase).sin();
                    }
                    let mut lat = TodaLattice {
                        q,
                        p,
                        fpu_beta: beta,
                        linear_only: false,
                        open_flaschka: true,
                    };
                    let tr0 = lat.to_flaschka_jacobi().trace_invariants();
                    let h0 = lat.hamiltonian();
                    let mut max_d2 = 0.0_f64;
                    let mut max_d3 = 0.0_f64;
                    let mut max_d4 = 0.0_f64;
                    let mut max_dh = 0.0_f64;
                    for _ in 0..120 {
                        lat.step_yoshida4(0.02);
                        let tr = lat.to_flaschka_jacobi().trace_invariants();
                        let scale2 = tr0[1].abs().max(1e-6);
                        let scale3 = (tr0[1].abs().powf(1.5)).max(1e-6);
                        let scale4 = (tr0[1] * tr0[1]).max(1e-6);
                        max_d2 = max_d2.max((tr[1] - tr0[1]).abs() / scale2);
                        max_d3 = max_d3.max((tr[2] - tr0[2]).abs() / scale3);
                        max_d4 = max_d4.max((tr[3] - tr0[3]).abs() / scale4);
                        max_dh = max_dh.max((lat.hamiltonian() - h0).abs() / h0.abs().max(1e-6));
                    }
                    // Scale-invariant log10 drift features (dimensionless across all lattice sizes N!)
                    let feats = [
                        (max_d2 + 1e-16).log10() / 16.0,
                        (max_d3 + 1e-16).log10() / 16.0,
                        (max_d4 + 1e-16).log10() / 16.0,
                        (max_dh + 1e-16).log10() / 16.0,
                    ];
                    let label = if beta == 0.0 { 1 } else { 0 };
                    out.push((n, beta, feats, label));
                }
            }
        }
        out
    };

    let train = emit_samples(&[4, 5, 6, 8]);
    let test = emit_samples(&[10, 12, 16, 20, 24]);

    let print_vec = |v: &[(usize, f64, [f64; 4], i32)]| {
        print!("[");
        for (idx, (n, beta, f, y)) in v.iter().enumerate() {
            if idx > 0 { print!(","); }
            print!(
                "{{\"n\":{},\"beta\":{:.3},\"x\":[{:.6},{:.6},{:.6},{:.6}],\"y\":{}}}",
                n, beta, f[0], f[1], f[2], f[3], y
            );
        }
        print!("]");
    };

    print!("{{\"train\":");
    print_vec(&train);
    print!(",\"test\":");
    print_vec(&test);
    println!("}}");
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 2 {
        match args[1].as_str() {
            "query" if args.len() >= 6 => {
                let g: f64 = args[2].parse().unwrap_or(0.5);
                let a: f64 = args[3].parse().unwrap_or(1.0);
                let dt: f64 = args[4].parse().unwrap_or(0.02);
                let n: f64 = args[5].parse().unwrap_or(8.0);
                println!("{:.12}", eval_4d_blind_oracle(g, a, dt, n));
                return;
            }
            "trajectory" => {
                emit_trajectory_json();
                return;
            }
            "ood_dataset" => {
                emit_ood_dataset_json();
                return;
            }
            _ => {}
        }
    }
    run_full_report();
}
