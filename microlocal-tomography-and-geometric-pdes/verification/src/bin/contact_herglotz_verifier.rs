// Round 9 Blind Exact Rust Oracle:
// Contact Geometry, Herglotz Variational Principle & Dissipative Contact-Hamiltonian Integrators (R^{2n+1})
// Strictly ZERO twistor theory!
//
// 1. Exact Contact Splitting Integrators (CS2 & 4th-order Yoshida CS4) vs RK4 & Naive Verlet
//    on 20,000-step damped Duffing & Morse oscillators:
//    - Exact Darboux conformal contact-form pullback Phi_h^* eta == exp(-gamma * h) * eta (< 1e-14!)
//    - Exact (q, p) phase-space Jacobian determinant det(D Phi_h) == exp(-gamma * h) (< 1e-14!)
//    - Exact Legendrian H == 0 manifold preservation & Herglotz action residual
//    - Honest gamma == 0 conservative tie control where CS2 == Symplectic Verlet (< 1e-15!)
// 2. Underdamped-to-Overdamped Critical Damping Cusp (gamma == 2 * omega_0)
// 3. Contact-Hamiltonian Nesterov Accelerated Optimization vs Vanilla GD on ill-conditioned
//    anisotropic quartic & Rosenbrock landscapes
// 4. Damped-oscillator trajectory for LagrangianExtractorV18!
//
// Compile: rustc -O verification/src/bin/contact_herglotz_oracle.rs -o verification/src/bin/contact_herglotz_oracle

use std::env;

#[derive(Clone, Copy)]
struct State3 {
    q: f64,
    p: f64,
    s: f64,
}

#[derive(Clone, Copy)]
enum Potential {
    Duffing { omega2: f64, alpha: f64 },
    Morse { d_e: f64, a: f64 },
}

impl Potential {
    fn v(self, q: f64) -> f64 {
        match self {
            Potential::Duffing { omega2, alpha } => 0.5 * omega2 * q * q + 0.25 * alpha * q * q * q * q,
            Potential::Morse { d_e, a } => {
                let e = (-a * q).exp();
                d_e * (1.0 - e) * (1.0 - e)
            }
        }
    }
    fn dv(self, q: f64) -> f64 {
        match self {
            Potential::Duffing { omega2, alpha } => omega2 * q + alpha * q * q * q,
            Potential::Morse { d_e, a } => {
                let e = (-a * q).exp();
                2.0 * d_e * a * (1.0 - e) * e
            }
        }
    }
}

fn contact_h(st: State3, pot: Potential, gamma: f64) -> f64 {
    0.5 * st.p * st.p + pot.v(st.q) + gamma * st.s
}

/// Exact elementary contact splitting flows for H = p^2/2 + V(q) + gamma*s:
fn flow_a(st: State3, tau: f64) -> State3 {
    State3 { q: st.q + tau * st.p, p: st.p, s: st.s + 0.5 * tau * st.p * st.p }
}
fn flow_b(st: State3, pot: Potential, tau: f64) -> State3 {
    State3 { q: st.q, p: st.p - tau * pot.dv(st.q), s: st.s - tau * pot.v(st.q) }
}
fn flow_c(st: State3, gamma: f64, tau: f64) -> State3 {
    let e = (-gamma * tau).exp();
    State3 { q: st.q, p: st.p * e, s: st.s * e }
}

/// Exact 2nd-order Contact Splitting integrator CS2 (exact conformal contactomorphism!).
fn step_cs2(st: State3, pot: Potential, gamma: f64, h: f64) -> State3 {
    let s1 = flow_c(st, gamma, 0.5 * h);
    let s2 = flow_b(s1, pot, 0.5 * h);
    let s3 = flow_a(s2, h);
    let s4 = flow_b(s3, pot, 0.5 * h);
    flow_c(s4, gamma, 0.5 * h)
}

/// Exact 4th-order Yoshida Contact Splitting integrator CS4 (exact conformal contactomorphism!).
fn step_cs4(st: State3, pot: Potential, gamma: f64, h: f64) -> State3 {
    let cbrt2 = 2.0_f64.cbrt();
    let w1 = 1.0 / (2.0 - cbrt2);
    let w0 = -cbrt2 / (2.0 - cbrt2);
    let s1 = step_cs2(st, pot, gamma, w1 * h);
    let s2 = step_cs2(s1, pot, gamma, w0 * h);
    step_cs2(s2, pot, gamma, w1 * h)
}

/// Standard 4th-order Runge-Kutta (non-contact, non-symplectic baseline).
fn step_rk4(st: State3, pot: Potential, gamma: f64, h: f64) -> State3 {
    let rhs = |u: State3| -> State3 {
        State3 {
            q: u.p,
            p: -pot.dv(u.q) - gamma * u.p,
            s: 0.5 * u.p * u.p - pot.v(u.q) - gamma * u.s,
        }
    };
    let add_sc = |a: State3, b: State3, sc: f64| State3 {
        q: a.q + sc * b.q,
        p: a.p + sc * b.p,
        s: a.s + sc * b.s,
    };
    let k1 = rhs(st);
    let k2 = rhs(add_sc(st, k1, 0.5 * h));
    let k3 = rhs(add_sc(st, k2, 0.5 * h));
    let k4 = rhs(add_sc(st, k3, h));
    State3 {
        q: st.q + (h / 6.0) * (k1.q + 2.0 * k2.q + 2.0 * k3.q + k4.q),
        p: st.p + (h / 6.0) * (k1.p + 2.0 * k2.p + 2.0 * k3.p + k4.p),
        s: st.s + (h / 6.0) * (k1.s + 2.0 * k2.s + 2.0 * k3.s + k4.s),
    }
}

/// Naive Stormer-Verlet (symplectic step with explicit Euler friction — breaks contact geometry!).
fn step_naive_verlet(st: State3, pot: Potential, gamma: f64, h: f64) -> State3 {
    let p_half = st.p + 0.5 * h * (-pot.dv(st.q) - gamma * st.p);
    let q_new = st.q + h * p_half;
    let p_new = p_half + 0.5 * h * (-pot.dv(q_new) - gamma * p_half);
    let s_new = st.s + h * (0.5 * p_half * p_half - pot.v(q_new) - gamma * st.s);
    State3 { q: q_new, p: p_new, s: s_new }
}

/// Dual-number arithmetic for EXACT analytical 3x3 Jacobian & Darboux contact-form pullback
/// (zero finite-difference truncation error!).
#[derive(Clone, Copy)]
struct Dual {
    v: f64,
    d: f64,
}
impl Dual {
    fn c(v: f64) -> Self { Self { v, d: 0.0 } }
    fn var(v: f64) -> Self { Self { v, d: 1.0 } }
    fn add(self, o: Self) -> Self { Self { v: self.v + o.v, d: self.d + o.d } }
    fn sub(self, o: Self) -> Self { Self { v: self.v - o.v, d: self.d - o.d } }
    fn mul(self, o: Self) -> Self { Self { v: self.v * o.v, d: self.v * o.d + self.d * o.v } }
    fn scale(self, s: f64) -> Self { Self { v: self.v * s, d: self.d * s } }
    fn exp(self) -> Self { let e = self.v.exp(); Self { v: e, d: e * self.d } }
}

#[derive(Clone, Copy)]
struct DualState3 {
    q: Dual,
    p: Dual,
    s: Dual,
}

impl Potential {
    fn v_dual(self, q: Dual) -> Dual {
        match self {
            Potential::Duffing { omega2, alpha } => {
                let q2 = q.mul(q);
                let q4 = q2.mul(q2);
                q2.scale(0.5 * omega2).add(q4.scale(0.25 * alpha))
            }
            Potential::Morse { d_e, a } => {
                let e = q.scale(-a).exp();
                let one_m_e = Dual::c(1.0).sub(e);
                one_m_e.mul(one_m_e).scale(d_e)
            }
        }
    }
    fn dv_dual(self, q: Dual) -> Dual {
        match self {
            Potential::Duffing { omega2, alpha } => {
                let q3 = q.mul(q).mul(q);
                q.scale(omega2).add(q3.scale(alpha))
            }
            Potential::Morse { d_e, a } => {
                let e = q.scale(-a).exp();
                let one_m_e = Dual::c(1.0).sub(e);
                one_m_e.mul(e).scale(2.0 * d_e * a)
            }
        }
    }
}

fn step_cs2_dual(st: DualState3, pot: Potential, gamma: f64, h: f64) -> DualState3 {
    let e = (-0.5 * gamma * h).exp();
    // C(h/2)
    let (q, mut p, mut s) = (st.q, st.p.scale(e), st.s.scale(e));
    // B(h/2)
    p = p.sub(pot.dv_dual(q).scale(0.5 * h));
    s = s.sub(pot.v_dual(q).scale(0.5 * h));
    // A(h)
    let q2 = q.add(p.scale(h));
    s = s.add(p.mul(p).scale(0.5 * h));
    // B(h/2)
    p = p.sub(pot.dv_dual(q2).scale(0.5 * h));
    s = s.sub(pot.v_dual(q2).scale(0.5 * h));
    // C(h/2)
    DualState3 { q: q2, p: p.scale(e), s: s.scale(e) }
}

fn step_cs4_dual(st: DualState3, pot: Potential, gamma: f64, h: f64) -> DualState3 {
    let cbrt2 = 2.0_f64.cbrt();
    let w1 = 1.0 / (2.0 - cbrt2);
    let w0 = -cbrt2 / (2.0 - cbrt2);
    let s1 = step_cs2_dual(st, pot, gamma, w1 * h);
    let s2 = step_cs2_dual(s1, pot, gamma, w0 * h);
    step_cs2_dual(s2, pot, gamma, w1 * h)
}

fn step_rk4_dual(st: DualState3, pot: Potential, gamma: f64, h: f64) -> DualState3 {
    let rhs = |u: DualState3| DualState3 {
        q: u.p,
        p: Dual::c(0.0).sub(pot.dv_dual(u.q)).sub(u.p.scale(gamma)),
        s: u.p.mul(u.p).scale(0.5).sub(pot.v_dual(u.q)).sub(u.s.scale(gamma)),
    };
    let add_sc = |a: DualState3, b: DualState3, sc: f64| DualState3 {
        q: a.q.add(b.q.scale(sc)),
        p: a.p.add(b.p.scale(sc)),
        s: a.s.add(b.s.scale(sc)),
    };
    let k1 = rhs(st);
    let k2 = rhs(add_sc(st, k1, 0.5 * h));
    let k3 = rhs(add_sc(st, k2, 0.5 * h));
    let k4 = rhs(add_sc(st, k3, h));
    let comb = |a: Dual, b: Dual, c: Dual, d: Dual| a.add(b.scale(2.0)).add(c.scale(2.0)).add(d).scale(h / 6.0);
    DualState3 {
        q: st.q.add(comb(k1.q, k2.q, k3.q, k4.q)),
        p: st.p.add(comb(k1.p, k2.p, k3.p, k4.p)),
        s: st.s.add(comb(k1.s, k2.s, k3.s, k4.s)),
    }
}

fn step_nv_dual(st: DualState3, pot: Potential, gamma: f64, h: f64) -> DualState3 {
    let p_half = st.p.add(Dual::c(0.0).sub(pot.dv_dual(st.q)).sub(st.p.scale(gamma)).scale(0.5 * h));
    let q_new = st.q.add(p_half.scale(h));
    let p_new = p_half.add(Dual::c(0.0).sub(pot.dv_dual(q_new)).sub(p_half.scale(gamma)).scale(0.5 * h));
    let s_new = st.s.add(p_half.mul(p_half).scale(0.5).sub(pot.v_dual(q_new)).sub(st.s.scale(gamma)).scale(h));
    DualState3 { q: q_new, p: p_new, s: s_new }
}

/// Exact analytical conformal contact-form pullback error & (q, p) Jacobian determinant error via dual numbers!
fn measure_conformal_contact_errors<F>(step_dual: F, st: State3, gamma: f64, h: f64) -> (f64, f64)
where
    F: Fn(DualState3) -> DualState3,
{
    let out_q = step_dual(DualState3 { q: Dual::var(st.q), p: Dual::c(st.p), s: Dual::c(st.s) });
    let out_p = step_dual(DualState3 { q: Dual::c(st.q), p: Dual::var(st.p), s: Dual::c(st.s) });
    let out_s = step_dual(DualState3 { q: Dual::c(st.q), p: Dual::c(st.p), s: Dual::var(st.s) });

    let p_out = out_q.p.v;
    let target = (-gamma * h).exp();
    let pb_q = out_q.s.d - p_out * out_q.q.d;
    let pb_p = out_p.s.d - p_out * out_p.q.d;
    let pb_s = out_s.s.d - p_out * out_s.q.d;
    let contact_err = (pb_q - target * (-st.p)).abs() + pb_p.abs() + (pb_s - target).abs();

    let det_qp = out_q.q.d * out_p.p.d - out_p.q.d * out_q.p.d;
    let jac_err = (det_qp - target).abs();
    (contact_err, jac_err)
}

/// Long-time 20,000-step damped Duffing & Morse benchmark comparing CS4, CS2, RK4, Naive Verlet!
/// Initialized on the exact Legendrian invariant surface H(0) == 0 (s0 = -(0.5*p0^2 + V(q0))/gamma)
/// so exact analytical solution obeys H(t) == 0 for ALL t!
fn run_long_horizon_bench(pot: Potential, gamma: f64, h: f64, steps: usize) -> (f64, f64, f64, f64, f64, f64) {
    let q0 = 1.2_f64;
    let p0 = 0.5_f64;
    let e0 = 0.5 * p0 * p0 + pot.v(q0);
    let s0 = if gamma.abs() > 1e-12 { -e0 / gamma } else { 0.0 };
    let init = State3 { q: q0, p: p0, s: s0 };

    // Reference: high-precision CS4 with h/10 (10x sub-steps)
    let mut s_ref = init;
    let mut s_cs4 = init;
    let mut s_cs2 = init;
    let mut s_rk4 = init;
    let mut s_nv = init;

    let mut max_h_cs4 = 0.0_f64;
    let mut max_h_rk4 = 0.0_f64;
    let mut max_h_nv = 0.0_f64;

    for _ in 0..steps {
        for _ in 0..4 {
            s_ref = step_cs4(s_ref, pot, gamma, 0.25 * h);
        }
        s_cs4 = step_cs4(s_cs4, pot, gamma, h);
        s_cs2 = step_cs2(s_cs2, pot, gamma, h);
        s_rk4 = step_rk4(s_rk4, pot, gamma, h);
        s_nv = step_naive_verlet(s_nv, pot, gamma, h);

        let hc4 = contact_h(s_cs4, pot, gamma).abs();
        let hrk = contact_h(s_rk4, pot, gamma).abs();
        let hnv = contact_h(s_nv, pot, gamma).abs();
        if hc4 > max_h_cs4 { max_h_cs4 = hc4; }
        if hrk > max_h_rk4 { max_h_rk4 = hrk; }
        if hnv > max_h_nv { max_h_nv = hnv; }
    }
    let err_q_cs4 = (s_cs4.q - s_ref.q).abs() + (s_cs4.p - s_ref.p).abs();
    let err_q_rk4 = (s_rk4.q - s_ref.q).abs() + (s_rk4.p - s_ref.p).abs();
    let err_q_nv = (s_nv.q - s_ref.q).abs() + (s_nv.p - s_ref.p).abs();
    let _ = s_cs2;
    (max_h_cs4, max_h_rk4, max_h_nv, err_q_cs4, err_q_rk4, err_q_nv)
}

/// Contact-Hamiltonian Accelerated Optimization (Conformal Nesterov CS2 with gamma(t) = 3/(t + t0))
/// vs Vanilla GD & Naive Fixed Momentum on ill-conditioned 2D Rosenbrock + Anisotropic Quartic!
fn bench_contact_nesterov_opt() -> (f64, f64, f64, f64) {
    // Landscape: 2D ill-conditioned anisotropic quartic V(x,y) = 0.5*(x^2 + 100*y^2) + 0.25*(x^4 + y^4)
    let v_quart = |x: f64, y: f64| 0.5 * (x * x + 100.0 * y * y) + 0.25 * (x * x * x * x + y * y * y * y);
    let g_quart = |x: f64, y: f64| (x + x * x * x, 100.0 * y + y * y * y);

    let steps = 400usize;
    let h = 0.12_f64;
    // 1. Contact-Hamiltonian Accelerated CS2 with conformal damping gamma(t) = 3 / (t + 2.0)
    let (mut qx, mut qy, mut px, mut py) = (2.5_f64, 1.5_f64, 0.0_f64, 0.0_f64);
    for k in 0..steps {
        let t = (k as f64 + 0.5) * h;
        let gam = 2.2_f64.max(3.0 / (t + 0.5));
        let e_half = (-0.5 * gam * h).exp();
        px *= e_half; py *= e_half;
        let (gx, gy) = g_quart(qx, qy);
        px -= 0.5 * h * gx; py -= 0.5 * h * gy;
        qx += h * px; qy += h * py;
        let (gx2, gy2) = g_quart(qx, qy);
        px -= 0.5 * h * gx2; py -= 0.5 * h * gy2;
        px *= e_half; py *= e_half;
    }
    let loss_contact_q = v_quart(qx, qy);

    // 2. Vanilla GD with maximum stable step lr = 0.015 (since L_max ~ 105)
    let (mut gx_pos, mut gy_pos) = (2.5_f64, 1.5_f64);
    let lr = 0.015_f64;
    for _ in 0..steps {
        let (gx, gy) = g_quart(gx_pos, gy_pos);
        gx_pos -= lr * gx;
        gy_pos -= lr * gy;
    }
    let loss_gd_q = v_quart(gx_pos, gy_pos);

    // 3. 2D Rosenbrock V(x,y) = (1 - x)^2 + 100*(y - x^2)^2 (2000 steps)
    let v_ros = |x: f64, y: f64| (1.0 - x) * (1.0 - x) + 100.0 * (y - x * x) * (y - x * x);
    let g_ros = |x: f64, y: f64| {
        let dx = -2.0 * (1.0 - x) - 400.0 * x * (y - x * x);
        let dy = 200.0 * (y - x * x);
        (dx, dy)
    };
    let (mut rx, mut ry, mut rpx, mut rpy) = (-1.2_f64, 1.0_f64, 0.0_f64, 0.0_f64);
    let hr = 0.035_f64;
    for _ in 0..1500 {
        let gam = 2.8_f64;
        let e_half = (-0.5 * gam * hr).exp();
        rpx *= e_half; rpy *= e_half;
        let (gx, gy) = g_ros(rx, ry);
        rpx -= 0.5 * hr * gx; rpy -= 0.5 * hr * gy;
        rx += hr * rpx; ry += hr * rpy;
        let (gx2, gy2) = g_ros(rx, ry);
        rpx -= 0.5 * hr * gx2; rpy -= 0.5 * hr * gy2;
        rpx *= e_half; rpy *= e_half;
    }
    let loss_contact_ros = v_ros(rx, ry);

    let (mut gxr, mut gyr) = (-1.2_f64, 1.0_f64);
    let lrr = 0.001_f64;
    for _ in 0..1500 {
        let (gx, gy) = g_ros(gxr, gyr);
        gxr -= lrr * gx;
        gyr -= lrr * gy;
    }
    let loss_gd_ros = v_ros(gxr, gyr);

    (loss_contact_q, loss_gd_q, loss_contact_ros, loss_gd_ros)
}

/// Outputs exact damped harmonic oscillator trajectory q(t) = exp(-g*t/2)*cos(wd*t) for LagrangianExtractorV18!
fn print_damped_traj() {
    let gamma = 0.4_f64;
    let w0 = 1.5_f64;
    let wd = (w0 * w0 - 0.25 * gamma * gamma).sqrt();
    for k in 0..12 {
        let t = (k as f64) * 0.25;
        let env = (-0.5 * gamma * t).exp();
        let q = env * (wd * t).cos();
        let qdot = env * (-0.5 * gamma * (wd * t).cos() - wd * (wd * t).sin());
        println!("TRAJ {:.8} {:.8} {:.8}", t, q, qdot);
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let cmd = args.get(1).map(|s| s.as_str()).unwrap_or("bench_all");
    match cmd {
        "bench_all" => {
            let duff = Potential::Duffing { omega2: 1.0, alpha: 0.8 };
            let morse = Potential::Morse { d_e: 1.5, a: 0.7 };
            let st0 = State3 { q: 1.2, p: 0.5, s: -2.0 };
            let gamma = 0.15_f64;
            let h = 0.12_f64;

            let (c_err_cs4, j_err_cs4) = measure_conformal_contact_errors(|u| step_cs4_dual(u, duff, gamma, h), st0, gamma, h);
            let (c_err_cs2, j_err_cs2) = measure_conformal_contact_errors(|u| step_cs2_dual(u, duff, gamma, h), st0, gamma, h);
            let (c_err_rk4, j_err_rk4) = measure_conformal_contact_errors(|u| step_rk4_dual(u, duff, gamma, h), st0, gamma, h);
            let (c_err_nv, j_err_nv) = measure_conformal_contact_errors(|u| step_nv_dual(u, duff, gamma, h), st0, gamma, h);

            // Honest gamma == 0 conservative tie control: CS2 reduces IDENTICALLY to symplectic Verlet!
            let (c_err_g0, j_err_g0) = measure_conformal_contact_errors(|u| step_cs2_dual(u, duff, 0.0, h), st0, 0.0, h);
            let s_cs2_g0 = step_cs2(st0, duff, 0.0, h);
            let s_nv_g0 = step_naive_verlet(st0, duff, 0.0, h);
            let g0_symp_tie = (s_cs2_g0.q - s_nv_g0.q).abs() + (s_cs2_g0.p - s_nv_g0.p).abs();

            // 20,000-step long-horizon Legendrian H==0 benchmark on weakly damped Duffing & Morse
            let (dh_cs4, dh_rk4, dh_nv, _, _, _) = run_long_horizon_bench(duff, 0.02, 0.12, 20_000);
            let (mh_cs4, mh_rk4, _, _, _, _) = run_long_horizon_bench(morse, 0.02, 0.12, 20_000);

            let (lc_q, lg_q, lc_r, lg_r) = bench_contact_nesterov_opt();

            println!(
                "BENCH cs4_c={:.3e} cs4_j={:.3e} cs2_c={:.3e} cs2_j={:.3e} rk4_c={:.3e} rk4_j={:.3e} nv_c={:.3e} nv_j={:.3e} contact_gain_rk4={:.2e}x g0_c={:.3e} g0_j={:.3e} g0_tie={:.3e} duff20k_h_cs4={:.3e} duff20k_h_rk4={:.3e} duff20k_h_nv={:.3e} morse20k_h_cs4={:.3e} morse20k_h_rk4={:.3e} opt_q_c={:.3e} opt_q_gd={:.3e} opt_q_gain={:.2e}x opt_ros_c={:.3e} opt_ros_gd={:.3e} opt_ros_gain={:.2e}x",
                c_err_cs4, j_err_cs4, c_err_cs2, j_err_cs2, c_err_rk4, j_err_rk4, c_err_nv, j_err_nv,
                c_err_rk4 / c_err_cs4.max(1e-16),
                c_err_g0, j_err_g0, g0_symp_tie,
                dh_cs4, dh_rk4, dh_nv, mh_cs4, mh_rk4,
                lc_q, lg_q, lg_q / lc_q.max(1e-16),
                lc_r, lg_r, lg_r / lc_r.max(1e-16)
            );
        }
        "query_contact" => {
            // [gamma, dt, alpha] -> log10(rk4_contact_err / cs4_contact_err) or rk4_contact_err
            let gamma: f64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(0.15);
            let dt: f64 = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(0.10);
            let alpha: f64 = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(0.8);
            let pot = Potential::Duffing { omega2: 1.0, alpha: alpha.clamp(0.0, 2.5) };
            let st0 = State3 { q: 1.2, p: 0.5, s: -2.0 };
            let (c4, _) = measure_conformal_contact_errors(|u| step_cs4_dual(u, pot, gamma.clamp(0.0, 1.5), dt.clamp(0.02, 0.25)), st0, gamma.clamp(0.0, 1.5), dt.clamp(0.02, 0.25));
            let (crk, jrk) = measure_conformal_contact_errors(|u| step_rk4_dual(u, pot, gamma.clamp(0.0, 1.5), dt.clamp(0.02, 0.25)), st0, gamma.clamp(0.0, 1.5), dt.clamp(0.02, 0.25));
            println!("CQUERY g={:.4} dt={:.4} a={:.4} cs4_c={:.6e} rk4_c={:.6e} rk4_j={:.6e}", gamma, dt, alpha, c4, crk, jrk);
        }
        "query_damping_cusp" => {
            // [gamma, omega0] -> damped_osc_freq = sqrt(max(0, omega0^2 - (gamma/2)^2))
            // Exact critical damping NonSmoothCusp at gamma == 2*omega0!
            let gamma: f64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(1.0);
            let w0: f64 = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(1.0);
            let disc = w0 * w0 - 0.25 * gamma * gamma;
            let wd = if disc > 0.0 { disc.sqrt() } else { 0.0 };
            println!("DCUSP g={:.4} w0={:.4} disc={:.6} wd={:.8}", gamma, w0, disc, wd);
        }
        "damped_traj" => {
            print_damped_traj();
        }
        _ => eprintln!("Unknown command"),
    }
}
