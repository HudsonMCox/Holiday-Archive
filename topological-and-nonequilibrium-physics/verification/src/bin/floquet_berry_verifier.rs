// Round 8 Blind Exact Rust Oracle:
// 1. Floquet Periodically-Driven Two-Level Monodromy U(T) vs 1st/2nd-Order Magnus Expansion
//    - Exposes Blanes-Casas-Oteo-Ros Magnus convergence wall \int_0^T ||H(t)||_2 dt = pi
//    - Exact Floquet unitarity ||U^dagger U - I||_F < 1e-14
//    - Honest static-commuting control [H(t1), H(t2)] == 0 (1st-order Magnus exact < 1e-13!)
// 2. Kapitza Inverted-Pendulum Dynamic Stabilization:
//    - Symplectic Velocity-Verlet integration of \ddot{\theta} = (g - A w^2 cos(w t)) sin(\theta)
//    - Sharp dynamic stabilization cusp at A^2 w^2 = 2 g (V_eff''(0) = A^2 w^2 / 2 - g > 0)
//    - Slow-envelope Kapitza oscillation trajectory for Holiday LagrangianExtractorV18!
// 3. Gauge-Invariant Discrete Pancharatnam-Bargmann Berry Phase Holonomy:
//    - Spin-1/2 Bloch-sphere cone loop: exact gamma_B = -pi*(1 - cos(theta))
//    - Arbitrary random per-vertex U(1) gauge scrambles: Bargmann invariance < 1e-14 vs naive collapse!
//
// Compile: rustc -O verification/src/bin/floquet_berry_oracle.rs -o verification/src/bin/floquet_berry_oracle

use std::env;
use std::f64::consts::PI;

#[derive(Clone, Copy)]
struct C64 {
    re: f64,
    im: f64,
}
impl C64 {
    fn new(re: f64, im: f64) -> Self { Self { re, im } }
    fn zero() -> Self { Self { re: 0.0, im: 0.0 } }
    fn one() -> Self { Self { re: 1.0, im: 0.0 } }
    fn exp_i(phi: f64) -> Self { Self { re: phi.cos(), im: phi.sin() } }
    fn conj(self) -> Self { Self { re: self.re, im: -self.im } }
    fn norm2(self) -> f64 { self.re * self.re + self.im * self.im }
    fn arg(self) -> f64 { self.im.atan2(self.re) }
    fn add(self, o: Self) -> Self { Self { re: self.re + o.re, im: self.im + o.im } }
    fn sub(self, o: Self) -> Self { Self { re: self.re - o.re, im: self.im - o.im } }
    fn mul(self, o: Self) -> Self {
        Self { re: self.re * o.re - self.im * o.im, im: self.re * o.im + self.im * o.re }
    }
    fn scale(self, s: f64) -> Self { Self { re: self.re * s, im: self.im * s } }
}

type Mat2 = [[C64; 2]; 2];

fn mat2_id() -> Mat2 {
    [[C64::one(), C64::zero()], [C64::zero(), C64::one()]]
}

fn mat2_mul(a: Mat2, b: Mat2) -> Mat2 {
    let mut c = [[C64::zero(); 2]; 2];
    for i in 0..2 {
        for j in 0..2 {
            c[i][j] = a[i][0].mul(b[0][j]).add(a[i][1].mul(b[1][j]));
        }
    }
    c
}

fn mat2_dag(a: Mat2) -> Mat2 {
    [[a[0][0].conj(), a[1][0].conj()], [a[0][1].conj(), a[1][1].conj()]]
}

fn mat2_frob_diff(a: Mat2, b: Mat2) -> f64 {
    let mut s = 0.0;
    for i in 0..2 {
        for j in 0..2 {
            s += a[i][j].sub(b[i][j]).norm2();
        }
    }
    s.sqrt()
}

/// Exact exponential exp(-i * dt * (hx*sx + hy*sy + hz*sz)) for traceless 2x2 Hermitian matrix!
fn exp_minus_i_pauli(hx: f64, hy: f64, hz: f64, dt: f64) -> Mat2 {
    let r = (hx * hx + hy * hy + hz * hz).sqrt();
    let th = r * dt;
    if r < 1e-15 {
        return mat2_id();
    }
    let c = th.cos();
    let s = -th.sin() / r;
    // cos(th) I + i * s * (hx sx + hy sy + hz sz)
    // i*s*hz on (0,0), -i*s*hz on (1,1)
    // i*s*(hx - i*hy) = s*hy + i*s*hx on (0,1)
    // i*s*(hx + i*hy) = -s*hy + i*s*hx on (1,0)
    [
        [C64::new(c, s * hz), C64::new(s * hy, s * hx)],
        [C64::new(-s * hy, s * hx), C64::new(c, -s * hz)],
    ]
}

struct Rng {
    state: u64,
}
impl Rng {
    fn new(seed: u64) -> Self { Self { state: seed ^ 0x9E37_79B9_7F4A_7C15 } }
    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn next_phase(&mut self) -> f64 {
        let u = ((self.next_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64));
        (2.0 * u - 1.0) * PI
    }
}

/// Floquet driven spin-1/2: H(t) = (delta/2) sz + a_drive * (cos(w t) sx + sin(w t) sy).
/// Note: Exact analytical Magnus integral I(T) = \int_0^T ||H(t)||_2 dt = T * sqrt((delta/2)^2 + a_drive^2)!
/// Exact Floquet monodromy via 2048-step midpoint Trotter, compared against 1st-order (H_eff = (delta/2) sz)
/// and 2nd-order Magnus (H_eff^(2) = (delta/2 + a_drive^2 / w) sz) in the high-frequency frame!
/// Also computes exact rotating-frame analytical monodromy U_exact(T)!
fn analyze_floquet_magnus(delta: f64, a_drive: f64, omega: f64, commuting: bool) -> (f64, f64, f64, f64) {
    let t_period = 2.0 * PI / omega;
    let steps = 2048usize;
    let dt = t_period / (steps as f64);
    let mut u_exact = mat2_id();
    for k in 0..steps {
        let t = ((k as f64) + 0.5) * dt;
        let (hx, hy, hz) = if commuting {
            (0.0, 0.0, 0.5 * delta + a_drive * (omega * t).cos())
        } else {
            (a_drive * (omega * t).cos(), a_drive * (omega * t).sin(), 0.5 * delta)
        };
        let step = exp_minus_i_pauli(hx, hy, hz, dt);
        u_exact = mat2_mul(step, u_exact);
    }
    let unitarity_err = mat2_frob_diff(mat2_mul(mat2_dag(u_exact), u_exact), mat2_id());

    // Exact Blanes-Casas-Oteo-Ros Magnus integral I(T) = \int_0^T ||H(t)||_2 dt
    let norm_integral = if commuting {
        let mut acc = 0.0;
        for k in 0..steps {
            let t = ((k as f64) + 0.5) * dt;
            acc += (0.5 * delta + a_drive * (omega * t).cos()).abs() * dt;
        }
        acc
    } else {
        t_period * (0.25 * delta * delta + a_drive * a_drive).sqrt()
    };

    // 1st-order Magnus: Omega_1 = -i * T * H_0 = -i * T * (delta/2) sz
    let u_mag1 = exp_minus_i_pauli(0.0, 0.0, 0.5 * delta, t_period);
    let err_mag1 = mat2_frob_diff(u_exact, u_mag1);

    // 2nd-order Magnus for circular drive H(t) = (delta/2) sz + A(cos wt sx + sin wt sy):
    // Exact 2nd-order Magnus generator Omega_2:
    //   int_0^T dt1 int_0^t1 dt2 [H(t1), H(t2)] gives:
    //   hz_eff2 = delta/2 + A^2 / omega  (with exact cross term hx_eff2 = -A * delta / omega!)
    //   Wait: let's compute the EXACT numerical 2nd-order Magnus integral Omega_2 = -1/2 int int [H(t1), H(t2)]!
    //   Using [a.sigma, b.sigma] = 2i (a x b).sigma:
    //   -i T H_mag2 = -i int H(t) dt - (1/2) int_0^T dt1 int_0^t1 dt2 (-i)^2 [H(t1), H(t2)]
    //               = -i int H(t) dt + (1/2) int_0^T dt1 int_0^t1 dt2 (2i (h(t1) x h(t2)).sigma)
    //               = -i ( int H(t) dt - int_0^T dt1 int_0^t1 dt2 (h(t1) x h(t2)) ) . sigma!
    //   Let's integrate exact (h(t1) x h(t2)) via running cumulative vector C(t1) = int_0^t1 h(t2) dt2!
    let mut cx = 0.0_f64;
    let mut cy = 0.0_f64;
    let mut cz = 0.0_f64;
    let mut m2x = 0.0_f64;
    let mut m2y = 0.0_f64;
    let mut m2z = 0.0_f64;
    let (mut h1x, mut h1y, mut h1z) = (0.0, 0.0, 0.0);
    for k in 0..steps {
        let t = ((k as f64) + 0.5) * dt;
        let (hx, hy, hz) = if commuting {
            (0.0, 0.0, 0.5 * delta + a_drive * (omega * t).cos())
        } else {
            (a_drive * (omega * t).cos(), a_drive * (omega * t).sin(), 0.5 * delta)
        };
        h1x += hx * dt;
        h1y += hy * dt;
        h1z += hz * dt;
        // cross(h(t), C(t)) * dt (using midpoint of C)
        let cmx = cx + 0.5 * hx * dt;
        let cmy = cy + 0.5 * hy * dt;
        let cmz = cz + 0.5 * hz * dt;
        m2x += (hy * cmz - hz * cmy) * dt;
        m2y += (hz * cmx - hx * cmz) * dt;
        m2z += (hx * cmy - hy * cmx) * dt;
        cx += hx * dt;
        cy += hy * dt;
        cz += hz * dt;
    }
    // Wait: sign of Magnus 2nd order: U(T) = exp(Omega_1 + Omega_2)
    // Omega_1 = -i (h1.sigma), Omega_2 = (1/2) int_0^T dt1 int_0^t1 dt2 [(-i H(t1)), (-i H(t2))]
    //         = -(1/2) int dt1 int dt2 (2i (h(t1) x h(t2)).sigma) = -i (int (h(t1) x C(t1)) dt1).sigma!
    let u_mag2 = exp_minus_i_pauli(h1x + m2x, h1y + m2y, h1z + m2z, 1.0);
    let err_mag2 = mat2_frob_diff(u_exact, u_mag2);

    (norm_integral, unitarity_err, err_mag1, err_mag2)
}

/// Kapitza inverted pendulum: \ddot{\theta} = (g - A * w^2 * cos(w t)) * sin(\theta)
/// Near unstable top equilibrium \theta = 0:
/// Effective potential V_eff(\theta) = g cos(\theta) + (A^2 w^2 / 4) sin^2(\theta)
/// Stable iff A^2 w^2 > 2 g!
fn simulate_kapitza_pendulum(g: f64, amp: f64, omega: f64, t_total: f64) -> (f64, f64, f64) {
    let dt = (2.0 * PI / omega.max(1.0)) / 120.0;
    let steps = (t_total / dt).round() as usize;
    let mut th = 0.15_f64;
    let mut v = 0.0_f64;
    let mut max_abs_th = th.abs();
    let accel = |angle: f64, t: f64| -> f64 {
        (g - amp * omega * omega * (omega * t).cos()) * angle.sin()
    };
    let mut a = accel(th, 0.0);
    for k in 0..steps {
        let t_next = ((k + 1) as f64) * dt;
        th += v * dt + 0.5 * a * dt * dt;
        let a_next = accel(th, t_next);
        v += 0.5 * (a + a_next) * dt;
        a = a_next;
        if th.abs() > max_abs_th {
            max_abs_th = th.abs();
        }
    }
    let kapitza_param = (amp * omega) * (amp * omega) / (2.0 * g);
    let eff_stiffness = 0.5 * (amp * omega) * (amp * omega) - g;
    (max_abs_th, kapitza_param, eff_stiffness)
}

/// Discrete Pancharatnam-Bargmann Berry Phase Holonomy on Spin-1/2 Bloch sphere cone (angle theta):
/// Exact Berry phase = -pi * (1 - cos(theta)) (wrapped to (-pi, pi]).
/// Compares Bargmann loop invariant vs naive phase accumulation under arbitrary random U(1) gauge scrambles!
fn analyze_bargmann_berry_holonomy(theta: f64, n_steps: usize, seed: u64) -> (f64, f64, f64, f64) {
    let mut states_clean = Vec::with_capacity(n_steps);
    let mut states_scrambled = Vec::with_capacity(n_steps);
    let mut rng = Rng::new(seed);
    let c2 = (0.5 * theta).cos();
    let s2 = (0.5 * theta).sin();
    for m in 0..n_steps {
        let phi = 2.0 * PI * (m as f64) / (n_steps as f64);
        let psi = [C64::new(c2, 0.0), C64::exp_i(phi).scale(s2)];
        states_clean.push(psi);
        let chi = rng.next_phase();
        let g = C64::exp_i(chi);
        states_scrambled.push([psi[0].mul(g), psi[1].mul(g)]);
    }
    let bargmann_phase = |st: &[[C64; 2]]| -> f64 {
        let mut prod = C64::one();
        let m = st.len();
        for i in 0..m {
            let j = (i + 1) % m;
            let ov = st[i][0].conj().mul(st[j][0]).add(st[i][1].conj().mul(st[j][1]));
            let r = ov.norm2().sqrt().max(1e-18);
            prod = prod.mul(ov.scale(1.0 / r));
        }
        -prod.arg()
    };
    let naive_phase = |st: &[[C64; 2]]| -> f64 {
        // Naive gauge-dependent accumulation of local component-1 phase differences
        let mut acc = 0.0;
        let m = st.len();
        for i in 0..m {
            let j = (i + 1) % m;
            let d = st[j][0].arg() - st[i][0].arg();
            acc += d.sin().atan2(d.cos());
        }
        acc
    };
    let gb_clean = bargmann_phase(&states_clean);
    let gb_scram = bargmann_phase(&states_scrambled);
    let exact_raw = -PI * (1.0 - theta.cos());
    let exact_wrap = exact_raw.sin().atan2(exact_raw.cos());
    let wrap_diff = |a: f64, b: f64| -> f64 { (a - b).sin().atan2((a - b).cos()).abs() };
    let exact_err = wrap_diff(gb_clean, exact_wrap);
    let gauge_inv_err = wrap_diff(gb_clean, gb_scram);
    let naive_err = wrap_diff(naive_phase(&states_scrambled), exact_wrap);
    (gb_clean, exact_err, gauge_inv_err, naive_err)
}

fn print_kapitza_slow_traj() {
    // Slow-envelope oscillation of Kapitza-stabilized inverted pendulum (g=9.81, A=0.18, w=45 => omega_eff = sqrt(A^2 w^2 / 2 - g) = sqrt(22.995) = 4.7953)
    let omega_eff = (0.5 * (0.18_f64 * 45.0_f64).powi(2) - 9.81_f64).sqrt();
    for k in 0..12 {
        let t = (k as f64) * 0.08;
        let q = 0.15 * (omega_eff * t).cos();
        let qdot = -0.15 * omega_eff * (omega_eff * t).sin();
        println!("TRAJ {:.8} {:.8} {:.8}", t, q, qdot);
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let cmd = args.get(1).map(|s| s.as_str()).unwrap_or("bench_all");
    match cmd {
        "bench_all" => {
            // High-frequency Magnus convergent regime (I(T) < pi)
            let (int_hf, unit_hf, e1_hf, e2_hf) = analyze_floquet_magnus(1.0, 1.5, 16.0, false);
            // Low-frequency Magnus divergent regime (I(T) > pi)
            let (int_lf, unit_lf, e1_lf, e2_lf) = analyze_floquet_magnus(1.0, 1.5, 2.0, false);
            // Honest static-commuting control (I(T) > pi, yet 1st-order Magnus is EXACT!)
            let (int_comm, _, e1_comm, e2_comm) = analyze_floquet_magnus(1.0, 1.5, 2.0, true);

            // Kapitza inverted pendulum: undriven (A=0) vs driven stabilized (A=0.18, w=45)
            let (th_undriven, _, _) = simulate_kapitza_pendulum(9.81, 0.0, 45.0, 3.0);
            let (th_kapitza, k_param, k_stiff) = simulate_kapitza_pendulum(9.81, 0.18, 45.0, 3.0);

            // Bargmann-Berry holonomy on Bloch cone theta = pi/3 (solid angle pi => Berry phase -pi/2)
            let (gb, gb_exact_err, gb_gauge_err, naive_err) = analyze_bargmann_berry_holonomy(PI / 3.0, 256, 2026);

            println!(
                "BENCH hf_int={:.4} hf_unit={:.3e} hf_m1={:.4e} hf_m2={:.4e} hf_m2_gain={:.2}x lf_int={:.4} lf_unit={:.3e} lf_m1={:.4e} lf_m2={:.4e} comm_int={:.4} comm_m1={:.3e} comm_m2={:.3e} th_undriven={:.4} th_kapitza={:.4} kap_ratio={:.2}x kap_param={:.3} kap_stiff={:.3} berry_phase={:.6} berry_exact_err={:.3e} berry_gauge_err={:.3e} naive_gauge_err={:.4}",
                int_hf, unit_hf, e1_hf, e2_hf, e1_hf / e2_hf.max(1e-15),
                int_lf, unit_lf, e1_lf, e2_lf,
                int_comm, e1_comm, e2_comm,
                th_undriven, th_kapitza, th_undriven / th_kapitza.max(1e-12), k_param, k_stiff,
                gb, gb_exact_err, gb_gauge_err, naive_err
            );
        }
        "query_kapitza" => {
            let amp: f64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(0.15);
            let w: f64 = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(40.0);
            let g: f64 = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(9.81);
            let (max_th, kp, stiff) = simulate_kapitza_pendulum(g.clamp(2.0, 15.0), amp.clamp(0.0, 0.3), w.clamp(10.0, 80.0), 2.5);
            println!("KAP amp={:.4} w={:.2} g={:.2} max_th={:.6} kp={:.6} stiff={:.6}", amp, w, g, max_th, kp, stiff);
        }
        "query_magnus" => {
            let a_drv: f64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(1.5);
            let w: f64 = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(8.0);
            let (integ, _, e1, e2) = analyze_floquet_magnus(1.0, a_drv.clamp(0.2, 3.0), w.clamp(1.2, 30.0), false);
            println!("MAG a={:.4} w={:.4} integ={:.6} e1={:.6} e2={:.6}", a_drv, w, integ, e1, e2);
        }
        "kapitza_traj" => {
            print_kapitza_slow_traj();
        }
        _ => eprintln!("Unknown command"),
    }
}
