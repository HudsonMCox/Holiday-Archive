// Round 6 Stage 1 — Exact Rust Oracle for GENERIC / Metriplectic Non-Equilibrium Thermodynamics
// Grmela-Oettinger Double-Bracket Dynamics (dz/dt = L*grad(E) + M*grad(S))
// Exact Degeneracy Conditions (L*grad(S) = 0, M*grad(E) = 0) & Gonzalez Discrete-Gradient Integrator
// Compile: rustc -O verification/src/bin/generic_metriplectic_oracle.rs -o verification/src/bin/generic_metriplectic_oracle

use std::env;

#[derive(Clone, Copy, Debug)]
struct OscParams {
    mass: f64,
    k_lin: f64,
    alpha: f64,
    gamma: f64,
    c_cap: f64,
    t0: f64,
    degen_eps: f64, // 0.0 => exact GENERIC M*grad(E) = 0; nonzero breaks degeneracy
}

#[derive(Clone, Copy, Debug)]
struct OscState {
    q: f64,
    p: f64,
    s: f64,
}

fn temp_of_s(s: f64, c_cap: f64, t0: f64) -> f64 {
    t0 * (s / c_cap).exp()
}

fn u_th_of_s(s: f64, c_cap: f64, t0: f64) -> f64 {
    c_cap * t0 * (s / c_cap).exp()
}

fn osc_energy(st: OscState, pr: OscParams) -> f64 {
    0.5 * st.p * st.p / pr.mass
        + 0.5 * pr.k_lin * st.q * st.q
        + 0.25 * pr.alpha * st.q * st.q * st.q * st.q
        + u_th_of_s(st.s, pr.c_cap, pr.t0)
}

fn osc_grad_e(st: OscState, pr: OscParams) -> [f64; 3] {
    let dv = pr.k_lin * st.q + pr.alpha * st.q * st.q * st.q;
    let v = st.p / pr.mass;
    let t = temp_of_s(st.s, pr.c_cap, pr.t0);
    [dv, v, t]
}

fn osc_degeneracy_residuals(st: OscState, pr: OscParams) -> (f64, f64) {
    // L = [[0, 1, 0], [-1, 0, 0], [0, 0, 0]], grad(S) = [0, 0, 1]
    let ge = osc_grad_e(st, pr);
    let gs: [f64; 3] = [0.0, 0.0, 1.0];
    let l_gs: [f64; 3] = [gs[1], -gs[0], 0.0];
    let l_gs_norm = (l_gs[0] * l_gs[0] + l_gs[1] * l_gs[1] + l_gs[2] * l_gs[2]).sqrt();

    let v = ge[1];
    let t = ge[2];
    // M = gamma * [[0, 0, 0], [0, T, -v*(1+eps)], [0, -v*(1+eps), v^2/T]]
    let m11 = pr.gamma * t;
    let m12 = -pr.gamma * v * (1.0 + pr.degen_eps);
    let m22 = pr.gamma * v * v / t;
    let m_ge = [
        0.0,
        m11 * ge[1] + m12 * ge[2],
        m12 * ge[1] + m22 * ge[2],
    ];
    let m_ge_norm = (m_ge[0] * m_ge[0] + m_ge[1] * m_ge[1] + m_ge[2] * m_ge[2]).sqrt();
    (l_gs_norm, m_ge_norm)
}

fn osc_rhs_generic(st: OscState, pr: OscParams) -> [f64; 3] {
    let ge = osc_grad_e(st, pr);
    let v = ge[1];
    let t = ge[2];
    // L*grad(E) = [v, -V'(q), 0]
    // M*grad(S) = [0, -gamma * v * (1 + eps), gamma * v^2 / T]
    let dq = v;
    let dp = -ge[0] - pr.gamma * v * (1.0 + pr.degen_eps);
    let ds = pr.gamma * v * v / t;
    [dq, dp, ds]
}

fn osc_step_rk4_coupled(st: OscState, pr: OscParams, dt: f64) -> OscState {
    let k1 = osc_rhs_generic(st, pr);
    let s2 = OscState {
        q: st.q + 0.5 * dt * k1[0],
        p: st.p + 0.5 * dt * k1[1],
        s: st.s + 0.5 * dt * k1[2],
    };
    let k2 = osc_rhs_generic(s2, pr);
    let s3 = OscState {
        q: st.q + 0.5 * dt * k2[0],
        p: st.p + 0.5 * dt * k2[1],
        s: st.s + 0.5 * dt * k2[2],
    };
    let k3 = osc_rhs_generic(s3, pr);
    let s4 = OscState {
        q: st.q + dt * k3[0],
        p: st.p + dt * k3[1],
        s: st.s + dt * k3[2],
    };
    let k4 = osc_rhs_generic(s4, pr);
    OscState {
        q: st.q + (dt / 6.0) * (k1[0] + 2.0 * k2[0] + 2.0 * k3[0] + k4[0]),
        p: st.p + (dt / 6.0) * (k1[1] + 2.0 * k2[1] + 2.0 * k3[1] + k4[1]),
        s: st.s + (dt / 6.0) * (k1[2] + 2.0 * k2[2] + 2.0 * k3[2] + k4[2]),
    }
}

fn osc_step_rk4_naive_mech(st: OscState, pr: OscParams, dt: f64) -> OscState {
    // Naive damped RK4: dissipates momentum without converting mechanical work into thermal entropy (dS/dt = 0)
    let rhs = |u: OscState| -> [f64; 3] {
        let dv = pr.k_lin * u.q + pr.alpha * u.q * u.q * u.q;
        let v = u.p / pr.mass;
        [v, -dv - pr.gamma * v, 0.0]
    };
    let k1 = rhs(st);
    let k2 = rhs(OscState { q: st.q + 0.5 * dt * k1[0], p: st.p + 0.5 * dt * k1[1], s: st.s });
    let k3 = rhs(OscState { q: st.q + 0.5 * dt * k2[0], p: st.p + 0.5 * dt * k2[1], s: st.s });
    let k4 = rhs(OscState { q: st.q + dt * k3[0], p: st.p + dt * k3[1], s: st.s });
    OscState {
        q: st.q + (dt / 6.0) * (k1[0] + 2.0 * k2[0] + 2.0 * k3[0] + k4[0]),
        p: st.p + (dt / 6.0) * (k1[1] + 2.0 * k2[1] + 2.0 * k3[1] + k4[1]),
        s: st.s,
    }
}

fn discrete_temp(s0: f64, s1: f64, c_cap: f64, t0: f64) -> f64 {
    let ds = s1 - s0;
    if ds.abs() > 1e-10 {
        (u_th_of_s(s1, c_cap, t0) - u_th_of_s(s0, c_cap, t0)) / ds
    } else {
        let sm = 0.5 * (s0 + s1);
        let x = ds / (2.0 * c_cap);
        // sinh(x)/x = 1 + x^2/6 + x^4/120
        temp_of_s(sm, c_cap, t0) * (1.0 + x * x / 6.0 + x * x * x * x / 120.0)
    }
}

fn osc_step_gonzalez_generic(st: OscState, pr: OscParams, dt: f64) -> OscState {
    // Exact Gonzalez Discrete-Gradient GENERIC step:
    // (q1 - q0)/dt = v_bar
    // (p1 - p0)/dt = -dV_bar(q0, q1) - gamma * v_bar * (1 + degen_eps)
    // (s1 - s0)/dt = gamma * v_bar^2 / T_bar(s0, s1)
    let mut q1 = st.q + dt * (st.p / pr.mass);
    let mut p1 = st.p;
    let mut s1 = st.s;
    for _ in 0..80 {
        let qm = 0.5 * (st.q + q1);
        let pm = 0.5 * (st.p + p1);
        let vm = pm / pr.mass;
        let dv_bar = pr.k_lin * qm + 0.25 * pr.alpha * (st.q + q1) * (st.q * st.q + q1 * q1);
        let t_bar = discrete_temp(st.s, s1, pr.c_cap, pr.t0);

        // Residual F(q1, p1, s1) = 0
        let f0 = q1 - st.q - dt * vm;
        let f1 = p1 - st.p + dt * (dv_bar + pr.gamma * vm * (1.0 + pr.degen_eps));
        let f2 = s1 - st.s - dt * pr.gamma * vm * vm / t_bar;
        if f0.abs() + f1.abs() + f2.abs() < 1e-15 {
            break;
        }
        // Exact analytical 3x3 Jacobian for rapid quadratic convergence
        let d_dv_dq1 = 0.5 * pr.k_lin + 0.25 * pr.alpha * (3.0 * q1 * q1 + 2.0 * st.q * q1 + st.q * st.q);
        let dvm_dp1 = 0.5 / pr.mass;
        let eps_fd = 1e-7;
        let dtbar_ds1 = (discrete_temp(st.s, s1 + eps_fd, pr.c_cap, pr.t0)
            - discrete_temp(st.s, s1 - eps_fd, pr.c_cap, pr.t0))
            / (2.0 * eps_fd);

        let j00 = 1.0;
        let j01 = -dt * dvm_dp1;
        let j10 = dt * d_dv_dq1;
        let j11 = 1.0 + dt * pr.gamma * (1.0 + pr.degen_eps) * dvm_dp1;
        let j21 = -dt * 2.0 * pr.gamma * vm * dvm_dp1 / t_bar;
        let j22 = 1.0 + dt * pr.gamma * vm * vm * dtbar_ds1 / (t_bar * t_bar);

        // Solve block lower-triangular (2x2 for q1,p1 then 1x1 for s1)
        let det = j00 * j11 - j01 * j10;
        let dq = (j11 * f0 - j01 * f1) / det;
        let dp = (-j10 * f0 + j00 * f1) / det;
        let ds = (f2 - j21 * dp) / j22;
        q1 -= dq;
        p1 -= dp;
        s1 -= ds;
    }
    if pr.gamma >= 0.0 {
        let pm = 0.5 * (st.p + p1);
        let vm = pm / pr.mass;
        let t_bar = discrete_temp(st.s, s1, pr.c_cap, pr.t0);
        s1 = st.s + dt * pr.gamma * vm * vm / t_bar;
    }
    OscState { q: q1, p: p1, s: s1 }
}

// Multi-body coupled viscoelastic + heat-conduction lattice (N nodes)
#[derive(Clone, Debug)]
struct LatticeState {
    q: Vec<f64>,
    p: Vec<f64>,
    s: Vec<f64>,
}

fn lattice_energy(st: &LatticeState, k_lin: f64, alpha: f64, c_cap: f64, t0: f64) -> f64 {
    let n = st.q.len();
    let mut e = 0.0;
    for i in 0..n {
        e += 0.5 * st.p[i] * st.p[i] + u_th_of_s(st.s[i], c_cap, t0);
    }
    for i in 0..(n - 1) {
        let r = st.q[i + 1] - st.q[i];
        e += 0.5 * k_lin * r * r + 0.25 * alpha * r * r * r * r;
    }
    e
}

fn lattice_entropy(st: &LatticeState) -> f64 {
    st.s.iter().sum()
}

fn lattice_momentum(st: &LatticeState) -> f64 {
    st.p.iter().sum()
}

fn lattice_step_gonzalez_generic(
    st: &LatticeState,
    k_lin: f64,
    alpha: f64,
    gamma_d: f64,
    kappa_h: f64,
    c_cap: f64,
    t0: f64,
    dt: f64,
) -> LatticeState {
    let n = st.q.len();
    let mut q1 = st.q.clone();
    let mut p1 = st.p.clone();
    let mut s1 = st.s.clone();

    // Fixed-point relaxation with exact discrete gradients on every bond (i, i+1)
    for _ in 0..80 {
        let mut max_diff = 0.0_f64;
        let mut f_mech = vec![0.0; n];
        let mut du_th = vec![0.0; n];
        let mut t_bar = vec![0.0; n];
        for i in 0..n {
            t_bar[i] = discrete_temp(st.s[i], s1[i], c_cap, t0);
        }
        for i in 0..(n - 1) {
            let r0 = st.q[i + 1] - st.q[i];
            let r1 = q1[i + 1] - q1[i];
            let rm = 0.5 * (r0 + r1);
            // Exact discrete gradient of V(r) = 0.5*k*r^2 + 0.25*alpha*r^4
            let f_spring = k_lin * rm + 0.25 * alpha * (r0 + r1) * (r0 * r0 + r1 * r1);
            let vm_i = 0.5 * (st.p[i] + p1[i]);
            let vm_j = 0.5 * (st.p[i + 1] + p1[i + 1]);
            let dv_rel = vm_j - vm_i;
            let f_visc = gamma_d * dv_rel;
            // Force on i is +(f_spring + f_visc), on i+1 is -(f_spring + f_visc)
            f_mech[i] += f_spring + f_visc;
            f_mech[i + 1] -= f_spring + f_visc;
            // Viscous power dissipated on bond = gamma_d * dv_rel^2 >= 0, split 50/50
            let p_visc = gamma_d * dv_rel * dv_rel;
            du_th[i] += 0.5 * p_visc;
            du_th[i + 1] += 0.5 * p_visc;
            // Fourier heat flux between T_bar[i] and T_bar[i+1]: Q_ij = kappa_h * (T_j - T_i)
            let q_heat = kappa_h * (t_bar[i + 1] - t_bar[i]);
            du_th[i] += q_heat;
            du_th[i + 1] -= q_heat;
        }
        for i in 0..n {
            let new_p = st.p[i] + dt * f_mech[i];
            let vm_i = 0.5 * (st.p[i] + new_p);
            let new_q = st.q[i] + dt * vm_i;
            let new_s = st.s[i] + dt * du_th[i] / t_bar[i];
            let diff = (new_q - q1[i]).abs() + (new_p - p1[i]).abs() + (new_s - s1[i]).abs();
            if diff > max_diff {
                max_diff = diff;
            }
            q1[i] = new_q;
            p1[i] = new_p;
            s1[i] = new_s;
        }
        if max_diff < 1e-15 {
            break;
        }
    }
    LatticeState { q: q1, p: p1, s: s1 }
}

fn lattice_step_rk4_coupled(
    st: &LatticeState,
    k_lin: f64,
    alpha: f64,
    gamma_d: f64,
    kappa_h: f64,
    c_cap: f64,
    t0: f64,
    dt: f64,
) -> LatticeState {
    let n = st.q.len();
    let rhs = |u: &LatticeState| -> LatticeState {
        let mut dq = vec![0.0; n];
        let mut dp = vec![0.0; n];
        let mut ds = vec![0.0; n];
        let mut temp = vec![0.0; n];
        for i in 0..n {
            dq[i] = u.p[i];
            temp[i] = temp_of_s(u.s[i], c_cap, t0);
        }
        for i in 0..(n - 1) {
            let r = u.q[i + 1] - u.q[i];
            let f_s = k_lin * r + alpha * r * r * r;
            let dv = u.p[i + 1] - u.p[i];
            let f_v = gamma_d * dv;
            dp[i] += f_s + f_v;
            dp[i + 1] -= f_s + f_v;
            let p_v = gamma_d * dv * dv;
            let q_h = kappa_h * (temp[i + 1] - temp[i]);
            ds[i] += (0.5 * p_v + q_h) / temp[i];
            ds[i + 1] += (0.5 * p_v - q_h) / temp[i + 1];
        }
        LatticeState { q: dq, p: dp, s: ds }
    };
    let add = |a: &LatticeState, b: &LatticeState, c: f64| -> LatticeState {
        LatticeState {
            q: (0..n).map(|i| a.q[i] + c * b.q[i]).collect(),
            p: (0..n).map(|i| a.p[i] + c * b.p[i]).collect(),
            s: (0..n).map(|i| a.s[i] + c * b.s[i]).collect(),
        }
    };
    let k1 = rhs(st);
    let k2 = rhs(&add(st, &k1, 0.5 * dt));
    let k3 = rhs(&add(st, &k2, 0.5 * dt));
    let k4 = rhs(&add(st, &k3, dt));
    LatticeState {
        q: (0..n).map(|i| st.q[i] + (dt / 6.0) * (k1.q[i] + 2.0 * k2.q[i] + 2.0 * k3.q[i] + k4.q[i])).collect(),
        p: (0..n).map(|i| st.p[i] + (dt / 6.0) * (k1.p[i] + 2.0 * k2.p[i] + 2.0 * k3.p[i] + k4.p[i])).collect(),
        s: (0..n).map(|i| st.s[i] + (dt / 6.0) * (k1.s[i] + 2.0 * k2.s[i] + 2.0 * k3.s[i] + k4.s[i])).collect(),
    }
}

fn run_benchmark() {
    let pr = OscParams {
        mass: 1.0,
        k_lin: 1.2,
        alpha: 0.8,
        gamma: 0.35,
        c_cap: 4.0,
        t0: 1.0,
        degen_eps: 0.0,
    };
    let st0 = OscState { q: 1.4, p: 0.9, s: 0.0 };
    let e0 = osc_energy(st0, pr);
    let (l_gs0, m_ge0) = osc_degeneracy_residuals(st0, pr);
    let dt = 0.08;
    let steps = 2000;

    // 1. Gonzalez Discrete-Gradient GENERIC
    let mut sg = st0;
    let mut max_de_gonz = 0.0_f64;
    let mut min_ds_gonz = f64::INFINITY;
    let mut s_viol_gonz = 0usize;
    let mut max_degen_l = l_gs0;
    let mut max_degen_m = m_ge0;
    for _ in 0..steps {
        let prev_s = sg.s;
        sg = osc_step_gonzalez_generic(sg, pr, dt);
        let de = (osc_energy(sg, pr) - e0).abs();
        let ds = sg.s - prev_s;
        if de > max_de_gonz { max_de_gonz = de; }
        if ds < min_ds_gonz { min_ds_gonz = ds; }
        if ds < -1e-15 { s_viol_gonz += 1; }
        let (rl, rm) = osc_degeneracy_residuals(sg, pr);
        if rl > max_degen_l { max_degen_l = rl; }
        if rm > max_degen_m { max_degen_m = rm; }
    }

    // 2. Coupled RK4
    let mut sr = st0;
    let mut max_de_rk4 = 0.0_f64;
    let mut min_ds_rk4 = f64::INFINITY;
    for _ in 0..steps {
        let prev_s = sr.s;
        sr = osc_step_rk4_coupled(sr, pr, dt);
        let de = (osc_energy(sr, pr) - e0).abs();
        let ds = sr.s - prev_s;
        if de > max_de_rk4 { max_de_rk4 = de; }
        if ds < min_ds_rk4 { min_ds_rk4 = ds; }
    }

    // 3. Naive Damped RK4 (mechanical only, ignores thermal sink)
    let mut sn = st0;
    let mut max_de_naive = 0.0_f64;
    for _ in 0..steps {
        sn = osc_step_rk4_naive_mech(sn, pr, dt);
        let de = (osc_energy(sn, pr) - e0).abs();
        if de > max_de_naive { max_de_naive = de; }
    }

    // 4. Zero-friction reversible control (gamma = 0)
    let pr_rev = OscParams { gamma: 0.0, ..pr };
    let mut sv = st0;
    let mut max_de_rev = 0.0_f64;
    let mut max_ds_rev = 0.0_f64;
    for _ in 0..steps {
        let prev_s = sv.s;
        sv = osc_step_gonzalez_generic(sv, pr_rev, dt);
        let de = (osc_energy(sv, pr_rev) - e0).abs();
        let ds = (sv.s - prev_s).abs();
        if de > max_de_rev { max_de_rev = de; }
        if ds > max_ds_rev { max_ds_rev = ds; }
    }

    // 5. Coupled 8-Node Viscoelastic + Heat-Conduction Lattice (5000 steps)
    let n = 8usize;
    let lat0 = LatticeState {
        q: (0..n).map(|i| 0.35 * ((i as f64) * 0.9).sin()).collect(),
        p: (0..n).map(|i| 0.45 * ((i as f64) * 1.1).cos()).collect(),
        s: (0..n).map(|i| 0.25 * (i as f64) / ((n - 1) as f64)).collect(),
    };
    let lat_e0 = lattice_energy(&lat0, 1.0, 0.5, 3.0, 1.0);
    let lat_p0 = lattice_momentum(&lat0);
    let mut lg = lat0.clone();
    let mut lr = lat0.clone();
    let mut lat_max_de_g = 0.0_f64;
    let mut lat_max_dp_g = 0.0_f64;
    let mut lat_min_ds_g = f64::INFINITY;
    let mut lat_s_viol_g = 0usize;
    let mut lat_max_de_r = 0.0_f64;
    let lat_dt = 0.05;
    let lat_steps = 5000;
    for _ in 0..lat_steps {
        let prev_s = lattice_entropy(&lg);
        lg = lattice_step_gonzalez_generic(&lg, 1.0, 0.5, 0.25, 0.15, 3.0, 1.0, lat_dt);
        let de = (lattice_energy(&lg, 1.0, 0.5, 3.0, 1.0) - lat_e0).abs();
        let dp = (lattice_momentum(&lg) - lat_p0).abs();
        let ds = lattice_entropy(&lg) - prev_s;
        if de > lat_max_de_g { lat_max_de_g = de; }
        if dp > lat_max_dp_g { lat_max_dp_g = dp; }
        if ds < lat_min_ds_g { lat_min_ds_g = ds; }
        if ds < -1e-15 { lat_s_viol_g += 1; }

        lr = lattice_step_rk4_coupled(&lr, 1.0, 0.5, 0.25, 0.15, 3.0, 1.0, lat_dt);
        let der = (lattice_energy(&lr, 1.0, 0.5, 3.0, 1.0) - lat_e0).abs();
        if der > lat_max_de_r { lat_max_de_r = der; }
    }

    println!("=== ROUND 6 GENERIC METRIPLECTIC ORACLE BENCHMARK ===");
    println!("OSC_DEGEN max_L_gradS={:.3e} max_M_gradE={:.3e}", max_degen_l, max_degen_m);
    println!("OSC_GONZALEZ max_dE={:.3e} min_dS={:.3e} s_viol={} final_S={:.6}", max_de_gonz, min_ds_gonz, s_viol_gonz, sg.s);
    println!("OSC_RK4_COUPLED max_dE={:.3e} min_dS={:.3e} ratio_vs_gonz={:.2e}", max_de_rk4, min_ds_rk4, max_de_rk4 / max_de_gonz.max(1e-16));
    println!("OSC_RK4_NAIVE max_dE={:.6} ratio_vs_gonz={:.2e}", max_de_naive, max_de_naive / max_de_gonz.max(1e-16));
    println!("OSC_REVERSIBLE_CTRL max_dE={:.3e} max_dS={:.3e}", max_de_rev, max_ds_rev);
    println!(
        "LATTICE_5000 gonz_dE={:.3e} gonz_dP={:.3e} gonz_min_dS={:.3e} gonz_sviol={} rk4_dE={:.3e} ratio={:.2e} final_S={:.6}",
        lat_max_de_g, lat_max_dp_g, lat_min_ds_g, lat_s_viol_g, lat_max_de_r,
        lat_max_de_r / lat_max_de_g.max(1e-16), lattice_entropy(&lg)
    );
}

fn epistemic_4d(gamma: f64, dt: f64, c_cap: f64, eps: f64) -> f64 {
    // Thermodynamic violation metric: |dE_tot| + 5.0 * max(0, -dS) over 25 Gonzalez steps
    let pr = OscParams {
        mass: 1.0,
        k_lin: 1.2,
        alpha: 0.6,
        gamma,
        c_cap: c_cap.max(0.5),
        t0: 1.0,
        degen_eps: eps,
    };
    let st0 = OscState { q: 1.1, p: 0.8, s: 0.0 };
    let e0 = osc_energy(st0, pr);
    let mut st = st0;
    let mut max_de = 0.0_f64;
    let mut max_neg_ds = 0.0_f64;
    for _ in 0..25 {
        let prev_s = st.s;
        st = osc_step_gonzalez_generic(st, pr, dt.max(0.01).min(0.15));
        let de = (osc_energy(st, pr) - e0).abs();
        let ds = st.s - prev_s;
        if de > max_de { max_de = de; }
        if -ds > max_neg_ds { max_neg_ds = -ds; }
    }
    max_de + 5.0 * max_neg_ds
}

fn epistemic_2d(gamma: f64, eps: f64) -> f64 {
    // Sharp 2D Thermodynamic Admissibility NonSmoothCusp at (gamma >= 0, eps = 0)
    // Combines 1st-Law degeneracy violation |dE| (V-cusp at eps=0) and 2nd-Law violation max(0, -dS) (hinge at gamma=0)
    epistemic_4d(gamma, 0.06, 3.0, eps)
}

fn emit_trajectory() {
    // Emit [t, q, dq] trajectory of thermomechanical GENERIC oscillator for LagrangianExtractorV18
    let pr = OscParams {
        mass: 1.0,
        k_lin: 1.5,
        alpha: 0.4,
        gamma: 0.0, // pure reversible Hamiltonian limit for clean symplectic Lagrangian extraction
        c_cap: 4.0,
        t0: 1.0,
        degen_eps: 0.0,
    };
    let mut st = OscState { q: 1.2, p: 0.0, s: 0.0 };
    let dt = 0.05;
    for k in 0..80 {
        let t = (k as f64) * dt;
        println!("{:.8},{:.8},{:.8}", t, st.q, st.p / pr.mass);
        st = osc_step_gonzalez_generic(st, pr, dt);
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        run_benchmark();
        return;
    }
    match args[1].as_str() {
        "--benchmark" => run_benchmark(),
        "--epistemic4d" => {
            if args.len() >= 6 {
                let g: f64 = args[2].parse().unwrap_or(0.3);
                let dt: f64 = args[3].parse().unwrap_or(0.05);
                let c: f64 = args[4].parse().unwrap_or(3.0);
                let eps: f64 = args[5].parse().unwrap_or(0.0);
                println!("{:.12e}", epistemic_4d(g, dt, c, eps));
            }
        }
        "--epistemic2d" => {
            if args.len() >= 4 {
                let g: f64 = args[2].parse().unwrap_or(0.3);
                let eps: f64 = args[3].parse().unwrap_or(0.0);
                println!("{:.12e}", epistemic_2d(g, eps));
            }
        }
        "--trajectory" => emit_trajectory(),
        _ => run_benchmark(),
    }
}
