// Stage 1: Blind Exact Rust Oracle for Hamilton-Jacobi-Bellman (HJB) Viscosity Solutions,
// Grid-Free O(d) Hopf-Lax Darbon-Osher Splitting, and Minimum-Joule Cubic-CMOS DVFS Control.
//
// Strictly zero twistor theory. Pure Rust std, compiled with `rustc -O`.
//
// Exposes two genuine walls of existing baselines:
//   Wall A: Grid-based Lax-Friedrichs FD HJB explodes as O(N^d) (infeasible past d=4) AND smears
//           sharp viscosity kinks & bang-bang switching walls via artificial numerical diffusion.
//   Wall B: Reactive threshold & tuned PID thermal/DVFS governors oscillate across thermal/deadline
//           switching walls, wasting cubic-CMOS Joules (P ~ alpha f^3) and spiking die temperature.
//
// Invents & evaluates:
//   1. Grid-Free O(d) Hopf-Lax Dual Splitting (Darbon-Osher FISTA + exact O(d) Thomas solve for
//      coupled tridiagonal SPD thermal matrix Q) for L1 Bang-Bang, Huber-Pontryagin, and Quadratic HJB.
//   2. Exact Closed-Form O(d) Proximal Operator for the Cubic-CMOS Pontryagin-Hopf-Lax Hamiltonian:
//        H_CMOS(p) = sup_{f in [f_min, f_max]} (p * f - alpha * f^3)
//      solving p + s * sqrt(p / (3*alpha)) = v in O(1) per domain via exact quadratic root in sqrt(p)!

use std::time::Instant;

/// Exact closed-form viscosity solution for quadratic HJB:
///   u_t + (1/2) ||grad u||_2^2 = 0,  u(x, 0) = (a/2) ||x||_2^2
fn exact_quadratic_hjb(x: &[f64], t: f64, a: f64) -> f64 {
    let norm_sq: f64 = x.iter().map(|&v| v * v).sum();
    0.5 * a * norm_sq / (1.0 + a * t)
}

/// Exact closed-form viscosity solution for L1 Bang-Bang HJB:
///   u_t + U * ||grad u||_1 = 0,  u(x, 0) = (a/2) ||x||_2^2
fn exact_l1_bang_bang_hjb(x: &[f64], t: f64, a: f64, u_cap: f64) -> f64 {
    let shift = u_cap * t;
    let mut sum = 0.0;
    for &xi in x {
        let s = xi.abs() - shift;
        if s > 0.0 {
            sum += 0.5 * a * s * s;
        }
    }
    sum
}

/// Exact closed-form viscosity solution for Huber-Pontryagin HJB:
///   u_t + sum_i psi_{U,r}(du/dx_i) = 0,  u(x, 0) = (a/2) ||x||_2^2
fn exact_huber_pontryagin_hjb(x: &[f64], t: f64, a: f64, r: f64, u_cap: f64) -> (f64, Vec<f64>, usize) {
    let thresh = (r / a + t) * u_cap;
    let mut val = 0.0;
    let mut a_star = Vec::with_capacity(x.len());
    let mut n_sat = 0usize;
    for &xi in x {
        let ax = xi.abs();
        let sgn = if xi >= 0.0 { 1.0 } else { -1.0 };
        if ax <= thresh {
            let p = a * xi / (1.0 + a * t / r);
            let h = 0.5 * p * p / r;
            val += xi * p - 0.5 * p * p / a - t * h;
            a_star.push(-p / r);
        } else {
            let p = a * (xi - sgn * u_cap * t);
            let h = u_cap * p.abs() - 0.5 * r * u_cap * u_cap;
            val += xi * p - 0.5 * p * p / a - t * h;
            a_star.push(-sgn * u_cap);
            n_sat += 1;
        }
    }
    (val, a_star, n_sat)
}

/// Exact O(d) Thomas solver for symmetric tridiagonal SPD matrix Q.
fn thomas_solve_tridiag(diag: &[f64], off: f64, rhs: &[f64], out: &mut [f64]) {
    let d = diag.len();
    if d == 1 {
        out[0] = rhs[0] / diag[0];
        return;
    }
    let mut c_prime = vec![0.0; d];
    let mut d_prime = vec![0.0; d];
    c_prime[0] = off / diag[0];
    d_prime[0] = rhs[0] / diag[0];
    for i in 1..d {
        let m = diag[i] - off * c_prime[i - 1];
        c_prime[i] = if i + 1 < d { off / m } else { 0.0 };
        d_prime[i] = (rhs[i] - off * d_prime[i - 1]) / m;
    }
    out[d - 1] = d_prime[d - 1];
    for i in (0..d - 1).rev() {
        out[i] = d_prime[i] - c_prime[i] * out[i + 1];
    }
}

/// Exact coordinatewise proximal operator of s * psi_{U,r}(p).
#[inline]
fn prox_huber_hamiltonian(v: f64, s: f64, r: f64, u_cap: f64) -> f64 {
    let av = v.abs();
    let sgn = if v >= 0.0 { 1.0 } else { -1.0 };
    let thresh = (r + s) * u_cap;
    if av <= thresh {
        if r <= 0.0 {
            0.0
        } else {
            v / (1.0 + s / r)
        }
    } else {
        sgn * (av - s * u_cap)
    }
}

/// Exact Closed-Form O(1) Proximal Operator for Cubic-CMOS Pontryagin Hamiltonian:
///   H_CMOS(p) = sup_{f in [f_min, f_max]} (p * f - alpha * f^3)
/// Solves argmin_p { (1/(2s)) (p - v)^2 + H_CMOS(p) } via exact quadratic root in sqrt(p)!
#[inline]
fn prox_cmos_cubic_hamiltonian(v: f64, s: f64, alpha: f64, f_min: f64, f_max: f64) -> f64 {
    let p_min = 3.0 * alpha * f_min * f_min;
    let p_max = 3.0 * alpha * f_max * f_max;
    let v_min = p_min + s * f_min;
    let v_max = p_max + s * f_max;
    if v <= v_min {
        v - s * f_min
    } else if v >= v_max {
        v - s * f_max
    } else {
        let c = s / (3.0 * alpha).sqrt();
        let u = 0.5 * (-c + (c * c + 4.0 * v).sqrt());
        u * u
    }
}

#[inline]
fn cmos_optimal_freq_from_costate(p: f64, alpha: f64, f_min: f64, f_max: f64) -> f64 {
    let p_min = 3.0 * alpha * f_min * f_min;
    let p_max = 3.0 * alpha * f_max * f_max;
    if p <= p_min {
        f_min
    } else if p >= p_max {
        f_max
    } else {
        (p / (3.0 * alpha)).sqrt()
    }
}

/// Grid-Free O(d) Hopf-Lax FISTA Solver for coupled tridiagonal SPD Q + Huber/L1 Hamiltonian.
fn hopf_lax_grid_free_fista(
    x: &[f64],
    t: f64,
    q_diag: &[f64],
    q_off: f64,
    r: f64,
    u_cap: f64,
    max_iters: usize,
) -> (f64, Vec<f64>, Vec<f64>, usize) {
    let d = x.len();
    let mut min_row = f64::INFINITY;
    for i in 0..d {
        let mut lb = q_diag[i];
        if i > 0 {
            lb -= q_off.abs();
        }
        if i + 1 < d {
            lb -= q_off.abs();
        }
        if lb < min_row {
            min_row = lb;
        }
    }
    let step = min_row.max(1e-6);

    let mut p = vec![0.0; d];
    let mut y = vec![0.0; d];
    let mut q_inv_y = vec![0.0; d];
    let mut p_next = vec![0.0; d];
    let mut tk = 1.0_f64;
    let mut iters_used = max_iters;

    for it in 0..max_iters {
        thomas_solve_tridiag(q_diag, q_off, &y, &mut q_inv_y);
        let mut diff_sq = 0.0;
        for i in 0..d {
            let v = y[i] - step * (q_inv_y[i] - x[i]);
            let pn = prox_huber_hamiltonian(v, step * t, r, u_cap);
            let dp = pn - p[i];
            diff_sq += dp * dp;
            p_next[i] = pn;
        }
        let tk_next = 0.5 * (1.0 + (1.0 + 4.0 * tk * tk).sqrt());
        let beta = (tk - 1.0) / tk_next;
        let mut restart_dot = 0.0;
        for i in 0..d {
            restart_dot += (y[i] - p_next[i]) * (p_next[i] - p[i]);
        }
        if restart_dot > 0.0 {
            tk = 1.0;
            for i in 0..d {
                y[i] = p_next[i];
                p[i] = p_next[i];
            }
        } else {
            tk = tk_next;
            for i in 0..d {
                y[i] = p_next[i] + beta * (p_next[i] - p[i]);
                p[i] = p_next[i];
            }
        }
        if diff_sq.sqrt() < 1e-13 * (1.0 + x.iter().map(|v| v * v).sum::<f64>().sqrt()) {
            iters_used = it + 1;
            break;
        }
    }

    thomas_solve_tridiag(q_diag, q_off, &p, &mut q_inv_y);
    let mut val = 0.0;
    let mut a_star = Vec::with_capacity(d);
    for i in 0..d {
        let pi = p[i];
        let h_i = if r <= 0.0 {
            u_cap * pi.abs()
        } else if pi.abs() <= r * u_cap {
            0.5 * pi * pi / r
        } else {
            u_cap * pi.abs() - 0.5 * r * u_cap * u_cap
        };
        val += x[i] * pi - 0.5 * pi * q_inv_y[i] - t * h_i;
        let ai = if r <= 0.0 {
            if pi > 1e-12 {
                -u_cap
            } else if pi < -1e-12 {
                u_cap
            } else {
                0.0
            }
        } else if pi.abs() <= r * u_cap {
            -pi / r
        } else if pi > 0.0 {
            -u_cap
        } else {
            u_cap
        };
        a_star.push(ai);
    }
    (val, p, a_star, iters_used)
}

/// Grid-Free O(d) Cubic-CMOS Hopf-Lax FISTA Solver for Coupled Thermal/DVFS Control!
/// Solves:
///   u(x, t_rem) = sup_{p >= 0} { <x, p> - 0.5 * p^T Q^{-1} p - t_rem * sum_i H_CMOS(p_i) }
/// and outputs exact Pontryagin optimal frequency f*_i = H'_CMOS(p*_i) in [f_min, f_max].
fn hopf_lax_cmos_dvfs_fista(
    x: &[f64],
    t_rem: f64,
    q_diag: &[f64],
    q_off: f64,
    alpha: f64,
    f_min: f64,
    f_max: f64,
    max_iters: usize,
) -> (Vec<f64>, Vec<f64>, usize) {
    let d = x.len();
    let mut min_row = f64::INFINITY;
    for i in 0..d {
        let mut lb = q_diag[i];
        if i > 0 {
            lb -= q_off.abs();
        }
        if i + 1 < d {
            lb -= q_off.abs();
        }
        if lb < min_row {
            min_row = lb;
        }
    }
    let step = min_row.max(1e-6);

    let mut p: Vec<f64> = (0..d)
        .map(|i| {
            let f_est = (x[i] / t_rem.max(1e-3)).clamp(f_min, f_max);
            3.0 * alpha * f_est * f_est
        })
        .collect();
    let mut y = p.clone();
    let mut q_inv_y = vec![0.0; d];
    let mut p_next = vec![0.0; d];
    let mut tk = 1.0_f64;
    let mut iters_used = max_iters;

    for it in 0..max_iters {
        thomas_solve_tridiag(q_diag, q_off, &y, &mut q_inv_y);
        let mut diff_sq = 0.0;
        for i in 0..d {
            let v = y[i] - step * (q_inv_y[i] - x[i]);
            let pn = prox_cmos_cubic_hamiltonian(v, step * t_rem, alpha, f_min, f_max).max(0.0);
            let dp = pn - p[i];
            diff_sq += dp * dp;
            p_next[i] = pn;
        }
        let tk_next = 0.5 * (1.0 + (1.0 + 4.0 * tk * tk).sqrt());
        let beta = (tk - 1.0) / tk_next;
        let mut restart_dot = 0.0;
        for i in 0..d {
            restart_dot += (y[i] - p_next[i]) * (p_next[i] - p[i]);
        }
        if restart_dot > 0.0 {
            tk = 1.0;
            for i in 0..d {
                y[i] = p_next[i];
                p[i] = p_next[i];
            }
        } else {
            tk = tk_next;
            for i in 0..d {
                y[i] = p_next[i] + beta * (p_next[i] - p[i]);
                p[i] = p_next[i];
            }
        }
        if diff_sq.sqrt() < 1e-11 {
            iters_used = it + 1;
            break;
        }
    }

    let f_star: Vec<f64> = p
        .iter()
        .map(|&pi| cmos_optimal_freq_from_costate(pi, alpha, f_min, f_max))
        .collect();
    (f_star, p, iters_used)
}

/// 2D Lax-Friedrichs Finite-Difference Grid HJB Solver (Baseline exposing Wall A!)
fn lax_friedrichs_2d_l1(n: usize, l_bound: f64, t_final: f64, a: f64, u_cap: f64) -> (Vec<f64>, f64, usize) {
    let dx = 2.0 * l_bound / ((n - 1) as f64);
    let dt_max = 0.45 * dx / (2.0 * u_cap);
    let n_steps = (t_final / dt_max).ceil().max(1.0) as usize;
    let dt = t_final / (n_steps as f64);

    let mut u = vec![0.0; n * n];
    let mut u_next = vec![0.0; n * n];
    let coord = |idx: usize| -> f64 { -l_bound + (idx as f64) * dx };

    for j in 0..n {
        let y = coord(j);
        for i in 0..n {
            let x = coord(i);
            u[j * n + i] = 0.5 * a * (x * x + y * y);
        }
    }

    for step in 0..n_steps {
        let t_now = ((step + 1) as f64) * dt;
        for j in 0..n {
            let y = coord(j);
            for i in 0..n {
                let x = coord(i);
                if i == 0 || i == n - 1 || j == 0 || j == n - 1 {
                    u_next[j * n + i] = exact_l1_bang_bang_hjb(&[x, y], t_now, a, u_cap);
                } else {
                    let u_e = u[j * n + (i + 1)];
                    let u_w = u[j * n + (i - 1)];
                    let u_n = u[(j + 1) * n + i];
                    let u_s = u[(j - 1) * n + i];
                    let ux = (u_e - u_w) / (2.0 * dx);
                    let uy = (u_n - u_s) / (2.0 * dx);
                    let u_avg = 0.25 * (u_e + u_w + u_n + u_s);
                    let ham = u_cap * (ux.abs() + uy.abs());
                    u_next[j * n + i] = u_avg - dt * ham;
                }
            }
        }
        std::mem::swap(&mut u, &mut u_next);
    }

    (u, dx, n_steps)
}

/// Wall B: Coupled d-Domain Apple Silicon Thermal & Frame-Deadline DVFS Simulator
/// Exact physical work & CMOS thermal dynamics over 10 consecutive frames (60 sub-steps/frame = 600 ticks):
///   Remaining frame work:  x_i(k+1) = max(0, x_i(k) - dt * f_i(k) + dt * burst_i(k))
///   CMOS power:            P_i(f_i) = alpha * f_i^3 + p_leak * f_i
///   Thermal RC network:    T_i(k+1) = T_i(k) + dt * (c_heat * P_i - c_cool * (T_i - T_amb) + kappa * Laplacian(T)_i)
///   Thermal throttle:      if T_i >= T_crit (85 C), hardware PMU forces f_i <= 0.70!
struct SimMetrics {
    total_joules: f64,
    peak_temp_c: f64,
    thermal_throttle_ticks: usize,
    missed_frame_deadlines: usize,
    max_final_deficit: f64,
    elapsed_us: f64,
}

fn run_dvfs_simulation(d: usize, mode: &str) -> SimMetrics {
    let frames = 8usize;
    let substeps = 25usize;
    let dt = 0.04_f64; // 1.0 normalized time unit per frame (e.g. 8.33 ms @ 120 FPS)
    let f_min = 0.45_f64;
    let f_max = 2.15_f64;
    let alpha = 1.0_f64;
    let p_leak = 0.15_f64;
    let t_amb = 35.0_f64;
    let t_crit = 82.0_f64;

    // Terminal penalty matrix Q (strongly penalizes unfinished work at deadline + mild neighbor thermal coupling)
    let q_diag: Vec<f64> = vec![850.0; d];
    let q_off = -25.0_f64;

    let mut temp = vec![50.0_f64; d];
    let mut total_joules = 0.0_f64;
    let mut peak_temp = 0.0_f64;
    let mut thermal_throttle_ticks = 0usize;
    let mut missed_frame_deadlines = 0usize;
    let mut max_final_deficit = 0.0_f64;

    let t0 = Instant::now();
    for frame in 0..frames {
        // Fresh heterogeneous workload per domain at start of frame
        let mut x: Vec<f64> = (0..d)
            .map(|i| {
                let wave = ((frame as f64) * 0.9 + (i as f64) * 0.61).sin().abs();
                0.85 + 0.55 * wave // requires avg freq ~ 1.05..1.50 (well within [0.45, 2.15], but bursting spikes temp!)
            })
            .collect();
        let mut pid_int = vec![0.0; d];
        let mut pid_prev = x.clone();

        for step in 0..substeps {
            let t_rem = ((substeps - step) as f64) * dt;
            // Mid-frame shader/ANE micro-burst at steps 8..12
            let burst_active = (8..12).contains(&step);

            let f_req: Vec<f64> = match mode {
                "threshold" => {
                    // Classic Reactive Threshold / Race-to-Idle Governor:
                    // Races at f_max while backlog > 0.05, drops to f_min once done!
                    (0..d)
                        .map(|i| {
                            if temp[i] > 78.0 {
                                f_min
                            } else if x[i] > 0.04 {
                                f_max
                            } else {
                                f_min
                            }
                        })
                        .collect()
                }
                "pid" => {
                    // Tuned Reactive PID Governor (tracks backlog without horizon-aware HJB pacing):
                    let kp = 2.1;
                    let ki = 0.35;
                    let kd = 0.08;
                    (0..d)
                        .map(|i| {
                            pid_int[i] += x[i] * dt;
                            let deriv = (x[i] - pid_prev[i]) / dt;
                            pid_prev[i] = x[i];
                            let thermal_brake = if temp[i] > 76.0 { 0.25 * (temp[i] - 76.0) } else { 0.0 };
                            let f = f_min + kp * x[i] + ki * pid_int[i] + kd * deriv - thermal_brake;
                            f.clamp(f_min, f_max)
                        })
                        .collect()
                }
                "hopf_lax_hjb" => {
                    // Holiday Grid-Free O(d) Cubic-CMOS Hopf-Lax HJB Optimal Governor!
                    // Uses exact remaining frame horizon t_rem, coupled thermal-aware Q, and
                    // exact closed-form cubic-CMOS proximal splitting!
                    let mut x_eff = vec![0.0; d];
                    for i in 0..d {
                        // Anticipate small thermal cushion only if approaching T_crit
                        let therm_adj = if temp[i] > 77.0 {
                            0.015 * (temp[i] - 77.0)
                        } else {
                            0.0
                        };
                        x_eff[i] = (x[i] - therm_adj).max(0.0);
                    }
                    let (f_star, _p_star, _iters) = hopf_lax_cmos_dvfs_fista(
                        &x_eff,
                        t_rem.max(dt),
                        &q_diag,
                        q_off,
                        alpha,
                        f_min,
                        f_max,
                        35,
                    );
                    f_star
                }
                _ => vec![f_min; d],
            };

            let temp_prev = temp.clone();
            for i in 0..d {
                // Hardware PMU thermal safety clamp if die exceeds T_crit
                let mut f_actual = f_req[i].clamp(f_min, f_max);
                if temp_prev[i] >= t_crit {
                    thermal_throttle_ticks += 1;
                    if f_actual > 0.70 {
                        f_actual = 0.70;
                    }
                }
                let power = alpha * f_actual * f_actual * f_actual + p_leak * f_actual;
                total_joules += power * dt;

                let arrival = if burst_active {
                    0.45 * (1.0 + 0.2 * ((i as f64) * 1.3).cos())
                } else {
                    0.0
                };
                x[i] = (x[i] + dt * (arrival - f_actual)).max(0.0);

                let left = if i > 0 { temp_prev[i - 1] } else { temp_prev[0] };
                let right = if i + 1 < d { temp_prev[i + 1] } else { temp_prev[d - 1] };
                let heat_in = 13.5 * power;
                let cool_out = 0.90 * (temp_prev[i] - t_amb);
                let diff = 0.55 * (left + right - 2.0 * temp_prev[i]);
                temp[i] = temp_prev[i] + dt * (heat_in - cool_out + diff);
                if temp[i] > peak_temp {
                    peak_temp = temp[i];
                }
            }
        }

        // Check end-of-frame deadline across all d domains
        let mut frame_missed = false;
        for &xi in &x {
            if xi > max_final_deficit {
                max_final_deficit = xi;
            }
            if xi > 0.03 {
                frame_missed = true;
            }
        }
        if frame_missed {
            missed_frame_deadlines += 1;
        }
    }
    let elapsed_us = t0.elapsed().as_secs_f64() * 1e6;

    SimMetrics {
        total_joules,
        peak_temp_c: peak_temp,
        thermal_throttle_ticks,
        missed_frame_deadlines,
        max_final_deficit,
        elapsed_us,
    }
}

fn main() {
    println!("==========================================================================");
    println!("STAGE 1: BLIND EXACT RUST ORACLE — HOPF-LAX HJB & MINIMUM-JOULE DVFS");
    println!("==========================================================================");

    // 1. Exactness Verification on Closed-Form Quadratic HJB (d = 1..32)
    println!("\n[1] EXACT CLOSED-FORM QUADRATIC HJB (d = 1..32, ZERO GRID):");
    for &d in &[1usize, 2, 4, 8, 16, 32] {
        let x: Vec<f64> = (0..d).map(|i| 1.25 * ((i as f64 + 1.0) * 0.41).sin()).collect();
        let t = 0.75;
        let a = 2.0;
        let q_diag = vec![a; d];
        let exact = exact_quadratic_hjb(&x, t, a);
        let t0 = Instant::now();
        let (hl_val, _p, _a, iters) = hopf_lax_grid_free_fista(&x, t, &q_diag, 0.0, 1.0, 1e6, 200);
        let us = t0.elapsed().as_secs_f64() * 1e6;
        let err = (hl_val - exact).abs();
        println!(
            "  d={:2} | exact={:.12} | hopf_lax={:.12} | abs_err={:.3e} | iters={:2} | time={:6.2} us",
            d, exact, hl_val, err, iters, us
        );
    }

    // 2. Wall A: 2D Sharp Viscosity Kink (L1 Bang-Bang HJB) — Lax-Friedrichs Grid vs Grid-Free Hopf-Lax
    println!("\n[2] WALL A — SHARP VISCOSITY KINK (L1 BANG-BANG HJB, d=2):");
    let t_kink = 0.6;
    let a_kink = 1.5;
    let u_kink = 1.0;
    let l_bound = 2.5;
    for &n in &[33usize, 65usize, 129usize] {
        let t0 = Instant::now();
        let (u_lf, dx, n_steps) = lax_friedrichs_2d_l1(n, l_bound, t_kink, a_kink, u_kink);
        let lf_ms = t0.elapsed().as_secs_f64() * 1e3;

        let mut max_err_lf = 0.0_f64;
        let mut kink_err_lf = 0.0_f64;
        let mut max_err_hl = 0.0_f64;
        let q_diag = [a_kink, a_kink];

        for j in 2..(n - 2) {
            let y = -l_bound + (j as f64) * dx;
            for i in 2..(n - 2) {
                let x = -l_bound + (i as f64) * dx;
                let ex = exact_l1_bang_bang_hjb(&[x, y], t_kink, a_kink, u_kink);
                let err_lf = (u_lf[j * n + i] - ex).abs();
                if err_lf > max_err_lf {
                    max_err_lf = err_lf;
                }
                if (x.abs() - u_kink * t_kink).abs() < dx && (y.abs() - u_kink * t_kink).abs() < dx {
                    if err_lf > kink_err_lf {
                        kink_err_lf = err_lf;
                    }
                }
            }
        }
        let t1 = Instant::now();
        for idx in 0..64 {
            let x = -1.5 + 3.0 * (idx as f64) / 63.0;
            let y = u_kink * t_kink;
            let ex = exact_l1_bang_bang_hjb(&[x, y], t_kink, a_kink, u_kink);
            let (hl, _, _, _) = hopf_lax_grid_free_fista(&[x, y], t_kink, &q_diag, 0.0, 0.0, u_kink, 200);
            let err_hl = (hl - ex).abs();
            if err_hl > max_err_hl {
                max_err_hl = err_hl;
            }
        }
        let hl_us_per_pt = t1.elapsed().as_secs_f64() * 1e6 / 64.0;
        println!(
            "  Grid {:3}x{:3} ({:6} nodes, {:3} steps) | LF_time={:7.2} ms | LF_max_err={:.4e} | LF_kink_err={:.4e} | HL_max_err={:.3e} | HL_pt={:.2} us",
            n, n, n * n, n_steps, lf_ms, max_err_lf, kink_err_lf, max_err_hl, hl_us_per_pt
        );
    }

    // 3. High-Dimensional Scaling of Grid-Free Hopf-Lax (d = 2..32, Coupled SPD Q + Huber Bang-Bang)
    println!("\n[3] CURSE OF DIMENSIONALITY BROKEN — O(d) HOPF-LAX SCALING (d = 2..32):");
    for &d in &[2usize, 4, 8, 16, 32] {
        let x: Vec<f64> = (0..d).map(|i| 0.4 + 1.1 * ((i as f64) * 0.57).cos()).collect();
        let q_diag = vec![2.5; d];
        let q_off = -0.3;
        let t0 = Instant::now();
        let (val, _p, a_star, iters) = hopf_lax_grid_free_fista(&x, 0.65, &q_diag, q_off, 0.8, 0.75, 250);
        let us = t0.elapsed().as_secs_f64() * 1e6;
        let n_sat = a_star.iter().filter(|&&a| (a.abs() - 0.75).abs() < 1e-6).count();
        let (ex_unc, _, n_sat_ex) = exact_huber_pontryagin_hjb(&x, 0.65, 2.5, 0.8, 0.75);
        let (hl_unc, _, _, _) = hopf_lax_grid_free_fista(&x, 0.65, &q_diag, 0.0, 0.8, 0.75, 250);
        let grid_nodes_log10 = (d as f64) * (65.0_f64).log10();
        println!(
            "  d={:2} | 65^d ~ 10^{:4.1} nodes | HL_coupled={:8.4} ({:2}/{:2} sat, {:2} iters, {:6.2} us) | uncoupled_err={:.3e} (sat={})",
            d, grid_nodes_log10, val, n_sat, d, iters, us, (hl_unc - ex_unc).abs(), n_sat_ex
        );
    }

    // 4. Wall B: Minimum-Joule Multi-Core Cubic-CMOS Thermal/DVFS Control Head-to-Head (d = 4, 8, 16, 32)
    println!("\n[4] WALL B — MINIMUM-JOULE CUBIC-CMOS MULTI-CORE THERMAL/DVFS HEAD-TO-HEAD:");
    for &d in &[4usize, 8, 16, 32] {
        let m_thr = run_dvfs_simulation(d, "threshold");
        let m_pid = run_dvfs_simulation(d, "pid");
        let m_hl = run_dvfs_simulation(d, "hopf_lax_hjb");
        let save_vs_thr = 100.0 * (1.0 - m_hl.total_joules / m_thr.total_joules);
        let save_vs_pid = 100.0 * (1.0 - m_hl.total_joules / m_pid.total_joules);
        println!("  --- d = {} Apple Silicon Thermal/DVFS Domains (8 frames x 25 ticks) ---", d);
        println!(
            "    Naive Threshold: Joules={:7.2} J | PeakT={:5.1} C | Throt={:4} | Missed={}/8 | MaxDef={:.4} | time={:6.1} us",
            m_thr.total_joules, m_thr.peak_temp_c, m_thr.thermal_throttle_ticks, m_thr.missed_frame_deadlines, m_thr.max_final_deficit, m_thr.elapsed_us
        );
        println!(
            "    Reactive PID:    Joules={:7.2} J | PeakT={:5.1} C | Throt={:4} | Missed={}/8 | MaxDef={:.4} | time={:6.1} us",
            m_pid.total_joules, m_pid.peak_temp_c, m_pid.thermal_throttle_ticks, m_pid.missed_frame_deadlines, m_pid.max_final_deficit, m_pid.elapsed_us
        );
        println!(
            "    Hopf-Lax CMOS:   Joules={:7.2} J | PeakT={:5.1} C | Throt={:4} | Missed={}/8 | MaxDef={:.4} | time={:6.1} us | Save: {:+.1}% vs Thr, {:+.1}% vs PID",
            m_hl.total_joules, m_hl.peak_temp_c, m_hl.thermal_throttle_ticks, m_hl.missed_frame_deadlines, m_hl.max_final_deficit, m_hl.elapsed_us, save_vs_thr, save_vs_pid
        );
    }
}
