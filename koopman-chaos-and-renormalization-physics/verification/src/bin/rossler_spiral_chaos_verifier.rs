// Pure-Rust exact numerical oracle for Rossler 3D Continuous Strange Attractor,
// Exact Fixed-Point Algebra, Chaotic Exponential Separation (c=5.7), and Sub-Chaotic Limit-Cycle Wall (c=2.5).
// Zero external crates, compiled with rustc -O.

fn rk4_rossler(mut s: [f64; 3], a: f64, b: f64, c: f64, dt: f64, steps: usize) -> [f64; 3] {
    let f = |u: [f64; 3]| -> [f64; 3] {
        [-u[1] - u[2], u[0] + a * u[1], b + u[2] * (u[0] - c)]
    };
    for _ in 0..steps {
        let k1 = f(s);
        let s2 = [s[0] + 0.5 * dt * k1[0], s[1] + 0.5 * dt * k1[1], s[2] + 0.5 * dt * k1[2]];
        let k2 = f(s2);
        let s3 = [s[0] + 0.5 * dt * k2[0], s[1] + 0.5 * dt * k2[1], s[2] + 0.5 * dt * k2[2]];
        let k3 = f(s3);
        let s4 = [s[0] + dt * k3[0], s[1] + dt * k3[1], s[2] + dt * k3[2]];
        let k4 = f(s4);
        for i in 0..3 {
            s[i] += (dt / 6.0) * (k1[i] + 2.0 * k2[i] + 2.0 * k3[i] + k4[i]);
        }
    }
    s
}

fn dist3(u: [f64; 3], v: [f64; 3]) -> f64 {
    ((u[0] - v[0]).powi(2) + (u[1] - v[1]).powi(2) + (u[2] - v[2]).powi(2)).sqrt()
}

fn main() {
    let (a, b, c_chaos) = (0.2_f64, 0.2_f64, 5.7_f64);

    // 1. Exact Fixed-Point Algebra for Rossler:
    //    y* = (-c +/- sqrt(c^2 - 4*a*b)) / (2*a), x* = -a*y*, z* = -y*
    let disc = (c_chaos * c_chaos - 4.0 * a * b).sqrt();
    let ym = (-c_chaos + disc) / (2.0 * a); // inner spiral equilibrium
    let xm = -a * ym;
    let zm = -ym;
    let fp_res = (-ym - zm).abs().max((xm + a * ym).abs()).max((b + zm * (xm - c_chaos)).abs());
    // Exact divergence at inner fixed point: div F = a + x* - c < 0 (dissipative phase-space contraction!)
    let div_inner = a + xm - c_chaos;

    // 2. Chaotic Regime (c = 5.7): transient settle T = 50, then track two trajectories eps = 1e-6 apart for T = 160!
    let dt = 0.01_f64;
    let base = rk4_rossler([1.0, 1.0, 1.0], a, b, c_chaos, dt, 5000);
    let eps = 1.0e-6_f64;
    let pert0 = [base[0] + eps, base[1], base[2]];
    let end_a = rk4_rossler(base, a, b, c_chaos, dt, 16000);
    let end_b = rk4_rossler(pert0, a, b, c_chaos, dt, 16000);
    let chaos_sep = dist3(end_a, end_b);
    let chaos_amp = chaos_sep / eps; // > 10^6x amplification (macroscopic separation > 1.0!)

    // 3. HONEST FAILURE WALL: Sub-Chaotic Periodic Limit-Cycle Regime (c = 2.0 < c_chaos)!
    //    Exact same eps = 1e-6 perturbation after identical transient + T = 160 evolution stays
    //    microscopically locked (periodic limit cycle, zero positive Lyapunov exponent, sep < 1e-4!)
    let c_per = 2.0_f64;
    let base_p = rk4_rossler([1.0, 1.0, 1.0], a, b, c_per, dt, 5000);
    let pert_p0 = [base_p[0] + eps, base_p[1], base_p[2]];
    let end_pa = rk4_rossler(base_p, a, b, c_per, dt, 16000);
    let end_pb = rk4_rossler(pert_p0, a, b, c_per, dt, 16000);
    let wall_per_sep = dist3(end_pa, end_pb);
    let wall_chaos_vs_per = chaos_sep / wall_per_sep;

    println!("=== ROSSLER 3D STRANGE ATTRACTOR & SUB-CHAOTIC LIMIT-CYCLE WALL ORACLE ===");
    println!("Fixed point(c=5.7): res={:.3e}, div_F(inner)={:.6} < 0 (dissipative!)", fp_res, div_inner);
    println!("Chaos(c=5.7, eps=1e-6, T=160): sep={:.6} (amp={:.2e}x!)", chaos_sep, chaos_amp);
    println!("wall_subchaotic_limit_cycle(c=2.0, T=160): sep={:.3e} ({:.2e}x smaller than chaos!)",
             wall_per_sep, wall_chaos_vs_per);

    assert!(fp_res < 1.0e-14 && div_inner < -5.4);
    assert!(chaos_sep > 1.0 && chaos_amp > 1.0e6);
    assert!(wall_per_sep < 1.0e-4 && wall_chaos_vs_per > 1.0e4);
    println!("ALL ROSSLER STRANGE ATTRACTOR & LIMIT-CYCLE WALL CHECKS PASSED");
}
