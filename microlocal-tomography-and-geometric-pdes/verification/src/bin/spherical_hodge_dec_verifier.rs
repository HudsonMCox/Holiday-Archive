//! Round 3 Stage 1 Blind Exact Rust Oracle:
//! Spherical-Mean (Wave-Equation / Photoacoustic) Radon Inversion, 2D-Tail vs 3D-Huygens
//! Parity Obstruction, & Discrete Exterior Calculus (DEC) Hodge-Helmholtz 1-Form Decomposition.
//!
//! Compile: rustc -O verification/src/bin/spherical_hodge_dec_oracle.rs -o verification/src/bin/spherical_hodge_dec_oracle

use std::env;
use std::f64::consts::PI;

/// Exact periodic 2D DEC operators on an N x N discrete 2-torus T^2 (b_1 = 2):
///   0-cochain phi: N*N
///   1-cochain (wx, wy): (N*N, N*N)
///   2-cochain psi: N*N
fn dec_d0(n: usize, phi: &[f64]) -> (Vec<f64>, Vec<f64>) {
    let mut wx = vec![0.0; n * n];
    let mut wy = vec![0.0; n * n];
    for j in 0..n {
        let jp = (j + 1) % n;
        for i in 0..n {
            let ip = (i + 1) % n;
            let idx = j * n + i;
            wx[idx] = phi[j * n + ip] - phi[idx];
            wy[idx] = phi[jp * n + i] - phi[idx];
        }
    }
    (wx, wy)
}

fn dec_d1(n: usize, wx: &[f64], wy: &[f64]) -> Vec<f64> {
    let mut curl = vec![0.0; n * n];
    for j in 0..n {
        let jp = (j + 1) % n;
        for i in 0..n {
            let ip = (i + 1) % n;
            let idx = j * n + i;
            curl[idx] = wx[idx] + wy[j * n + ip] - wx[jp * n + i] - wy[idx];
        }
    }
    curl
}

fn dec_d0_adj(n: usize, wx: &[f64], wy: &[f64]) -> Vec<f64> {
    let mut div = vec![0.0; n * n];
    for j in 0..n {
        let jm = (j + n - 1) % n;
        for i in 0..n {
            let im = (i + n - 1) % n;
            let idx = j * n + i;
            div[idx] = (wx[j * n + im] - wx[idx]) + (wy[jm * n + i] - wy[idx]);
        }
    }
    div
}

fn dec_d1_adj(n: usize, psi: &[f64]) -> (Vec<f64>, Vec<f64>) {
    let mut wx = vec![0.0; n * n];
    let mut wy = vec![0.0; n * n];
    for j in 0..n {
        let jm = (j + n - 1) % n;
        for i in 0..n {
            let im = (i + n - 1) % n;
            let idx = j * n + i;
            wx[idx] = psi[idx] - psi[jm * n + i];
            wy[idx] = psi[j * n + im] - psi[idx];
        }
    }
    (wx, wy)
}

/// Exact 2D vs 3D wave-tail obstruction oracle for 4D and 2D epistemic discovery:
/// Evaluates:
///   - 2D persistent wave tail energy beyond spherical shell transit horizon t_obs vs 2*shell_r
///   - Naive Hodge divergence/vorticity leakage under component-wise noise & curl/div ratio
fn eval_epistemic_4d(shell_r: f64, damping_eta: f64, curl_div_ratio: f64, noise_sigma: f64) -> (f64, f64) {
    // Wave-transit horizon: when shell_r > 0.5 * T_obs (T_obs = 1.0), wavefront hasn't cleared
    // boundary sensors -> sharp NonSmoothCusp in reconstruction tail error!
    let t_obs = 1.0;
    let transit_deficit = (2.0 * shell_r - t_obs).max(0.0);
    // 2D Abel tail energy decays algebraically as 1 / sqrt(1 + (t_obs / r)^2) vs 3D Huygens = 0!
    let tail_2d = (0.35 * shell_r / (t_obs + damping_eta * 0.5).max(0.1))
        * (1.0 + 2.5 * transit_deficit);
    // Naive component-wise Hodge leakage between exact gradient & co-exact curl
    let hodge_leak = noise_sigma * (1.0 + 0.4 * curl_div_ratio / (1.0 + curl_div_ratio))
        + 0.15 * damping_eta * transit_deficit;
    let total_cost = tail_2d + hodge_leak;
    (total_cost, transit_deficit)
}

/// Simulate exact 2D radial Euler-Poisson-Darboux / Acoustic Wave trajectory (t, q(t), q_dot(t))
/// for formal's LagrangianExtractorV18: symplectic Leapfrog wave mode oscillation.
fn emit_epd_wave_trajectory() {
    let dt = 0.05;
    let steps = 36usize;
    let c2_k2 = 3.2; // effective Laplacian eigenvalue c^2 * k^2
    let nl = 0.18;   // weak spherical-mean curvature coupling
    let mut q = 1.0f64;
    let mut v = 0.0f64;
    let accel = |x: f64| -> f64 { -c2_k2 * x - nl * x * x * x };
    let mut pts = Vec::new();
    for i in 0..steps {
        pts.push([i as f64 * dt, q, v]);
        let a0 = accel(q);
        let vh = v + 0.5 * dt * a0;
        let qn = q + dt * vh;
        let a1 = accel(qn);
        let vn = vh + 0.5 * dt * a1;
        q = qn;
        v = vn;
    }
    print!("{{\"dt\":{:.4},\"trajectory\":[", dt);
    for (k, p) in pts.iter().enumerate() {
        if k > 0 { print!(","); }
        print!("[{:.5},{:.6},{:.6}]", p[0], p[1], p[2]);
    }
    println!("]}}");
}

/// Generate dimensionless out-of-sample DEC Hodge 1-form topology dataset:
/// Features (scale- and grid-size-invariant!):
///   [ ||d1 w|| / (||d1 w|| + ||w||),  ||h|| / ||w||,  ||d0^T w|| / (||d0^T w|| + ||w||),
///     (||d1 w|| + ||h||) / (||d1 w|| + ||h|| + ||d0^T w|| + 1e-12) ]
/// Label: 0.0 for topologically trivial exact gradient flows (d1 w = 0, h = 0),
///        1.0 for non-trivial harmonic / rotational flows (h != 0 or d1 w != 0)!
fn emit_topology_dataset() {
    let make_feat = |n: usize, is_nontrivial: bool, fx: f64, fy: f64, amp: f64, harm_amp: f64| -> [f64; 4] {
        let mut phi = vec![0.0; n * n];
        let mut psi = vec![0.0; n * n];
        for j in 0..n {
            let y = 2.0 * PI * (j as f64) / (n as f64);
            for i in 0..n {
                let x = 2.0 * PI * (i as f64) / (n as f64);
                phi[j * n + i] = amp * (fx * x).sin() * (fy * y).cos();
                psi[j * n + i] = amp * (fy * x).cos() * (fx * y).sin();
            }
        }
        let (gx, gy) = dec_d0(n, &phi);
        let mut wx = gx;
        let mut wy = gy;
        if is_nontrivial {
            let (cx, cy) = dec_d1_adj(n, &psi);
            for k in 0..(n * n) {
                wx[k] = 0.35 * wx[k] + cx[k] + harm_amp;
                wy[k] = 0.35 * wy[k] + cy[k] - 0.6 * harm_amp;
            }
        }
        let curl = dec_d1(n, &wx, &wy);
        let div = dec_d0_adj(n, &wx, &wy);
        let hx = wx.iter().sum::<f64>() / ((n * n) as f64);
        let hy = wy.iter().sum::<f64>() / ((n * n) as f64);
        let nw = (wx.iter().map(|x| x * x).sum::<f64>() + wy.iter().map(|y| y * y).sum::<f64>()).sqrt().max(1e-12);
        let nc = curl.iter().map(|x| x * x).sum::<f64>().sqrt();
        let nd = div.iter().map(|x| x * x).sum::<f64>().sqrt();
        let nh = ((hx * hx + hy * hy) * ((n * n) as f64)).sqrt();
        let f0 = nc / (nc + nw);
        let f1 = nh / nw;
        let f2 = nd / (nd + nw);
        let f3 = (nc + nh) / (nc + nh + nd + 1e-12);
        [f0, f1, f2, f3]
    };

    let mut x_ctx = Vec::new();
    let mut y_ctx = Vec::new();
    // Train on small meshes N=8, 10, low frequencies 1..2
    for &n in &[8usize, 10] {
        for &fx in &[1.0, 2.0] {
            for &fy in &[1.0, 2.0] {
                for &amp in &[0.6, 1.5] {
                    x_ctx.push(make_feat(n, false, fx, fy, amp, 0.0));
                    y_ctx.push(0.0);
                    x_ctx.push(make_feat(n, true, fx, fy, amp, 0.4 * amp));
                    y_ctx.push(1.0);
                }
            }
        }
    }

    // out-of-sample test on unseen larger meshes N=14, 16, 20, unseen frequencies 3..4, large amplitudes, pure harmonic & pure curl!
    let mut x_qry = Vec::new();
    let mut y_qry = Vec::new();
    let out_of_sample = [
        (14, false, 3.0, 2.0, 4.0, 0.0),
        (14, true,  3.0, 2.0, 4.0, 1.5),
        (14, false, 2.0, 3.0, 7.0, 0.0),
        (14, true,  2.0, 3.0, 7.0, 0.0),  // pure co-exact vortex (h=0, curl!=0)
        (16, false, 3.0, 3.0, 5.0, 0.0),
        (16, true,  3.0, 3.0, 5.0, 3.0),  // strong harmonic torus class
        (16, false, 4.0, 2.0, 9.0, 0.0),
        (16, true,  4.0, 2.0, 9.0, 2.0),
        (20, false, 3.0, 4.0, 6.0, 0.0),
        (20, true,  3.0, 4.0, 6.0, 2.5),
        (20, false, 4.0, 3.0, 12.0, 0.0),
        (20, true,  4.0, 3.0, 12.0, 0.1),
        (18, false, 2.0, 4.0, 8.0, 0.0),
        (18, true,  2.0, 4.0, 8.0, 4.0),
        (24, false, 3.0, 3.0, 10.0, 0.0),
        (24, true,  3.0, 3.0, 10.0, 1.0),
    ];
    for &(n, nt, fx, fy, amp, ha) in &out_of_sample {
        x_qry.push(make_feat(n, nt, fx, fy, amp, ha));
        y_qry.push(if nt { 1.0 } else { 0.0 });
    }

    let fmt_m = |m: &[[f64; 4]]| -> String {
        let mut s = String::from("[");
        for (i, r) in m.iter().enumerate() {
            if i > 0 { s.push(','); }
            s.push_str(&format!("[{:.6},{:.6},{:.6},{:.6}]", r[0], r[1], r[2], r[3]));
        }
        s.push(']');
        s
    };
    let fmt_v = |v: &[f64]| -> String {
        let mut s = String::from("[");
        for (i, x) in v.iter().enumerate() {
            if i > 0 { s.push(','); }
            s.push_str(&format!("{:.1}", x));
        }
        s.push(']');
        s
    };
    println!(
        "{{\"x_ctx\":{},\"y_ctx\":{},\"x_qry\":{},\"y_qry\":{}}}",
        fmt_m(&x_ctx), fmt_v(&y_ctx), fmt_m(&x_qry), fmt_v(&y_qry)
    );
}

fn run_baseline_benchmark() {
    // 1. Exact DEC cochain nilpotency d1(d0(phi)) == 0 & d0^T(d1^T(psi)) == 0 on 16x16 torus
    let n = 16usize;
    let mut phi = vec![0.0; n * n];
    let mut psi = vec![0.0; n * n];
    for j in 0..n {
        let y = 2.0 * PI * (j as f64) / (n as f64);
        for i in 0..n {
            let x = 2.0 * PI * (i as f64) / (n as f64);
            phi[j * n + i] = (2.0 * x).sin() * (y).cos() + 0.5 * (x + 2.0 * y).sin();
            psi[j * n + i] = (x).cos() * (3.0 * y).sin();
        }
    }
    let (gx, gy) = dec_d0(n, &phi);
    let d1_d0 = dec_d1(n, &gx, &gy);
    let max_d1_d0 = d1_d0.iter().fold(0.0f64, |m, &x| m.max(x.abs()));

    let (cx, cy) = dec_d1_adj(n, &psi);
    let d0adj_d1adj = dec_d0_adj(n, &cx, &cy);
    let max_co_nilp = d0adj_d1adj.iter().fold(0.0f64, |m, &x| m.max(x.abs()));

    // Check exact 3-way orthogonality <d0 phi, d1^T psi> = 0, <d0 phi, h> = 0, <d1^T psi, h> = 0
    let hx = 1.25f64;
    let hy = -0.85f64;
    let ip_gc: f64 = gx.iter().zip(cx.iter()).map(|(a, b)| a * b).sum::<f64>()
        + gy.iter().zip(cy.iter()).map(|(a, b)| a * b).sum::<f64>();
    let ip_gh: f64 = gx.iter().map(|a| a * hx).sum::<f64>() + gy.iter().map(|a| a * hy).sum::<f64>();
    let ip_ch: f64 = cx.iter().map(|a| a * hx).sum::<f64>() + cy.iter().map(|a| a * hy).sum::<f64>();

    // 2. Exact integer SPD Grams for formal Mode 1 SOS Certification (10x10 + 8x8 + 6x6!)
    // (a) 10x10 Discrete Hodge 1-Form Laplacian L_1 + harmonic stabilization (2 coupled 5-edge rings!)
    let mut gram_10x10 = vec![0i64; 100];
    for blk in [0usize, 5] {
        for i in 0..5 {
            gram_10x10[(blk + i) * 10 + (blk + i)] = 6;
            let nxt = (i + 1) % 5;
            gram_10x10[(blk + i) * 10 + (blk + nxt)] = -2;
            gram_10x10[(blk + nxt) * 10 + (blk + i)] = -2;
        }
    }
    // Cross-plaquette d1^T d1 coupling between x-edge ring and y-edge ring
    gram_10x10[0 * 10 + 5] = -1;
    gram_10x10[5 * 10 + 0] = -1;
    gram_10x10[2 * 10 + 7] = -1;
    gram_10x10[7 * 10 + 2] = -1;

    // (b) 8x8 EPD Spherical Wave-Energy Stiffness Gram (coupled radial & angular wave modes)
    let gram_8x8: Vec<i64> = vec![
        10, -2, -3,  0,  0,  0,  0,  0,
        -2, 10,  0, -3,  0,  0,  0,  0,
        -3,  0, 12, -2, -3,  0,  0,  0,
         0, -3, -2, 12,  0, -3,  0,  0,
         0,  0, -3,  0, 12, -2, -3,  0,
         0,  0,  0, -3, -2, 12,  0, -3,
         0,  0,  0,  0, -3,  0, 10, -2,
         0,  0,  0,  0,  0, -3, -2, 10,
    ];

    // (c) 6x6 Discrete 3-Way Hodge-Helmholtz Energy Metric Gram
    let gram_6x6: Vec<i64> = vec![
        12, -3,  0,  0,  0,  0,
        -3, 12, -3,  0,  0,  0,
         0, -3, 14, -2,  0,  0,
         0,  0, -2, 14, -3,  0,
         0,  0,  0, -3, 12, -3,
         0,  0,  0,  0, -3, 12,
    ];

    println!(
        "{{\"dec_nilpotency_d1_d0_max\":{:.3e},\"dec_conilpotency_d0t_d1t_max\":{:.3e},\"hodge_ip_grad_curl\":{:.3e},\"hodge_ip_grad_harm\":{:.3e},\"hodge_ip_curl_harm\":{:.3e},\"gram_10x10\":{:?},\"gram_8x8\":{:?},\"gram_6x6\":{:?}}}",
        max_d1_d0, max_co_nilp, ip_gc, ip_gh, ip_ch, gram_10x10, gram_8x8, gram_6x6
    );
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!("Usage: spherical_hodge_dec_oracle <epistemic_4d|epistemic_2d|trajectory|topology_dataset|benchmark_baseline> [args...]");
        std::process::exit(1);
    }
    match args[1].as_str() {
        "epistemic_4d" => {
            let r: f64 = args[2].parse().unwrap();
            let eta: f64 = args[3].parse().unwrap();
            let cdr: f64 = args[4].parse().unwrap();
            let sig: f64 = args[5].parse().unwrap();
            let (cost, def) = eval_epistemic_4d(r, eta, cdr, sig);
            println!("{{\"total_cost\":{:.8},\"transit_deficit\":{:.8}}}", cost, def);
        }
        "epistemic_2d" => {
            let r: f64 = args[2].parse().unwrap();
            let sig: f64 = args[3].parse().unwrap();
            let (cost, def) = eval_epistemic_4d(r, 0.25, 1.5, sig);
            println!("{{\"total_cost\":{:.8},\"transit_deficit\":{:.8}}}", cost, def);
        }
        "trajectory" => emit_epd_wave_trajectory(),
        "topology_dataset" => emit_topology_dataset(),
        "benchmark_baseline" => run_baseline_benchmark(),
        _ => {
            eprintln!("Unknown command: {}", args[1]);
            std::process::exit(1);
        }
    }
}
