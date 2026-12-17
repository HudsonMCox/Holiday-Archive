use std::f64::consts::PI;

fn dirichlet_kernel(n: usize, t: f64) -> f64 {
    let half = 0.5 * t;
    let s = half.sin();
    if s.abs() < 1e-14 {
        (2 * n + 1) as f64
    } else {
        (((n as f64) + 0.5) * t).sin() / s
    }
}

fn fejer_kernel(n: usize, t: f64) -> f64 {
    let half = 0.5 * t;
    let s = half.sin();
    if s.abs() < 1e-14 {
        (n + 1) as f64
    } else {
        let num = (0.5 * ((n + 1) as f64) * t).sin();
        (num * num) / (((n + 1) as f64) * s * s)
    }
}

fn main() {
    // 1. Exact operator norms ||S_N||_{C(T)->R} = Lebesgue constant L_N = (1/2pi) int |D_N(t)| dt
    // vs Uniformly bounded Fejer functionals ||sigma_N|| = 1 for ALL N
    let ns = [8usize, 32, 128, 512];
    let mut lebesgue = Vec::new();
    let mut max_fejer_norm_err = 0.0_f64;

    for &n in &ns {
        let m = 32768usize;
        let dt = (2.0 * PI) / (m as f64);
        let mut l_n = 0.0_f64;
        let mut f_n = 0.0_f64;
        for k in 0..m {
            let t = -PI + ((k as f64) + 0.5) * dt;
            l_n += dirichlet_kernel(n, t).abs() * dt / (2.0 * PI);
            f_n += fejer_kernel(n, t).abs() * dt / (2.0 * PI);
        }
        lebesgue.push(l_n);
        max_fejer_norm_err = max_fejer_norm_err.max((f_n - 1.0).abs());
    }

    // Asymptotic step L_{4N} - L_N -> (4 / pi^2) ln(4) = 0.561830
    let target_step = (4.0 / (PI * PI)) * 4.0_f64.ln();
    let obs_step_512 = lebesgue[3] - lebesgue[2];
    let step_err = (obs_step_512 - target_step).abs();

    // 2. Honest Failure Wall (Banach-Steinhaus Unbounded-Norm Resonance Witness):
    // Explicit continuous witness f_N(t) = tanh(400 * D_N(t)) in C(T) with ||f_N||_inf <= 1
    // achieves |S_N(f_N)(0)| > 0.99 * L_N (> 3.7 at N=512, breaking any uniform bound C <= 1)!
    let n_big = 512usize;
    let m = 32768usize;
    let dt = (2.0 * PI) / (m as f64);
    let mut sn_witness = 0.0_f64;
    let mut f_linf = 0.0_f64;
    for k in 0..m {
        let t = -PI + ((k as f64) + 0.5) * dt;
        let d = dirichlet_kernel(n_big, t);
        let ft = (400.0 * d).tanh();
        f_linf = f_linf.max(ft.abs());
        sn_witness += d * ft * dt / (2.0 * PI);
    }
    let witness_ratio = sn_witness / lebesgue[3];

    println!(
        "BANACH_STEINHAUS_ORACLE: L=[{:.4},{:.4},{:.4},{:.4}] step_err={:.3e} fejer_err={:.3e} wall_linf={:.6} wall_SN={:.6} wall_ratio={:.6}",
        lebesgue[0], lebesgue[1], lebesgue[2], lebesgue[3], step_err, max_fejer_norm_err, f_linf, sn_witness, witness_ratio
    );

    assert!(max_fejer_norm_err < 1e-12);
    assert!(lebesgue[0] < lebesgue[1] && lebesgue[1] < lebesgue[2] && lebesgue[2] < lebesgue[3]);
    assert!(step_err < 2e-3);
    assert!(f_linf <= 1.0);
    assert!(sn_witness > 3.70);
    assert!(witness_ratio > 0.99);
    println!("BANACH_STEINHAUS_UNIFORM_ORACLE_PASS");
}
