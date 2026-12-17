use std::f64::consts::PI;

fn mehler(t: f64, x: f64, y: f64) -> f64 {
    let sh = t.sinh();
    let ch = t.cosh();
    let pre = (2.0 * PI * sh).sqrt().recip();
    let expo = -((x * x + y * y) * ch - 2.0 * x * y) / (2.0 * sh);
    pre * expo.exp()
}

fn psi0(x: f64) -> f64 {
    PI.powf(-0.25) * (-0.5 * x * x).exp()
}

fn psi1(x: f64) -> f64 {
    (2.0_f64.sqrt() * PI.powf(-0.25)) * x * (-0.5 * x * x).exp()
}

fn main() {
    // 1. Exact Mehler / Feynman-Kac semigroup composition: int K(t1; x, z) K(t2; z, y) dz = K(t1+t2; x, y)
    let t1 = 0.4_f64;
    let t2 = 0.6_f64;
    let x = 0.7_f64;
    let y = -0.5_f64;
    let n_q = 400usize;
    let l_q = 10.0_f64;
    let dz = (2.0 * l_q) / (n_q as f64);
    let mut conv = 0.0;
    for k in 0..=n_q {
        let z = -l_q + (k as f64) * dz;
        let w = if k == 0 || k == n_q { 0.5 } else { 1.0 };
        conv += w * dz * mehler(t1, x, z) * mehler(t2, z, y);
    }
    let exact_semi = mehler(t1 + t2, x, y);
    let semi_err = (conv - exact_semi).abs();

    // 2. Exact eigenfunction decay e^{-tH} psi_n = e^{-(n + 1/2) t} psi_n
    let t = 0.8_f64;
    let mut e0_num = 0.0;
    let mut e1_num = 0.0;
    for k in 0..=n_q {
        let z = -l_q + (k as f64) * dz;
        let w = if k == 0 || k == n_q { 0.5 } else { 1.0 };
        let ker = mehler(t, x, z);
        e0_num += w * dz * ker * psi0(z);
        e1_num += w * dz * ker * psi1(z);
    }
    let eig0_err = (e0_num - (-0.5 * t).exp() * psi0(x)).abs();
    let eig1_err = (e1_num - (-1.5 * t).exp() * psi1(x)).abs();

    // 3. Exact Feynman-Kac trace formula Tr(e^{-tH}) = int K(t; z, z) dz = 1 / (2 sinh(t/2))
    let mut tr_num = 0.0;
    for k in 0..=n_q {
        let z = -l_q + (k as f64) * dz;
        let w = if k == 0 || k == n_q { 0.5 } else { 1.0 };
        tr_num += w * dz * mehler(t, z, z);
    }
    let tr_exact = 1.0 / (2.0 * (0.5 * t).sinh());
    let trace_err = (tr_num - tr_exact).abs();

    // 4. Ground-state energy extraction E0 = -1/T ln Tr(e^{-TH}) -> 1/2 as T -> inf
    let t_large = 30.0_f64;
    let e0_extract = -(1.0 / (2.0 * (0.5 * t_large).sinh())).ln() / t_large;
    let e0_err = (e0_extract - 0.5).abs();

    // 5. Honest Failure Wall: Unbounded-below quartic potential V(x) = -x^4
    // Violates Kato/Feynman-Kac semiboundedness: lowest Rayleigh quotient of H = -1/2 d^2/dx^2 - x^4
    // on [-L, L] with Gaussian localized at x0 = L - 0.5 diverges to -infinity as -(L - 0.5)^4!
    let eval_rayleigh = |l_box: f64| -> f64 {
        // Test packet psi(x) = (2/pi)^{1/4} exp(-(x - x0)^2) centered at x0 = l_box - 0.5
        // Kinetic <T> = 1/2, Potential <V> = - (x0^4 + 3/2 x0^2 + 3/16)
        let x0 = l_box - 0.5;
        0.5 - (x0.powi(4) + 1.5 * x0.powi(2) + 0.1875)
    };
    let e_l2 = eval_rayleigh(2.0);
    let e_l3 = eval_rayleigh(3.0);
    let e_l4 = eval_rayleigh(4.0);
    let wall_blowup_ratio = e_l4 / e_l2;

    println!(
        "FEYNMAN_KAC_ORACLE: semi_err={:.3e} eig0_err={:.3e} eig1_err={:.3e} trace_err={:.3e} e0_err={:.3e} wall_E_L2={:.4} wall_E_L3={:.4} wall_E_L4={:.4} wall_ratio={:.4}",
        semi_err, eig0_err, eig1_err, trace_err, e0_err, e_l2, e_l3, e_l4, wall_blowup_ratio
    );

    assert!(semi_err < 1e-12);
    assert!(eig0_err < 1e-12);
    assert!(eig1_err < 1e-12);
    assert!(trace_err < 1e-12);
    assert!(e0_err < 1e-12);
    assert!(e_l2 < -8.0 && e_l3 < -48.0 && e_l4 < -168.0);
    assert!(wall_blowup_ratio > 20.0);
    println!("FEYNMAN_KAC_PATH_SEMIGROUP_ORACLE_PASS");
}
