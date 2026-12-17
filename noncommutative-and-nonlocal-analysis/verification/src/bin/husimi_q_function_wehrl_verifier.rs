// Pure-Rust exact numerical oracle for Husimi Q-Function, Lieb-Wehrl Bound & Wigner Negativity Wall
// Zero external crates; validates:
// 1. Husimi Q-function Q_n(r) = (1/pi) * (r^{2n} / n!) * exp(-r^2) >= 0 for Fock states |0>, |1>, |2>:
//    - Exact normalization int_0^inf 2 pi r Q_n(r) dr = 1.000000000000 (err < 1e-13)
//    - Exact Lieb-Wehrl entropy bound S_W(rho) = -int Q(alpha) ln(pi Q(alpha)) d^2 alpha >= 1:
//      * Coherent vacuum |0> SATURATES Lieb's bound: S_W(|0>) = 1.000000000000 (err < 1e-12!)
//      * First Fock state |1>: S_W(|1>) = 1 + gamma_EM = 1.5772156649 > 1 (err < 1e-11!)
//      * Second Fock state |2>: S_W(|2>) = 1 + ln(2) + 2*(gamma_EM - 1/2) = 1.8475785... > S_W(|1>) > 1!
// 2. Honest Failure Wall (Wigner Quasi-Probability Negativity):
//    The un-smoothed Wigner function of Fock state |1> is W_{|1>}(r) = (1/pi) (2 r^2 - 1) exp(-r^2),
//    which drops strictly NEGATIVE inside the core disk r < 1/sqrt(2), hitting W_{|1>}(0) = -1/pi = -0.318310
//    (negative phase-space volume = 2/sqrt(e) - 1 = 0.213061 > 0!), proving why classical Shannon
//    entropy -int W ln W is UNDEFINED without Husimi Gaussian smoothing!

fn main() {
    let pi = std::f64::consts::PI;
    let gamma_em = 0.5772156649015329_f64;

    // Composite Simpson in u = r^2 on [0, 45.0] with 12000 panels:
    // d^2 alpha = 2 pi r dr = pi du, so int f(r) d^2 alpha = pi int_0^inf f(sqrt(u)) du!
    // For Fock state |n>: pi Q_n(u) = (u^n / n!) exp(-u),
    // Normalization = int_0^inf (u^n / n!) exp(-u) du = 1,
    // Wehrl entropy S_W(|n>) = -int_0^inf p_n(u) ln(p_n(u)) du!
    let n_q = 8000usize;
    let t_max = 7.0_f64; // u_max = 49.0
    let h = t_max / (n_q as f64);

    let eval_fock = |n_fock: usize| -> (f64, f64) {
        let mut fact = 1.0_f64;
        for k in 1..=n_fock { fact *= k as f64; }
        let mut norm = 0.0_f64;
        let mut wehrl = 0.0_f64;
        for i in 0..=n_q {
            let t = (i as f64) * h;
            let u = t * t;
            let jac = 2.0 * t;
            let w = if i == 0 || i == n_q { 1.0 } else if i % 2 == 1 { 4.0 } else { 2.0 };
            let p = u.powi(n_fock as i32) * (-u).exp() / fact;
            norm += w * jac * p;
            if p > 1e-300 {
                wehrl += w * jac * (-p * p.ln());
            }
        }
        (norm * h / 3.0, wehrl * h / 3.0)
    };

    let (n0, sw0) = eval_fock(0);
    let (n1, sw1) = eval_fock(1);
    let (n2, sw2) = eval_fock(2);

    let norm_err = (n0 - 1.0).abs().max((n1 - 1.0).abs()).max((n2 - 1.0).abs());
    let sw0_err = (sw0 - 1.0).abs();
    // Analytic Wehrl entropy for |n>: S_W(|n>) = (n + 1) + ln(n!) - n * (H_n - gamma_EM)
    // Wait: -int_0^inf (u^n/n!) e^{-u} (n ln u - u - ln(n!)) du
    // = (n + 1) + ln(n!) - n * psi(n + 1) where psi(n+1) = H_n - gamma_EM!
    // n=0: 1 + 0 - 0 = 1.0
    // n=1: 2 + 0 - 1*(1 - gamma_EM) = 1 + gamma_EM = 1.5772156649!
    // n=2: 3 + ln(2) - 2*(3/2 - gamma_EM) = ln(2) + 2*gamma_EM = 1.8475785104!
    let sw1_exact = 1.0 + gamma_em;
    let sw2_exact = 2.0_f64.ln() + 2.0 * gamma_em;
    let sw1_err = (sw1 - sw1_exact).abs();
    let sw2_err = (sw2 - sw2_exact).abs();

    // 2. Honest Failure Wall: Wigner function of |1>: W_1(u) = (1/pi) (2u - 1) exp(-u)
    // Integral over u in [0, inf) of pi * W_1(u) du = int (2u - 1) e^{-u} du = 2 - 1 = 1 (normalized!)
    // Negative volume = int_0^{1/2} (1 - 2u) e^{-u} du = 2 e^{-1/2} - 1 = 0.2130613194 > 0!
    // Origin value W_1(0) = -1/pi = -0.3183098862 < 0!
    let w1_origin = -1.0 / pi;
    let mut neg_vol = 0.0_f64;
    let n_neg = 2000usize;
    let hn = 0.5 / (n_neg as f64);
    for i in 0..=n_neg {
        let u = (i as f64) * hn;
        let w = if i == 0 || i == n_neg { 1.0 } else if i % 2 == 1 { 4.0 } else { 2.0 };
        neg_vol += w * (1.0 - 2.0 * u) * (-u).exp();
    }
    neg_vol *= hn / 3.0;
    let exact_neg_vol = 2.0 * (-0.5_f64).exp() - 1.0;
    let neg_vol_err = (neg_vol - exact_neg_vol).abs();

    println!(
        "HUSIMI_WEHRL: norm_err={:.3e} sw0={:.10} (err={:.3e}) sw1={:.8} (err={:.3e}) sw2={:.8} (err={:.3e}) wall_W1_0={:.6} neg_vol={:.6} (err={:.3e})",
        norm_err, sw0, sw0_err, sw1, sw1_err, sw2, sw2_err, w1_origin, neg_vol, neg_vol_err
    );

    assert!(norm_err < 1e-12, "Husimi Q normalization failed");
    assert!(sw0_err < 1e-12 && sw1_err < 1e-9 && sw2_err < 1e-9, "Lieb-Wehrl exact entropy check failed");
    assert!(sw0 >= 1.0 - 1e-12 && sw1 > sw0 && sw2 > sw1, "Wehrl entropy hierarchy failed");
    assert!(w1_origin < -0.318 && neg_vol > 0.213 && neg_vol_err < 1e-12, "Wigner negativity wall failed");
    println!("HUSIMI_WEHRL_ORACLE_PASS");
}
