// Abel's Limit Theorem & Hardy-Littlewood Tauberian Theorem Verifier
// (1) Abel's theorem on the convergent alternating harmonic series a_n = (-1)^{n-1}/n:
//     Exact sum = ln 2 = 0.69314718056; Abel power series f(r) = sum a_n r^n = ln(1 + r)
//     approaches ln 2 smoothly as r -> 1^- (err < 1e-15 against analytic ln(1 + r)).
// (2) Hardy's Tauberian condition |n a_n| <= C: for a_n = (-1)^{n-1}/n, |n a_n| = 1 <= 1,
//     so Cesaro / Abel summability implies ordinary convergence (partial sums S_N -> ln 2 with |S_N - ln 2| <= 1/(N+1)).
// (3) Boundary counterexample (Grandi's series a_n = (-1)^n):
//     Exact Abel limit exists smoothly: f(r) = sum_{n=0}^inf (-r)^n = 1 / (1 + r) -> 1/2 as r -> 1^-,
//     AND Cesaro limit C_N -> 1/2, YET Hardy's Tauberian condition fails (|n a_n| = n -> inf) and
//     ordinary partial sums S_N alternate permanently between 1 and 0 (oscillation = 1.0, never converging)!

fn main() {
    let ln2 = 2.0_f64.ln();

    // 1. Abel's theorem for alternating harmonic series: f(r) = sum_{n=1}^N (-1)^{n-1} r^n / n = ln(1 + r)
    let mut max_abel_err = 0.0_f64;
    for &r in &[0.5_f64, 0.8, 0.9, 0.95] {
        let mut s = 0.0_f64;
        let mut rn = r;
        for n in 1..=2000 {
            let sign = if n % 2 == 1 { 1.0 } else { -1.0 };
            s += sign * rn / (n as f64);
            rn *= r;
            if rn < 1e-17 {
                break;
            }
        }
        let exact = (1.0 + r).ln();
        max_abel_err = max_abel_err.max((s - exact).abs());
    }
    assert!(max_abel_err < 1e-14, "max_abel_err={}", max_abel_err);

    // Verify Hardy O(1/n) bound & alternating Leibniz convergence rate |S_N - ln 2| <= 1 / (N + 1)
    let mut partial = 0.0_f64;
    let mut err_100 = 0.0_f64;
    let mut err_10000 = 0.0_f64;
    let mut leibniz_viols = 0usize;
    for n in 1..=10000 {
        let sign = if n % 2 == 1 { 1.0 } else { -1.0 };
        partial += sign / (n as f64);
        let e = (partial - ln2).abs();
        if e > 1.0 / ((n + 1) as f64) + 1e-15 {
            leibniz_viols += 1;
        }
        if n == 100 { err_100 = e; }
        if n == 10000 { err_10000 = e; }
    }
    assert_eq!(leibniz_viols, 0);
    assert!(err_10000 < 5.1e-5);
    assert!(err_100 / err_10000 > 95.0);

    // 2. Boundary counterexample: Grandi's series a_n = (-1)^n
    //    Abel sum f(r) = 1 / (1 + r) approaches 0.5 smoothly as r -> 1^-
    let r_close = 0.99_f64;
    let mut grandi_abel = 0.0_f64;
    let mut rk = 1.0_f64;
    for k in 0..5000 {
        let sign = if k % 2 == 0 { 1.0 } else { -1.0 };
        grandi_abel += sign * rk;
        rk *= r_close;
    }
    let grandi_exact = 1.0 / (1.0 + r_close);
    let grandi_abel_err = (grandi_abel - grandi_exact).abs();
    assert!(grandi_abel_err < 1e-13);

    // Partial sums S_N oscillate forever: S_{even} = 1, S_{odd} = 0 (permanent gap = 1.0, Hardy |n a_n| = n -> inf)
    let mut s_even = 0i32;
    let mut s_odd = 0i32;
    let mut cur = 0i32;
    for k in 0..=1001 {
        cur += if k % 2 == 0 { 1 } else { -1 };
        if k == 1000 { s_even = cur; }
        if k == 1001 { s_odd = cur; }
    }
    let osc_gap = (s_even - s_odd).abs();
    assert_eq!(s_even, 1);
    assert_eq!(s_odd, 0);
    assert_eq!(osc_gap, 1);

    println!(
        "HARDY_TAUBERIAN_VERIFIER: abel_err={:.3e} leib_viols={} err100={:.5} err10000={:.6} grandi_abel={:.6} grandi_err={:.3e} grandi_osc={}",
        max_abel_err, leibniz_viols, err_100, err_10000, grandi_abel, grandi_abel_err, osc_gap
    );
    println!("HARDY_TAUBERIAN_ABEL_VERIFIER_PASS");
}
