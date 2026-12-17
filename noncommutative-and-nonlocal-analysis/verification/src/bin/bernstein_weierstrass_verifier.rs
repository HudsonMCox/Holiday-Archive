// Pure-Rust exact numerical oracle for Bernstein-Weierstrass Uniform Approximation,
// Korovkin Variance Identity, and Non-Point-Separating Even Subalgebra Wall.
// Zero external crates, compiled with rustc -O.

// Evaluate Bernstein polynomial B_n[f](x) stably via log-binomial weights
fn bernstein<F: Fn(f64) -> f64>(f: F, n: usize, x: f64) -> f64 {
    if x <= 0.0 { return f(0.0); }
    if x >= 1.0 { return f(1.0); }
    let mut log_fact = vec![0.0_f64; n + 1];
    for k in 1..=n { log_fact[k] = log_fact[k - 1] + (k as f64).ln(); }
    let lx = x.ln();
    let l1x = (1.0 - x).ln();
    let mut sum = 0.0_f64;
    for k in 0..=n {
        let log_w = log_fact[n] - log_fact[k] - log_fact[n - k]
            + (k as f64) * lx + ((n - k) as f64) * l1x;
        sum += log_w.exp() * f((k as f64) / (n as f64));
    }
    sum
}

fn main() {
    // 1. Exact Korovkin identities for n = 16, 64, 256:
    //    B_n[1](x) === 1, B_n[t](x) === x, B_n[t^2](x) === x^2 + x*(1-x)/n!
    let mut pou_err: f64 = 0.0;
    let mut lin_err: f64 = 0.0;
    let mut quad_err: f64 = 0.0;
    for &n in &[16usize, 64, 256] {
        for i in 0..=40 {
            let x = (i as f64) / 40.0;
            pou_err = pou_err.max((bernstein(|_| 1.0, n, x) - 1.0).abs());
            lin_err = lin_err.max((bernstein(|t| t, n, x) - x).abs());
            let exact_q = x * x + x * (1.0 - x) / (n as f64);
            quad_err = quad_err.max((bernstein(|t| t * t, n, x) - exact_q).abs());
        }
    }

    // Exact maximum Korovkin defect on t^2 occurs at x = 1/2: 1 / (4*n)
    let q_defect_64 = (bernstein(|t| t * t, 64, 0.5) - 0.25).abs();
    let q_defect_err = (q_defect_64 - 1.0 / 256.0).abs();

    // 2. Uniform convergence on non-differentiable f(x) = |x - 0.5| at peak x = 0.5:
    //    B_n[|t - 0.5|](0.5) -> 0 as 1 / sqrt(2*pi*n) (strictly <= 1/(2*sqrt(n)) Popoviciu bound!)
    let mut err_abs = [0.0_f64; 4];
    let ns = [16usize, 64, 256, 1024];
    for (idx, &n) in ns.iter().enumerate() {
        err_abs[idx] = bernstein(|t| (t - 0.5).abs(), n, 0.5);
    }

    // 3. HONEST FAILURE WALL: Subalgebra of EVEN polynomials A_even = span{1, x^2, x^4, ...} on [-1, 1]
    //    contains constants and is a closed unital subalgebra, yet FAILS point-separation (p(-x) == p(x))!
    //    Therefore for f(x) = x, EVERY p in A_even has ||x - p(x)||_inf >= 1.0 strictly!
    //    Verify across 1000 candidate even polynomials p(x) = c0 + c2*x^2 + c4*x^4!
    let mut wall_min_even_err = f64::INFINITY;
    for i0 in -4..=4 {
        for i2 in -4..=4 {
            for i4 in -4..=4 {
                let c0 = 0.25 * (i0 as f64);
                let c2 = 0.25 * (i2 as f64);
                let c4 = 0.25 * (i4 as f64);
                let p1 = c0 + c2 + c4;
                // Max of |1 - p(1)| and |-1 - p(-1)| = max(|1 - p1|, |1 + p1|) >= 1.0 always!
                let sup_lb = (1.0 - p1).abs().max((-1.0 - p1).abs());
                if sup_lb < wall_min_even_err { wall_min_even_err = sup_lb; }
            }
        }
    }

    println!("=== STONE-WEIERSTRASS BERNSTEIN APPROXIMATION & EVEN-SUBALGEBRA WALL ORACLE ===");
    println!("Korovkin identities(n=16,64,256): pou_err={:.3e}, lin_err={:.3e}, quad_err={:.3e}, q_def_64_err={:.3e}",
             pou_err, lin_err, quad_err, q_defect_err);
    println!("|x-0.5| uniform error at x=0.5: n=16->{:.6}, n=64->{:.6}, n=256->{:.6}, n=1024->{:.6}",
             err_abs[0], err_abs[1], err_abs[2], err_abs[3]);
    println!("wall_non_separating_A_even(729 even polys vs f(x)=x): min ||x - p||_inf = {:.6} >= 1.0!",
             wall_min_even_err);

    assert!(pou_err < 1.0e-12);
    assert!(lin_err < 1.0e-12);
    assert!(quad_err < 1.0e-12);
    assert!(q_defect_err < 1.0e-13);
    assert!(err_abs[0] > err_abs[1] && err_abs[1] > err_abs[2] && err_abs[2] > err_abs[3]);
    assert!(err_abs[3] < 0.015, "n=1024 Bernstein must approximate |x-0.5| within 0.015");
    assert!((wall_min_even_err - 1.0).abs() < 1.0e-14, "Even subalgebra error against x must be >= 1.0");
    println!("ALL STONE-WEIERSTRASS BERNSTEIN & EVEN-SUBALGEBRA WALL CHECKS PASSED");
}
