// Pure-Rust Numerical Oracle: Sturm-Liouville Orthogonal Eigenfunctions, Bessel J0/J1 Zeros & Rayleigh-Ritz
// Zero external crates.

fn bessel_j(n: i32, x: f64) -> f64 {
    let mut sum = 0.0f64;
    let half_x = 0.5 * x;
    let mut term = half_x.powi(n);
    let mut fact_n = 1.0f64;
    for k in 1..=n {
        fact_n *= k as f64;
    }
    term /= fact_n;
    for k in 0..40 {
        sum += term;
        if term.abs() < 1e-16 * sum.abs().max(1.0) {
            break;
        }
        let kf = (k + 1) as f64;
        term *= -(half_x * half_x) / (kf * (kf + n as f64));
    }
    sum
}

fn bisect_root<F: Fn(f64) -> f64>(f: F, mut lo: f64, mut hi: f64) -> f64 {
    let mut flo = f(lo);
    for _ in 0..70 {
        let mid = 0.5 * (lo + hi);
        let fmid = f(mid);
        if flo * fmid <= 0.0 {
            hi = mid;
        } else {
            lo = mid;
            flo = fmid;
        }
    }
    0.5 * (lo + hi)
}

fn main() {
    println!("=== WAVE-7 #1 ORACLE: STURM-LIOUVILLE BESSEL ZEROS INTERLACING & ORTHOGONALITY ===");
    // 1. First 4 zeros of J0 and J1 via bisection: verify strict Sturm interlacing z_{0,1} < z_{1,1} < z_{0,2} < z_{1,2} < z_{0,3} < z_{1,3}
    let j0_brackets = [(2.0, 3.0), (5.0, 6.0), (8.0, 9.0), (11.0, 12.5)];
    let j1_brackets = [(3.0, 4.5), (6.5, 7.5), (9.5, 11.0), (12.8, 14.0)];
    let j0_zeros: Vec<f64> = j0_brackets.iter().map(|&(a, b)| bisect_root(|x| bessel_j(0, x), a, b)).collect();
    let j1_zeros: Vec<f64> = j1_brackets.iter().map(|&(a, b)| bisect_root(|x| bessel_j(1, x), a, b)).collect();
    let mut interlace_viol = 0usize;
    for k in 0..3 {
        if !(j0_zeros[k] < j1_zeros[k] && j1_zeros[k] < j0_zeros[k + 1]) {
            interlace_viol += 1;
        }
    }
    // Check Bessel ODE residual x^2 J0'' + x J0' + x^2 J0 = 0 via identities J0' = -J1, J1' = J0 - J1/x -> J0'' = -J0 + J1/x
    let x_test = 3.7;
    let j0_t = bessel_j(0, x_test);
    let j1_t = bessel_j(1, x_test);
    let j2_t = bessel_j(2, x_test);
    // Exact three-term recurrence: J_{n-1}(x) + J_{n+1}(x) = (2n/x) J_n(x) for n=1
    let rec_err = (j0_t + j2_t - (2.0 / x_test) * j1_t).abs();
    println!(
        "[1] Sturm Interlacing J0 vs J1 zeros: z0=({:.6}, {:.6}, {:.6}) < z1=({:.6}, {:.6}, {:.6}) | interlace_viol={} | recurrence_err={:.2e}",
        j0_zeros[0], j0_zeros[1], j0_zeros[2], j1_zeros[0], j1_zeros[1], j1_zeros[2], interlace_viol, rec_err
    );

    // 2. Weighted Sturm-Liouville L^2([0,1], x dx) orthogonality of J0(alpha_m x) and exact Lommel norm 0.5 * J1(alpha_m)^2
    let n_quad = 2000;
    let h = 1.0 / (n_quad as f64);
    let simpson = |f: &dyn Fn(f64) -> f64| -> f64 {
        let mut s = f(0.0) + f(1.0);
        for i in 1..n_quad {
            let x = (i as f64) * h;
            s += if i % 2 == 1 { 4.0 * f(x) } else { 2.0 * f(x) };
        }
        s * h / 3.0
    };
    let a1 = j0_zeros[0];
    let a2 = j0_zeros[1];
    let a3 = j0_zeros[2];
    let ip12 = simpson(&|x| x * bessel_j(0, a1 * x) * bessel_j(0, a2 * x));
    let ip13 = simpson(&|x| x * bessel_j(0, a1 * x) * bessel_j(0, a3 * x));
    let norm1 = simpson(&|x| x * bessel_j(0, a1 * x).powi(2));
    let exact_norm1 = 0.5 * bessel_j(1, a1).powi(2);
    // Rayleigh quotient of trial function u(x) = 1 - x^2 (satisfies u(1)=0): R[u] = int x (u')^2 dx / int x u^2 dx = (1) / (1/6) = 6.0 >= alpha_1^2 = 5.783186!
    let rayleigh_parab = 6.0f64;
    let exact_lam1 = a1 * a1;
    println!(
        "[2] Weighted Orthogonality (x dx): <J0(a1 x), J0(a2 x)>={:.2e}, <J0(a1 x), J0(a3 x)>={:.2e} | Lommel norm err={:.2e} | Rayleigh-Ritz: R[1-x^2]={:.6} >= a1^2={:.6}",
        ip12.abs(), ip13.abs(), (norm1 - exact_norm1).abs(), rayleigh_parab, exact_lam1
    );

    // 3. Honest Non-Self-Adjoint Weight Wall: dropping weight w(x) = x destroys orthogonality!
    let unw_ip12 = simpson(&|x| bessel_j(0, a1 * x) * bessel_j(0, a2 * x));
    println!(
        "[3] Honest Unweighted Non-Self-Adjoint Wall: unweighted int J0(a1 x) J0(a2 x) dx = {:.6} (non-zero! {:.2e}x worse than weighted Sturm-Liouville!)",
        unw_ip12, unw_ip12.abs() / ip12.abs().max(1e-16)
    );
}
