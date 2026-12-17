// Pure-Rust exact numerical oracle for Fredholm Alternative on Compact Separable-Kernel
// Integral Operators (I - lambda*K)u = f and Resonant Incompatibility Wall.
// Zero external crates, compiled with rustc -O.

use std::f64::consts::PI;

fn gl16() -> ([f64; 16], [f64; 16]) {
    let x = [
        -0.9894009349916499, -0.9445750230732326, -0.8656312023878318, -0.7554044083550030,
        -0.6178762444026438, -0.4580167776572274, -0.2816035507792589, -0.0950125098376374,
         0.0950125098376374,  0.2816035507792589,  0.4580167776572274,  0.6178762444026438,
         0.7554044083550030,  0.8656312023878318,  0.9445750230732326,  0.9894009349916499,
    ];
    let w = [
        0.0271524594117541, 0.0622535239386479, 0.0951585116824928, 0.1246289712555339,
        0.1495959888165767, 0.1691565193950025, 0.1826034150449236, 0.1894506104550685,
        0.1894506104550685, 0.1826034150449236, 0.1691565193950025, 0.1495959888165767,
        0.1246289712555339, 0.0951585116824928, 0.0622535239386479, 0.0271524594117541,
    ];
    (x, w)
}

fn integrate01<F: Fn(f64) -> f64>(f: F, panels: usize) -> f64 {
    let (gx, gw) = gl16();
    let h = 1.0 / (panels as f64);
    let mut sum = 0.0;
    for p in 0..panels {
        let mid = ((p as f64) + 0.5) * h;
        let half = 0.5 * h;
        for i in 0..16 {
            sum += gw[i] * f(mid + half * gx[i]);
        }
    }
    sum * (0.5 * h)
}

fn phi1(x: f64) -> f64 { (2.0_f64).sqrt() * (PI * x).sin() }
fn phi2(x: f64) -> f64 { (2.0_f64).sqrt() * (2.0 * PI * x).sin() }
fn phi3(x: f64) -> f64 { (2.0_f64).sqrt() * (3.0 * PI * x).sin() }

// Rank-2 compact symmetric Hilbert-Schmidt kernel: K(x, y) = phi1(x)*phi1(y) + 0.5 * phi2(x)*phi2(y)
// Eigenvalues of K: mu_1 = 1 (char value lam_1 = 1), mu_2 = 1/2 (char value lam_2 = 2), mu_k = 0 (k >= 3).
fn apply_k<U: Fn(f64) -> f64>(u: &U, x: f64) -> f64 {
    integrate01(|y| (phi1(x) * phi1(y) + 0.5 * phi2(x) * phi2(y)) * u(y), 8)
}

fn main() {
    // 0. Verify exact Hilbert-Schmidt norm ||K||_HS^2 = mu_1^2 + mu_2^2 = 1 + 1/4 = 5/4 = 1.25
    let hs_sq = integrate01(|x| integrate01(|y| {
        let k = phi1(x) * phi1(y) + 0.5 * phi2(x) * phi2(y);
        k * k
    }, 6), 6);
    let hs_err = (hs_sq - 1.25).abs();

    // 1. Non-resonant Fredholm case: lambda = 3 (not in {1, 2})
    //    RHS f(x) = 2*phi1(x) - 3*phi2(x) + 5*phi3(x)
    //    Exact unique solution: u(x) = (2/(1-3))*phi1(x) + (-3/(1-3/2))*phi2(x) + 5*phi3(x)
    //                                = -1*phi1(x) + 6*phi2(x) + 5*phi3(x)!
    let f_nr = |x: f64| 2.0 * phi1(x) - 3.0 * phi2(x) + 5.0 * phi3(x);
    let u_nr = |x: f64| -1.0 * phi1(x) + 6.0 * phi2(x) + 5.0 * phi3(x);
    let mut nr_res_max: f64 = 0.0;
    for k in 1..20 {
        let x = (k as f64) / 20.0;
        let lhs = u_nr(x) - 3.0 * apply_k(&u_nr, x);
        nr_res_max = nr_res_max.max((lhs - f_nr(x)).abs());
    }

    // 2. Resonant COMPATIBLE case: lambda = 1, f_compat(x) = 3*phi2(x) + 4*phi3(x) orthogonal to ker(I-K*) = span{phi1}
    //    Exact 1-parameter family of solutions u_c(x) = c*phi1(x) + 6*phi2(x) + 4*phi3(x) for ANY c in R!
    let f_comp = |x: f64| 3.0 * phi2(x) + 4.0 * phi3(x);
    let compat_ip = integrate01(|x| f_comp(x) * phi1(x), 8).abs();
    let mut res_family_max: f64 = 0.0;
    for &c in &[-7.0_f64, 0.0, 2.5, 13.0] {
        let uc = |x: f64| c * phi1(x) + 6.0 * phi2(x) + 4.0 * phi3(x);
        for k in 1..20 {
            let x = (k as f64) / 20.0;
            let lhs = uc(x) - apply_k(&uc, x);
            res_family_max = res_family_max.max((lhs - f_comp(x)).abs());
        }
    }

    // 3. HONEST FAILURE WALL: Resonant INCOMPATIBLE case (lambda = 1, f_bad = phi1, <f_bad, phi1> = 1 != 0)
    //    For EVERY u in L^2([0,1]), <(I - K)u, phi1> = <u, (I - K*)phi1> = 0,
    //    so ||(I - K)u - phi1||_2 >= |<(I - K)u - phi1, phi1>| = 1.0 strictly (NO solution exists!).
    let mut min_incompat_res = f64::INFINITY;
    for &a1 in &[-10.0_f64, -1.0, 0.0, 1.0, 5.0, 100.0] {
        for &a2 in &[-2.0_f64, 0.0, 2.0] {
            let u_try = |x: f64| a1 * phi1(x) + a2 * phi2(x);
            let l2_sq = integrate01(|x| {
                let r = u_try(x) - apply_k(&u_try, x) - phi1(x);
                r * r
            }, 8);
            let l2 = l2_sq.sqrt();
            if l2 < min_incompat_res { min_incompat_res = l2; }
        }
    }

    println!("=== FREDHOLM ALTERNATIVE & COMPACT OPERATOR RESONANCE ORACLE ===");
    println!("HS_norm_sq = {:.15} (exact 5/4=1.25, err = {:.3e})", hs_sq, hs_err);
    println!("non_resonant(lam=3) max_res = {:.3e} (unique solution u = -phi1 + 6*phi2 + 5*phi3)", nr_res_max);
    println!("resonant_compatible(lam=1) <f,phi1> = {:.3e}, 4-member family max_res = {:.3e}", compat_ip, res_family_max);
    println!("wall_resonant_incompatible(lam=1, f=phi1): min_L2_residual = {:.12} (exact lower bound = 1.0)", min_incompat_res);

    assert!(hs_err < 1.0e-14);
    assert!(nr_res_max < 1.0e-13);
    assert!(compat_ip < 1.0e-14);
    assert!(res_family_max < 1.0e-13);
    assert!((min_incompat_res - 1.0).abs() < 1.0e-13, "Incompatibility wall lower bound must be exact 1.0");
    println!("ALL FREDHOLM ALTERNATIVE & RESONANCE WALL CHECKS PASSED");
}
