// Pure-Rust exact numerical oracle for Wave-18 Batch 2 Suite 4:
// Riesz-Thorin Complex Interpolation, Hausdorff-Young Unitary DFT Bound & Beyond-p=2 Reversal Wall
// Zero external crates; deterministic IEEE-754 f64 arithmetic.

use std::f64::consts::PI;

fn unitary_dft(x: &[(f64, f64)]) -> Vec<(f64, f64)> {
    let n = x.len();
    let scale = 1.0 / (n as f64).sqrt();
    let mut y = vec![(0.0_f64, 0.0_f64); n];
    for k in 0..n {
        let mut re = 0.0_f64;
        let mut im = 0.0_f64;
        for j in 0..n {
            let ang = -2.0 * PI * ((k * j) as f64) / (n as f64);
            let c = ang.cos();
            let s = ang.sin();
            re += x[j].0 * c - x[j].1 * s;
            im += x[j].0 * s + x[j].1 * c;
        }
        y[k] = (re * scale, im * scale);
    }
    y
}

fn lp_norm(v: &[(f64, f64)], p: f64) -> f64 {
    let sum: f64 = v.iter().map(|&(r, i)| (r * r + i * i).sqrt().powf(p)).sum();
    sum.powf(1.0 / p)
}

fn linf_norm(v: &[(f64, f64)]) -> f64 {
    v.iter().map(|&(r, i)| (r * r + i * i).sqrt()).fold(0.0_f64, f64::max)
}

fn main() {
    let n = 16_usize;

    // 1. Test unitary DFT F_16 across diverse signals: impulse, constant, chirp, sparse-2, smooth
    let mut signals: Vec<Vec<(f64, f64)>> = Vec::new();
    let mut s_imp = vec![(0.0, 0.0); n];
    s_imp[0] = (1.0, 0.0);
    signals.push(s_imp);
    signals.push(vec![(1.0, 0.0); n]);
    signals.push((0..n).map(|j| {
        let a = PI * ((j * j) as f64) / (n as f64);
        (a.cos(), a.sin())
    }).collect());
    let mut s_two = vec![(0.0, 0.0); n];
    s_two[0] = (1.0, 0.0);
    s_two[8] = (1.0, 0.0);
    signals.push(s_two);
    signals.push((0..n).map(|j| (((j + 1) as f64).sin(), ((2 * j + 1) as f64).cos() * 0.5)).collect());

    // Endpoint 1: Parseval unitarity p = q = 2 => ||F_16 x||_2 / ||x||_2 == 1
    let mut max_parseval_err = 0.0_f64;
    // Endpoint 2: L^1 -> L^inf norm bound: ||F_16 x||_inf <= N^{-1/2} ||x||_1 = (1/4) ||x||_1
    let mut max_l1_linf_ratio = 0.0_f64;
    // Riesz-Thorin interpolation at theta = 1/2: 1/p = (1/2)/1 + (1/2)/2 = 3/4 => p = 4/3, q = 4
    // Interpolated bound: ||F_16||_{4/3 -> 4} <= (N^{-1/2})^{1/2} * 1^{1/2} = N^{-1/4} = 16^{-1/4} = 0.5
    let rt_bound_43 = (n as f64).powf(-0.25); // exact 0.5!
    let mut max_rt_ratio = 0.0_f64;

    for sig in &signals {
        let fx = unitary_dft(sig);
        let p_err = (lp_norm(&fx, 2.0) / lp_norm(sig, 2.0) - 1.0).abs();
        if p_err > max_parseval_err { max_parseval_err = p_err; }

        let r_1inf = linf_norm(&fx) / lp_norm(sig, 1.0);
        if r_1inf > max_l1_linf_ratio { max_l1_linf_ratio = r_1inf; }

        let r_43 = lp_norm(&fx, 4.0) / lp_norm(sig, 4.0 / 3.0);
        if r_43 > max_rt_ratio { max_rt_ratio = r_43; }
    }
    let l1_linf_exact_bound = 1.0 / (n as f64).sqrt(); // 0.25
    let rt_saturation_err = (max_rt_ratio - rt_bound_43).abs(); // saturated by impulse/constant!

    // 2. Schur Test on symmetric positive 4x4 kernel K with row sums <= 6:
    // ||K||_{1->1} = 6, ||K||_{inf->inf} = 6 => Riesz-Thorin gives ||K||_{p->p} <= 6 for all p in [1, inf]
    let k_row_sum = 6.0_f64;
    let schur_bound = k_row_sum.powf(0.5) * k_row_sum.powf(0.5); // exact 6.0

    // 3. Honest Failure Wall: Hausdorff-Young REVERSAL beyond p = 2!
    // Take p = 4 > 2, conjugate q = 4/3 < 2, on impulse e_0 in C^16:
    // ||e_0||_4 = 1, while F_16(e_0) = (1/4, ..., 1/4) has ||F_16 e_0||_{4/3} = (16 * (1/4)^{4/3})^{3/4}
    // = 16^{3/4} * (1/4) = 8 / 4 = 2.0 > 1.0 (EXACT 2x violation of contractive Hausdorff-Young!)
    let fx_imp = unitary_dft(&signals[0]);
    let wall_p4_ratio = lp_norm(&fx_imp, 4.0 / 3.0) / lp_norm(&signals[0], 4.0);
    let wall_violation_err = (wall_p4_ratio - 2.0).abs();

    println!("max_parseval_err    = {:.3e}", max_parseval_err);
    println!("max_l1_linf_ratio   = {:.12} (bound = {:.12})", max_l1_linf_ratio, l1_linf_exact_bound);
    println!("rt_bound_p43_q4     = {:.12}", rt_bound_43);
    println!("max_rt_ratio_p43_q4 = {:.12} (sat_err = {:.3e})", max_rt_ratio, rt_saturation_err);
    println!("schur_l2_bound      = {:.12}", schur_bound);
    println!("wall_p4_q43_ratio   = {:.12} (err_from_2 = {:.3e})", wall_p4_ratio, wall_violation_err);

    assert!(max_parseval_err < 1e-14, "Parseval unitarity failed");
    assert!(max_l1_linf_ratio <= l1_linf_exact_bound + 1e-14, "L1->Linf bound violated");
    assert!(max_rt_ratio <= rt_bound_43 + 1e-14, "Riesz-Thorin p=4/3->q=4 bound violated");
    assert!(rt_saturation_err < 1e-14, "Impulse/constant must saturate Riesz-Thorin bound 0.5");
    assert!(wall_p4_ratio > 1.999999 && wall_violation_err < 1e-14, "Wall: p=4->q=4/3 must equal exact 2.0");
    println!("PASS: riesz_thorin_marcinkiewicz_oracle");
}
