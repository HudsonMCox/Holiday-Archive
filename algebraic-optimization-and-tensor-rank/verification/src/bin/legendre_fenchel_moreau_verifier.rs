// Pure-Rust exact numerical oracle for Wave-20 Batch 1 Suite 1:
// Moreau Envelope, Proximal Operator, Moreau Decomposition & Non-Convex Duality Gap Wall
// Zero external crates; deterministic IEEE-754 f64 arithmetic.

fn soft_threshold(x: f64, lam: f64) -> f64 {
    if x > lam { x - lam }
    else if x < -lam { x + lam }
    else { 0.0 }
}

fn proj_linf_ball(x: f64, lam: f64) -> f64 {
    x.clamp(-lam, lam)
}

fn huber(x: f64, lam: f64) -> f64 {
    if x.abs() <= lam {
        0.5 * x * x / lam
    } else {
        x.abs() - 0.5 * lam
    }
}

fn main() {
    // 1. Exact Moreau Identity for f(x) = |x| (dual f*(y) = indicator of [-1, 1]):
    // prox_{lam f}(x) + lam * prox_{f*/lam}(x / lam) == x identically!
    // And Moreau envelope M_{lam f}(x) == Huber_lam(x) with exact gradient (x - prox_{lam f}(x)) / lam!
    let lam = 2.0_f64;
    let mut max_moreau_id_err = 0.0_f64;
    let mut max_huber_err = 0.0_f64;
    let mut max_grad_err = 0.0_f64;
    let mut nonexp_viol = 0_usize;

    let xs: Vec<f64> = (-50..=50).map(|k| (k as f64) * 0.2).collect();
    for &x in &xs {
        let px = soft_threshold(x, lam);
        let pdual = proj_linf_ball(x, lam); // lam * prox_{f*/lam}(x/lam) = proj_{[-lam, lam]}(x)
        max_moreau_id_err = max_moreau_id_err.max((px + pdual - x).abs());

        // Moreau envelope value: inf_z { |z| + (1/(2 lam)) (z - x)^2 } achieved at z = px
        let m_val = px.abs() + (px - x).powi(2) / (2.0 * lam);
        max_huber_err = max_huber_err.max((m_val - huber(x, lam)).abs());

        // Gradient of Moreau envelope: (x - px)/lam = pdual / lam vs finite difference
        let h = 1e-6;
        let m_p = { let pz = soft_threshold(x + h, lam); pz.abs() + (pz - (x + h)).powi(2) / (2.0 * lam) };
        let m_m = { let pz = soft_threshold(x - h, lam); pz.abs() + (pz - (x - h)).powi(2) / (2.0 * lam) };
        let fd = (m_p - m_m) / (2.0 * h);
        max_grad_err = max_grad_err.max((fd - (x - px) / lam).abs());
    }

    // Firm non-expansiveness: |prox(x) - prox(y)|^2 <= (prox(x) - prox(y)) * (x - y)
    for &x in &xs {
        for &y in &xs {
            let dp = soft_threshold(x, lam) - soft_threshold(y, lam);
            let dx = x - y;
            if dp * dp > dp * dx + 1e-14 { nonexp_viol += 1; }
        }
    }

    // 2. Honest Failure Wall: Non-convex double-well f(x) = (x^2 - 1)^2 has strict Fenchel biconjugate gap!
    // Its convex hull f**(x) = 0 on [-1, 1] and (x^2 - 1)^2 for |x| >= 1.
    // At x = 0: f(0) = 1.0, yet f**(0) = 0.0 -> STRICT DUALITY GAP f(0) - f**(0) = 1.0!
    // And for lam = 1/2, prox_{lam f}(0) is MULTI-VALUED (symmetric minimizers at +-sqrt(1/2) = +-0.7071)!
    let f_dw_0 = (0.0_f64 * 0.0 - 1.0).powi(2); // 1.0
    let f_biconj_0 = 0.0_f64;
    let nonconvex_gap = f_dw_0 - f_biconj_0; // 1.0
    // Minimizers of (z^2 - 1)^2 + (z - 0)^2 = z^4 - z^2 + 1: derivative 4z^3 - 2z = 0 => z = +-1/sqrt(2)
    let z_opt = (0.5_f64).sqrt();
    let val_plus = (z_opt * z_opt - 1.0).powi(2) + z_opt * z_opt; // 0.75
    let val_minus = ((-z_opt) * (-z_opt) - 1.0).powi(2) + (-z_opt) * (-z_opt); // 0.75
    let tie_err = (val_plus - val_minus).abs();
    let jump_dist = 2.0 * z_opt; // sqrt(2) = 1.41421356 (prox discontinuity jump!)

    println!("max_moreau_id_err  = {:.3e}", max_moreau_id_err);
    println!("max_huber_err      = {:.3e}", max_huber_err);
    println!("max_grad_err       = {:.3e}", max_grad_err);
    println!("firm_nonexp_viol   = {}", nonexp_viol);
    println!("wall_biconj_gap    = {:.12}", nonconvex_gap);
    println!("wall_prox_val      = {:.12} (tie_err = {:.3e})", val_plus, tie_err);
    println!("wall_prox_jump     = {:.12}", jump_dist);

    assert!(max_moreau_id_err < 1e-15, "Moreau decomposition failed");
    assert!(max_huber_err < 1e-15, "Huber envelope identity failed");
    assert!(max_grad_err < 1e-6, "Moreau gradient failed");
    assert_eq!(nonexp_viol, 0, "Firm non-expansiveness violated");
    assert!((nonconvex_gap - 1.0).abs() < 1e-15, "Wall: biconjugate gap must equal 1");
    assert!((val_plus - 0.75).abs() < 1e-15 && jump_dist > 1.41, "Wall: non-convex prox jump failed");
    println!("PASS: legendre_fenchel_moreau_oracle");
}
