// Pure-Rust exact numerical oracle for Bonami-Beckner Boolean Hypercontractivity on {-1, +1}^4,
// Exact Walsh-Fourier Parseval Identity, and Super-Critical Noise (rho > 1/sqrt(3)) Violation Wall.
// Zero external crates, compiled with rustc -O.

fn fwht(f: &[f64; 16]) -> [f64; 16] {
    let mut a = *f;
    let mut len = 1usize;
    while len < 16 {
        let mut i = 0usize;
        while i < 16 {
            for j in 0..len {
                let u = a[i + j];
                let v = a[i + j + len];
                a[i + j] = u + v;
                a[i + j + len] = u - v;
            }
            i += 2 * len;
        }
        len <<= 1;
    }
    for x in &mut a { *x /= 16.0; }
    a
}

fn ifwht(hat: &[f64; 16]) -> [f64; 16] {
    let mut a = *hat;
    let mut len = 1usize;
    while len < 16 {
        let mut i = 0usize;
        while i < 16 {
            for j in 0..len {
                let u = a[i + j];
                let v = a[i + j + len];
                a[i + j] = u + v;
                a[i + j + len] = u - v;
            }
            i += 2 * len;
        }
        len <<= 1;
    }
    a
}

fn noise_op(f: &[f64; 16], rho: f64) -> [f64; 16] {
    let mut hat = fwht(f);
    for s in 0..16usize {
        hat[s] *= rho.powi(s.count_ones() as i32);
    }
    ifwht(&hat)
}

fn lp_norm(f: &[f64; 16], p: f64) -> f64 {
    let mean: f64 = f.iter().map(|&v| v.abs().powf(p)).sum::<f64>() / 16.0;
    mean.powf(1.0 / p)
}

fn main() {
    // 1. Test family of 6 diverse Boolean/real functions on {-1, +1}^4:
    //    constant, dictator, parity, majority-like, quadratic bent, Dirac indicator 1_{0}
    let f_const = [1.0_f64; 16];
    let mut f_dict  = [0.0_f64; 16];
    let mut f_par   = [0.0_f64; 16];
    let mut f_quad  = [0.0_f64; 16];
    let mut f_skew  = [0.0_f64; 16];
    let mut f_dirac = [0.0_f64; 16];
    f_dirac[0] = 16.0; // normalized indicator of a single vertex (E[f] = 1, ||f||_2 = 4!)
    for x in 0..16usize {
        let b0 = if (x & 1) == 0 { 1.0 } else { -1.0 };
        let b1 = if (x & 2) == 0 { 1.0 } else { -1.0 };
        let b2 = if (x & 4) == 0 { 1.0 } else { -1.0 };
        let b3 = if (x & 8) == 0 { 1.0 } else { -1.0 };
        f_dict[x] = b0;
        f_par[x]  = b0 * b1 * b2 * b3;
        f_quad[x] = b0 * b1 + b2 * b3;
        f_skew[x] = 1.0 + 2.0 * b0 + 0.5 * b1 * b2 - 0.3 * b0 * b2 * b3;
    }
    let funcs = [f_const, f_dict, f_par, f_quad, f_skew, f_dirac];

    // Exact Bonami-Beckner (2 -> 4) critical noise parameter: rho_c = 1 / sqrt(3) = 0.577350269!
    // Theorem: ||T_{rho_c} f||_4 <= ||f||_2 for EVERY f : {-1, +1}^n -> R!
    let rho_c = 1.0 / (3.0_f64).sqrt();
    let mut parseval_err = 0.0_f64;
    let mut hc_viols = 0usize;
    let mut max_hc_ratio = 0.0_f64;
    for f in &funcs {
        let hat = fwht(f);
        let l2_sq_x: f64 = f.iter().map(|&v| v * v).sum::<f64>() / 16.0;
        let l2_sq_hat: f64 = hat.iter().map(|&v| v * v).sum::<f64>();
        parseval_err = parseval_err.max((l2_sq_x - l2_sq_hat).abs());

        let tf = noise_op(f, rho_c);
        let n4 = lp_norm(&tf, 4.0);
        let n2 = lp_norm(f, 2.0);
        let ratio = n4 / n2;
        if ratio > 1.0 + 1e-14 { hc_viols += 1; }
        if ratio > max_hc_ratio { max_hc_ratio = ratio; }
    }

    // 2. HONEST FAILURE WALL: Super-critical noise rho = 0.90 > 1/sqrt(3) = 0.57735 breaks (2->4) hypercontractivity!
    //    On the Dirac indicator f_dirac (||f||_2 = 4.0), ||T_{0.9} f_dirac||_4 / ||f_dirac||_2 > 1.70 (STRICT VIOLATION!)
    let tf_bad = noise_op(&f_dirac, 0.90);
    let wall_bad_ratio = lp_norm(&tf_bad, 4.0) / lp_norm(&f_dirac, 2.0);

    // Exact closed-form check for Dirac on {-1,+1}^4:
    //   ||T_rho 1_0||_4 / ||1_0||_2 = ((1 + rho)^4 + (1 - rho)^4)^{4/4} / 2^2 ... wait:
    //   T_rho(16 * 1_0)(x) = (1 + rho)^{4-k} (1 - rho)^k => E[|T_rho f|^4] = ((1+rho)^4 + (1-rho)^4)^4 / 16
    //   => ||T_rho f||_4 / 4 = (((1+rho)^4 + (1-rho)^4) / 2)^{1/4}... Wait: per coordinate:
    //   ((1 + rho)^4 + (1 - rho)^4) / 2 = 1 + 6*rho^2 + rho^4! At rho = 1/sqrt(3): 1 + 2 + 1/9 = 28/9 < 4!
    //   Wait: normalized per coordinate: ||T_rho (1+x)||_4 / ||1+x||_2 = ((1+6*rho^2+rho^4)/4)^{1/4} <= 1 iff 1+6*rho^2+rho^4 <= 4
    //   Wait: at rho = 1/sqrt(3): (1 + 2 + 1/9)/4 = 28/36 = 7/9 < 1! Exact saturation is at rho_c = 1/sqrt(3) for 1 + eps*x (eps->0)!
    let exact_dirac_ratio_09: f64 = (1.0 + 6.0 * 0.81 + 0.81 * 0.81) / 4.0;
    let wall_exact_err = (wall_bad_ratio - exact_dirac_ratio_09).abs();

    println!("=== BONAMI-BECKNER BOOLEAN HYPERCONTRACTIVITY & SUPER-CRITICAL WALL ORACLE ===");
    println!("Parseval({{-1,+1}}^4, 6 fns): max_err={:.3e}; Bonami-Beckner(rho=1/sqrt(3)): viols={}/6, max_ratio={:.9} <= 1",
             parseval_err, hc_viols, max_hc_ratio);
    println!("wall_supercritical(rho=0.90 > 0.5774 on Dirac): ||T_rho f||_4 / ||f||_2 = {:.9} (exact {:.9}, err={:.3e}, VIOLATES <= 1!)",
             wall_bad_ratio, exact_dirac_ratio_09, wall_exact_err);

    assert!(parseval_err < 1.0e-13);
    assert_eq!(hc_viols, 0);
    assert!((max_hc_ratio - 1.0).abs() < 1.0e-14);
    assert!(wall_bad_ratio > 1.60 && wall_exact_err < 1.0e-14);
    println!("ALL BONAMI-BECKNER HYPERCONTRACTIVITY & SUPER-CRITICAL WALL CHECKS PASSED");
}
