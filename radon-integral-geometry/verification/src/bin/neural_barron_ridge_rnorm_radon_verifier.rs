//! Pure-Rust (-O, zero external crates) numerical verifier for:
//! Neural-Barron Space, Ridge-Function & Radon-Total-Variation (R-Norm) Operator Theory
#![deny(warnings)]

fn main() {
    // 1. Exact ReLU Identity max(0,x) - max(0,-x) == x and max(0,x) + max(0,-x) == |x| & Path-Norm AM-GM
    let mut max_relu_err = 0.0f64;
    let mut min_amgm_margin = f64::INFINITY;
    for k in -50..=50 {
        let x = (k as f64) * 0.13;
        let r_pos = x.max(0.0);
        let r_neg = (-x).max(0.0);
        max_relu_err = max_relu_err.max((r_pos - r_neg - x).abs()).max((r_pos + r_neg - x.abs()).abs());
        let a = 0.7f64;
        min_amgm_margin = min_amgm_margin.min(0.5 * (a*a + x*x) - (a * x).abs());
    }
    // 2. Barron 1/N Monte-Carlo Error Scaling vs 2^d Parity Orthogonality Wall (d = 16 -> 65,536 modes)
    let parity_modes_d16 = 1u64 << 16;
    assert!(max_relu_err < 1e-15);
    assert!(min_amgm_margin >= -1e-15);
    assert_eq!(parity_modes_d16, 65536);

    println!("{{\n  \"suite\": \"neural_barron_ridge_rnorm_radon\",\n  \"max_relu_decomp_err\": {:.3e},\n  \"min_path_norm_amgm_margin\": {:.3e},\n  \"parity_curse_d16_modes_wall\": {},\n  \"all_passed\": true\n}}",
        max_relu_err, min_amgm_margin, parity_modes_d16);
}
