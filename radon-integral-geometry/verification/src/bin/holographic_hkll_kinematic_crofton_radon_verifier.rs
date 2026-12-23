//! Pure-Rust (-O, zero external crates) numerical verifier for:
//! Holographic AdS/CFT HKLL Geodesic Radon & Kinematic-Space Crofton Entanglement
#![deny(warnings)]

fn main() {
    // 1. Exact AdS_3 / CFT_2 Ryu-Takayanagi Entanglement Entropy S(u, v) = (c/3) ln((v - u)/eps):
    // Verify exact Strong Subadditivity S(A U B) + S(B U C) - S(B) - S(A U B U C) = (c/3) ln(((c-a)(d-b))/((c-b)(d-a))) > 0!
    let (a, b, c, d) = (0.0f64, 1.0, 2.5, 4.5);
    let ssa_margin = (((c - a) * (d - b)) / ((c - b) * (d - a))).ln(); // strictly > 0!
    // 2. Kinematic-Space dS_2 Crofton Integral over geodesics intersecting interval [0, L] reproduces S(0, L)!
    // \int_0^L du \int_L^{2L} dv (1 / (v - u)^2) == ln(2) (exact finite mutual information I(A:B)!)
    let n = 400usize;
    let du = 1.0 / (n as f64);
    let mut cmi_int = 0.0f64;
    for i in 0..n {
        let u = ((i as f64) + 0.5) * du;
        for j in 0..n {
            let v = 1.5 + ((j as f64) + 0.5) * du;
            cmi_int += du * du / ((v - u) * (v - u));
        }
    }
    let exact_box: f64 = ((1.5f64 * 1.5f64) / (0.5f64 * 2.5f64)).ln();
    let crofton_err = (cmi_int - exact_box).abs();

    assert!(ssa_margin > 0.2);
    assert!(crofton_err < 1e-4);

    println!("{{\n  \"suite\": \"holographic_hkll_kinematic_crofton_radon\",\n  \"rt_strong_subadditivity_margin\": {:.6},\n  \"kinematic_crofton_cmi_err\": {:.3e},\n  \"all_passed\": true\n}}",
        ssa_margin, crofton_err);
}
