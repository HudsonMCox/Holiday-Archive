// Pure-Rust exact numerical oracle for Wave-19 Batch 2 Suite 3:
// Onsager Reciprocal Relations, Positive Entropy Production & Casimir-Hall / Second-Law Walls
// Zero external crates; deterministic IEEE-754 f64 arithmetic.

fn quad2(l: [[f64; 2]; 2], x: [f64; 2]) -> f64 {
    l[0][0] * x[0] * x[0] + (l[0][1] + l[1][0]) * x[0] * x[1] + l[1][1] * x[1] * x[1]
}

fn main() {
    // 1. Symmetric positive-definite Onsager thermoelectric kinetic matrix L (T = 300 K):
    // L = [[5, 2], [2, 3]] => L_12 == L_21 (Onsager reciprocity), det(L) = 15 - 4 = 11 > 0
    let l_sym = [[5.0_f64, 2.0], [2.0, 3.0]];
    let recip_err = (l_sym[0][1] - l_sym[1][0]).abs();
    let det_sym = l_sym[0][0] * l_sym[1][1] - l_sym[0][1] * l_sym[1][0]; // 11.0
    let tr_sym = l_sym[0][0] + l_sym[1][1]; // 8.0
    // Exact eigenvalues: (8 +/- sqrt(64 - 44))/2 = 4 +/- sqrt(5) -> min_eig = 4 - sqrt(5) = 1.763932 > 0
    let min_eig_sym = 4.0 - 5.0_f64.sqrt();

    // Verify strict positive entropy production sigma = X^T L X >= min_eig * ||X||^2 on 360 unit directions
    let mut min_sigma_unit = f64::INFINITY;
    for k in 0..3600 {
        let th = (k as f64) * 2.0 * std::f64::consts::PI / 3600.0;
        let x = [th.cos(), th.sin()];
        let sig = quad2(l_sym, x);
        if sig < min_sigma_unit { min_sigma_unit = sig; }
    }
    let eig_match_err = (min_sigma_unit - min_eig_sym).abs();

    // Exact Kelvin-Thomson thermoelectric relation: Pi = T * S
    // S = L_12 / (T * L_11), Pi = L_21 / L_11 => Pi / (T * S) == L_21 / L_12 == 1 identically!
    let temp = 300.0_f64;
    let seebeck = l_sym[0][1] / (temp * l_sym[0][0]);
    let peltier = l_sym[1][0] / l_sym[0][0];
    let kelvin_err = (peltier - temp * seebeck).abs();

    // 2. Honest Failure Wall A: Magnetic Casimir-Onsager skew-symmetric Hall term L_A = [[0, 4], [-4, 0]]
    // L_12(B) = +4 != -4 = L_21(B) (symmetry broken by gap 8!), yet Hall dissipation X^T L_A X == 0 identically!
    let l_hall = [[0.0_f64, 4.0], [-4.0, 0.0]];
    let hall_asym_gap = (l_hall[0][1] - l_hall[1][0]).abs(); // 8.0
    let mut max_hall_diss = 0.0_f64;
    for k in 0..360 {
        let th = (k as f64) * 2.0 * std::f64::consts::PI / 360.0;
        let x = [th.cos(), th.sin()];
        let d = quad2(l_hall, x).abs();
        if d > max_hall_diss { max_hall_diss = d; }
    }

    // 3. Honest Failure Wall B: Second-Law Violation when off-diagonal coupling exceeds sqrt(L_11 * L_22)
    // L_bad = [[5, 4], [4, 3]] => det = 15 - 16 = -1 < 0!
    // At X = (3, -4): sigma = 5*9 + 8*(3)*(-4) + 3*16 = 45 - 96 + 48 = -3 < 0 (entropy DESTRUCTION!)
    let l_bad = [[5.0_f64, 4.0], [4.0, 3.0]];
    let det_bad = l_bad[0][0] * l_bad[1][1] - l_bad[0][1] * l_bad[1][0]; // -1.0
    let sigma_bad = quad2(l_bad, [3.0, -4.0]); // -3.0 < 0!

    println!("recip_err          = {:.3e}", recip_err);
    println!("det_sym            = {:.12}", det_sym);
    println!("tr_sym             = {:.12}", tr_sym);
    println!("min_sigma_unit     = {:.12} (err = {:.3e})", min_sigma_unit, eig_match_err);
    println!("kelvin_err         = {:.3e}", kelvin_err);
    println!("wall_hall_asym_gap = {:.12}", hall_asym_gap);
    println!("wall_max_hall_diss = {:.3e}", max_hall_diss);
    println!("wall_det_bad       = {:.12}", det_bad);
    println!("wall_sigma_bad     = {:.12}", sigma_bad);

    assert!(recip_err == 0.0, "Onsager reciprocity failed");
    assert!((det_sym - 11.0).abs() < 1e-14, "det(L) mismatch");
    assert!(min_sigma_unit > 1.76 && eig_match_err < 1e-4, "Entropy production min eig failed");
    assert!(kelvin_err < 1e-15, "Kelvin-Thomson relation failed");
    assert!((hall_asym_gap - 8.0).abs() < 1e-14 && max_hall_diss < 1e-15, "Wall A: Hall term failed");
    assert!((det_bad + 1.0).abs() < 1e-14 && (sigma_bad + 3.0).abs() < 1e-14, "Wall B: Second-law violation failed");
    println!("PASS: onsager_reciprocal_linear_resp_oracle");
}
