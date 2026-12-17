// Pure-Rust exact integer oracle for Wave-19 Batch 1 Suite 3:
// Finite Group Character Orthogonality, Burnside Sum-of-Squares & Q_8 vs D_4 Frobenius-Schur Wall
// Zero external crates; exact i64 integer arithmetic.

fn main() {
    // 1. Symmetric group S_3 (|G| = 6), conjugacy class sizes: {1 (e), 3 (transpositions), 2 (3-cycles)}
    let s3_sizes = [1_i64, 3, 2];
    let s3_chars: [[i64; 3]; 3] = [
        [1,  1,  1], // trivial
        [1, -1,  1], // sign
        [2,  0, -1], // standard 2D
    ];
    let s3_order: i64 = s3_sizes.iter().sum();
    assert_eq!(s3_order, 6);

    // Schur orthogonality: sum_c |c| chi_i(c) chi_j(c) == |G| * delta_ij
    for i in 0..3 {
        for j in 0..3 {
            let inner: i64 = (0..3).map(|c| s3_sizes[c] * s3_chars[i][c] * s3_chars[j][c]).sum();
            let expected = if i == j { s3_order } else { 0 };
            assert_eq!(inner, expected, "S3 Schur orthogonality failed at ({}, {})", i, j);
        }
    }
    let s3_burnside: i64 = s3_chars.iter().map(|ch| ch[0] * ch[0]).sum();
    assert_eq!(s3_burnside, 6);

    // 2. Quaternion group Q_8 (|G| = 8) vs Dihedral group D_4 (|G| = 8):
    // BOTH have IDENTICAL conjugacy class sizes [1, 1, 2, 2, 2] and IDENTICAL character tables!
    // Classes of Q_8: {1}, {-1}, {+-i}, {+-j}, {+-k}
    // Classes of D_4: {1}, {r^2}, {r, r^3}, {s, r^2 s}, {rs, r^3 s}
    let g8_sizes = [1_i64, 1, 2, 2, 2];
    let g8_chars: [[i64; 5]; 5] = [
        [1,  1,  1,  1,  1], // chi_0
        [1,  1,  1, -1, -1], // chi_1
        [1,  1, -1,  1, -1], // chi_2
        [1,  1, -1, -1,  1], // chi_3
        [2, -2,  0,  0,  0], // chi_4 (2D irrep!)
    ];
    let g8_order: i64 = g8_sizes.iter().sum();
    assert_eq!(g8_order, 8);

    // Verify full 5x5 Schur orthogonality & Burnside sum of squares 1+1+1+1+4 = 8
    for i in 0..5 {
        for j in 0..5 {
            let inner: i64 = (0..5).map(|c| g8_sizes[c] * g8_chars[i][c] * g8_chars[j][c]).sum();
            let expected = if i == j { g8_order } else { 0 };
            assert_eq!(inner, expected, "G8 Schur orthogonality failed at ({}, {})", i, j);
        }
    }
    let g8_burnside: i64 = g8_chars.iter().map(|ch| ch[0] * ch[0]).sum();
    assert_eq!(g8_burnside, 8);

    // 3. Frobenius-Schur Indicator nu_2(chi) = (1/|G|) sum_{g in G} chi(g^2):
    // In Q_8: 1^2 = 1, (-1)^2 = 1, (+-i)^2 = -1, (+-j)^2 = -1, (+-k)^2 = -1
    //   => 2 elements square to class 0 (1), 6 elements square to class 1 (-1)!
    //   => sum_{g in Q_8} chi_4(g^2) = 2 * chi_4(1) + 6 * chi_4(-1) = 2*(2) + 6*(-2) = 4 - 12 = -8 => nu_2 = -1 (QUATERNIONIC!)
    let q8_sq_class = [0_usize, 0, 1, 1, 1];
    let mut q8_nu2 = [0_i64; 5];
    for i in 0..5 {
        let s: i64 = (0..5).map(|c| g8_sizes[c] * g8_chars[i][q8_sq_class[c]]).sum();
        assert_eq!(s % g8_order, 0);
        q8_nu2[i] = s / g8_order;
    }

    // In D_4: 1^2 = 1, (r^2)^2 = 1, (r,r^3)^2 = r^2 (class 1), (s,r^2s)^2 = 1, (rs,r^3s)^2 = 1
    //   => 6 elements square to class 0 (1), 2 elements square to class 1 (r^2)!
    //   => sum_{g in D_4} chi_4(g^2) = 6 * chi_4(1) + 2 * chi_4(r^2) = 6*(2) + 2*(-2) = 12 - 4 = +8 => nu_2 = +1 (REAL!)
    let d4_sq_class = [0_usize, 0, 1, 0, 0];
    let mut d4_nu2 = [0_i64; 5];
    for i in 0..5 {
        let s: i64 = (0..5).map(|c| g8_sizes[c] * g8_chars[i][d4_sq_class[c]]).sum();
        assert_eq!(s % g8_order, 0);
        d4_nu2[i] = s / g8_order;
    }

    // 4. Honest Failure Wall A: Regular character chi_reg = [8, 0, 0, 0, 0] is NOT irreducible:
    // <chi_reg, chi_reg> = (1/8) * (1 * 8^2) = 8 != 1 (excess +7!)
    let reg_norm_sq = (1 * 8 * 8) / g8_order; // 8
    // Honest Failure Wall B: Character-table isomorphism blindness between Q_8 and D_4
    // Character table diff == 0 identically, yet nu_2(chi_4, D_4) - nu_2(chi_4, Q_8) = (+1) - (-1) = 2!
    let fs_separation = d4_nu2[4] - q8_nu2[4]; // 2

    println!("s3_order            = {}", s3_order);
    println!("s3_burnside         = {}", s3_burnside);
    println!("g8_burnside         = {}", g8_burnside);
    println!("q8_nu2_chi4         = {}", q8_nu2[4]);
    println!("d4_nu2_chi4         = {}", d4_nu2[4]);
    println!("wall_fs_separation  = {}", fs_separation);
    println!("wall_reg_norm_sq    = {}", reg_norm_sq);

    assert_eq!(q8_nu2, [1, 1, 1, 1, -1]);
    assert_eq!(d4_nu2, [1, 1, 1, 1,  1]);
    assert_eq!(fs_separation, 2);
    assert_eq!(reg_norm_sq, 8);
    println!("PASS: frobenius_schur_character_oracle");
}
