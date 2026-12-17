// Pure-Rust exact integer oracle for Hadamard's Determinant Bound (Sylvester H_4 Saturation),
// Fischer's SPD Block-Determinant Inequality, and Indefinite-Matrix Fischer Violation Wall.
// Zero external crates, compiled with rustc -O.

// Exact 4x4 integer determinant via cofactor expansion
fn det3(m: [[i64; 3]; 3]) -> i64 {
    m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
}

fn det4(m: [[i64; 4]; 4]) -> i64 {
    let mut d = 0i64;
    for col in 0..4 {
        let mut sub = [[0i64; 3]; 3];
        for r in 1..4 {
            let mut sc = 0;
            for c in 0..4 {
                if c == col { continue; }
                sub[r - 1][sc] = m[r][c];
                sc += 1;
            }
        }
        let sgn = if col % 2 == 0 { 1 } else { -1 };
        d += sgn * m[0][col] * det3(sub);
    }
    d
}

fn main() {
    // 1. Exact Hadamard Saturation on 4x4 Sylvester-Hadamard matrix H_4 in {+-1}^{4x4}:
    //    Each row has ||r_i||_2^2 = 4 => Hadamard upper bound (det H_4)^2 <= 4^4 = 256 => |det| <= 16.
    //    H_4 achieves |det H_4| = 16 EXACTLY (zero slack)!
    let h4 = [
        [ 1,  1,  1,  1],
        [ 1, -1,  1, -1],
        [ 1,  1, -1, -1],
        [ 1, -1, -1,  1],
    ];
    let det_h4 = det4(h4);
    let hadamard_sq_bound: i64 = h4.iter().map(|r| r.iter().map(|&v| v * v).sum::<i64>()).product();
    let hadamard_slack = hadamard_sq_bound - det_h4 * det_h4;

    // 2. Exact Fischer Block-Determinant Inequality on 4x4 SPD tridiagonal matrix M:
    //    B = [[4, -1], [-1, 4]] (det = 15), D = [[4, -1], [-1, 4]] (det = 15), C = [[0, 0], [-1, 0]]
    //    det(M) = 209 < 225 = det(B) * det(D), strict Fischer gap = 16 > 0!
    //    Also Hadamard bound for M: row norm^2 = 17, 18, 18, 17 => product = 93636, det^2 = 43681 <= 93636!
    let m_spd = [
        [ 4, -1,  0,  0],
        [-1,  4, -1,  0],
        [ 0, -1,  4, -1],
        [ 0,  0, -1,  4],
    ];
    let det_m_spd = det4(m_spd);
    let det_b = m_spd[0][0] * m_spd[1][1] - m_spd[0][1] * m_spd[1][0];
    let det_d = m_spd[2][2] * m_spd[3][3] - m_spd[2][3] * m_spd[3][2];
    let fischer_gap_spd = det_b * det_d - det_m_spd; // 225 - 209 = 16!

    // 3. HONEST FAILURE WALL: Symmetric INDEFINITE 4x4 block matrix VIOLATES Fischer's inequality!
    //    B = diag(1, -1) (det B = -1), D = diag(1, -1) (det D = -1) => det(B)*det(D) = +1.
    //    Off-diagonal coupling C = [[0, 2], [2, 0]] gives det(M_indef) = +25 >> +1 = det(B)*det(D)!
    //    Fischer violation = 25 - 1 = +24 (proving positive-definiteness is strictly necessary for Fischer!).
    let m_indef = [
        [ 1,  0,  0,  2],
        [ 0, -1,  2,  0],
        [ 0,  2,  1,  0],
        [ 2,  0,  0, -1],
    ];
    let det_m_indef = det4(m_indef);
    let det_b_ind = m_indef[0][0] * m_indef[1][1] - m_indef[0][1] * m_indef[1][0];
    let det_d_ind = m_indef[2][2] * m_indef[3][3] - m_indef[2][3] * m_indef[3][2];
    let wall_fischer_violation = det_m_indef - det_b_ind * det_d_ind; // 25 - 1 = 24!

    // Verify Hadamard bound STILL holds for m_indef: row norm^2 = 5 each => prod = 625 == 25^2!
    let indef_had_bound: i64 = m_indef.iter().map(|r| r.iter().map(|&v| v * v).sum::<i64>()).product();

    println!("=== HADAMARD & FISCHER DETERMINANT BOUND & INDEFINITE WALL ORACLE ===");
    println!("Hadamard H_4: det={}, det^2={}, bound={}, slack={} (EXACT SATURATION!)",
             det_h4, det_h4 * det_h4, hadamard_sq_bound, hadamard_slack);
    println!("Fischer SPD tridiag: det(M)={}, det(B)*det(D)={}*{}={}, gap={}",
             det_m_spd, det_b, det_d, det_b * det_d, fischer_gap_spd);
    println!("wall_indefinite_Fischer: det(M_indef)={}, det(B)*det(D)={}, violation=+{} (Hadamard^2={} still holds!)",
             det_m_indef, det_b_ind * det_d_ind, wall_fischer_violation, indef_had_bound);

    assert_eq!((det_h4.abs(), hadamard_sq_bound, hadamard_slack), (16, 256, 0));
    assert_eq!((det_m_spd, det_b, det_d, fischer_gap_spd), (209, 15, 15, 16));
    assert_eq!((det_m_indef, det_b_ind * det_d_ind, wall_fischer_violation), (25, 1, 24));
    assert_eq!(det_m_indef * det_m_indef, indef_had_bound);
    println!("ALL HADAMARD-FISCHER & INDEFINITE WALL CHECKS PASSED");
}
