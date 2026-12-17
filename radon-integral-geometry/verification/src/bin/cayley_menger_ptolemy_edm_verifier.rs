// Pure-Rust exact integer oracle for Wave-21 Batch 1 Suite 4:
// Cayley-Menger Determinant, Ptolemy Cyclic Inequality & Non-Euclidean Triangle-Violation Wall
// Zero external crates; exact i64 integer arithmetic.

fn det4(m: [[i64; 4]; 4]) -> i64 {
    let det3 = |s: [[i64; 3]; 3]| -> i64 {
        s[0][0] * (s[1][1] * s[2][2] - s[1][2] * s[2][1])
            - s[0][1] * (s[1][0] * s[2][2] - s[1][2] * s[2][0])
            + s[0][2] * (s[1][0] * s[2][1] - s[1][1] * s[2][0])
    };
    let mut d = 0_i64;
    for col in 0..4 {
        let mut sub = [[0_i64; 3]; 3];
        for r in 1..4 {
            let mut sc = 0;
            for c in 0..4 {
                if c != col {
                    sub[r - 1][sc] = m[r][c];
                    sc += 1;
                }
            }
        }
        let sign = if col % 2 == 0 { 1 } else { -1 };
        d += sign * m[0][col] * det3(sub);
    }
    d
}

fn cayley_menger_3(d12_sq: i64, d13_sq: i64, d23_sq: i64) -> i64 {
    // 16 * Area^2 == -det(CM_3)
    let cm = [
        [0, 1, 1, 1],
        [1, 0, d12_sq, d13_sq],
        [1, d12_sq, 0, d23_sq],
        [1, d13_sq, d23_sq, 0],
    ];
    det4(cm)
}

fn main() {
    // 1. Exact 3-4-5 right triangle: d12^2 = 9, d13^2 = 16, d23^2 = 25
    // Exact area A = 6 => 16 * A^2 = 16 * 36 = 576 => det(CM_3) == -576!
    let det_345 = cayley_menger_3(9, 16, 25);
    let area16_sq_345 = -det_345;
    assert_eq!(area16_sq_345, 576);

    // Equilateral triangle of side 2: d^2 = 4 -> 16 * (sqrt(3))^2 = 48 => det(CM_3) == -48!
    let det_eq2 = cayley_menger_3(4, 4, 4);
    assert_eq!(-det_eq2, 48);

    // 2. Ptolemy's Theorem on cyclic rectangle 3x4 (diagonals 5 and 5):
    // AC * BD = 5 * 5 = 25 == AB * CD + BC * DA = 3*3 + 4*4 = 9 + 16 = 25 (EXACT EQUALITY!)
    let ptolemy_cyclic_diff = (5_i64 * 5) - (3 * 3 + 4 * 4);
    assert_eq!(ptolemy_cyclic_diff, 0);

    // Strict Ptolemy inequality on non-cyclic kite: A=(0,0), B=(3,0), C=(4,4), D=(0,3)
    // AB^2 = 9, CD^2 = 17, BC^2 = 17, DA^2 = 9, AC^2 = 32, BD^2 = 18
    // (AC * BD)^2 = 32 * 18 = 576 => AC * BD = 24
    // (AB * CD + BC * DA)^2 = (3*sqrt(17) + 3*sqrt(17))^2 = 36 * 17 = 612 > 576!
    // Strict squared Ptolemy margin: 612 - 576 = 36 > 0!
    let ptolemy_noncyclic_sq_margin = 36_i64 * 17 - 32 * 18;
    assert_eq!(ptolemy_noncyclic_sq_margin, 36);

    // 3. Honest Failure Wall: Non-Euclidean metric (1, 1, 3) violates triangle inequality (3 > 1 + 1)!
    // Squared distances (1, 1, 9) => -det(CM_3) = (1+1+3)(-1+1+3)(1-1+3)(1+1-3) = 5*3*3*(-1) = -45 < 0!
    // Negative 16*Area^2 = -45 certifies NO Euclidean embedding in ANY R^d exists!
    let det_bad = cayley_menger_3(1, 1, 9);
    let wall_neg_area16_sq = -det_bad; // -45 < 0!
    assert_eq!(wall_neg_area16_sq, -45);

    println!("det_cm_345             = {} (16*A^2 = {})", det_345, area16_sq_345);
    println!("det_cm_eq2             = {} (16*A^2 = {})", det_eq2, -det_eq2);
    println!("ptolemy_cyclic_diff    = {}", ptolemy_cyclic_diff);
    println!("ptolemy_noncyclic_gap  = {}", ptolemy_noncyclic_sq_margin);
    println!("wall_bad_cm_det        = {} (16*A^2 = {})", det_bad, wall_neg_area16_sq);

    println!("PASS: cayley_menger_metric_oracle");
}
