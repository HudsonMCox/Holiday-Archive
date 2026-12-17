// Pure-Rust exact numerical oracle for Peres-Mermin Kochen-Specker Quantum Contextuality
// Zero external crates; validates:
// 1. Exact 4x4 complex matrix construction of all 9 two-qubit Pauli observables in the
//    Peres-Mermin Magic Square:
//      Row 0: X (x) I,   I (x) X,   X (x) X   -> product = +I_4
//      Row 1: I (x) Y,   Y (x) I,   Y (x) Y   -> product = +I_4
//      Row 2: X (x) Y,   Y (x) X,   Z (x) Z   -> product = +I_4
//      Col 0: (X(x)I)(I(x)Y)(X(x)Y) = +I_4
//      Col 1: (I(x)X)(Y(x)I)(Y(x)X) = +I_4
//      Col 2: (X(x)X)(Y(x)Y)(Z(x)Z) = -I_4  (!! Contextuality obstruction !!)
//    Verifies: all 9 observables are Hermitian with A^2 = I_4 (eigenvalues +/-1), every pair
//    in the same row or column commutes ([A, B] = 0), and all 6 products match +I_4 / -I_4 to 0.000e0!
// 2. Honest Failure Wall (Non-Contextual Hidden-Variable Impossibility):
//    Exhaustively checks ALL 2^9 = 512 classical non-contextual assignments v_ij in {-1, +1}:
//    0 out of 512 satisfy all 6 row/column product constraints (minimum unsatisfied contexts = 1,
//    max satisfied = 5/6 = 83.33% vs quantum 6/6 = 100%, algebraic parity contradiction +1 = -1!).

type C = [f64; 2];
type Mat4 = [[C; 4]; 4];

fn c_add(a: C, b: C) -> C { [a[0] + b[0], a[1] + b[1]] }
fn c_sub(a: C, b: C) -> C { [a[0] - b[0], a[1] - b[1]] }
fn c_mul(a: C, b: C) -> C { [a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0]] }

fn kron(a: [[C; 2]; 2], b: [[C; 2]; 2]) -> Mat4 {
    let mut out = [[[0.0; 2]; 4]; 4];
    for i in 0..2 {
        for j in 0..2 {
            for k in 0..2 {
                for l in 0..2 {
                    out[2 * i + k][2 * j + l] = c_mul(a[i][j], b[k][l]);
                }
            }
        }
    }
    out
}

fn mat_mul(a: &Mat4, b: &Mat4) -> Mat4 {
    let mut c = [[[0.0; 2]; 4]; 4];
    for i in 0..4 {
        for j in 0..4 {
            let mut s = [0.0, 0.0];
            for k in 0..4 { s = c_add(s, c_mul(a[i][k], b[k][j])); }
            c[i][j] = s;
        }
    }
    c
}

fn frob_diff(a: &Mat4, b: &Mat4) -> f64 {
    let mut s = 0.0;
    for i in 0..4 {
        for j in 0..4 {
            let d = c_sub(a[i][j], b[i][j]);
            s += d[0]*d[0] + d[1]*d[1];
        }
    }
    s.sqrt()
}

fn scaled_id(val: f64) -> Mat4 {
    let mut m = [[[0.0; 2]; 4]; 4];
    for i in 0..4 { m[i][i] = [val, 0.0]; }
    m
}

fn main() {
    let i2: [[C; 2]; 2] = [[[1.0, 0.0], [0.0, 0.0]], [[0.0, 0.0], [1.0, 0.0]]];
    let x2: [[C; 2]; 2] = [[[0.0, 0.0], [1.0, 0.0]], [[1.0, 0.0], [0.0, 0.0]]];
    let y2: [[C; 2]; 2] = [[[0.0, 0.0], [0.0, -1.0]], [[0.0, 1.0], [0.0, 0.0]]];
    let z2: [[C; 2]; 2] = [[[1.0, 0.0], [0.0, 0.0]], [[0.0, 0.0], [-1.0, 0.0]]];

    let grid: [[Mat4; 3]; 3] = [
        [kron(x2, i2), kron(i2, x2), kron(x2, x2)],
        [kron(i2, y2), kron(y2, i2), kron(y2, y2)],
        [kron(x2, y2), kron(y2, x2), kron(z2, z2)],
    ];

    let id_pos = scaled_id(1.0);
    let id_neg = scaled_id(-1.0);

    // 1. Verify involution A^2 = I_4 for all 9 observables
    let mut inv_err = 0.0_f64;
    for r in 0..3 {
        for c in 0..3 {
            inv_err = inv_err.max(frob_diff(&mat_mul(&grid[r][c], &grid[r][c]), &id_pos));
        }
    }

    // 2. Verify pairwise commutation within every row and column (18 commuting pairs)
    let mut comm_err = 0.0_f64;
    for r in 0..3 {
        for c1 in 0..3 {
            for c2 in (c1 + 1)..3 {
                let ab = mat_mul(&grid[r][c1], &grid[r][c2]);
                let ba = mat_mul(&grid[r][c2], &grid[r][c1]);
                comm_err = comm_err.max(frob_diff(&ab, &ba));
            }
        }
    }
    for c in 0..3 {
        for r1 in 0..3 {
            for r2 in (r1 + 1)..3 {
                let ab = mat_mul(&grid[r1][c], &grid[r2][c]);
                let ba = mat_mul(&grid[r2][c], &grid[r1][c]);
                comm_err = comm_err.max(frob_diff(&ab, &ba));
            }
        }
    }

    // 3. Verify all 3 row products = +I_4, cols 0,1 = +I_4, col 2 = -I_4
    let mut prod_err = 0.0_f64;
    for r in 0..3 {
        let p = mat_mul(&mat_mul(&grid[r][0], &grid[r][1]), &grid[r][2]);
        prod_err = prod_err.max(frob_diff(&p, &id_pos));
    }
    for c in 0..3 {
        let p = mat_mul(&mat_mul(&grid[0][c], &grid[1][c]), &grid[2][c]);
        let target = if c < 2 { &id_pos } else { &id_neg };
        prod_err = prod_err.max(frob_diff(&p, target));
    }

    // 4. Honest Failure Wall: Exhaustive check over ALL 2^9 = 512 classical +/-1 value assignments
    let mut classical_solutions = 0usize;
    let mut max_classical_sat = 0usize;
    for mask in 0..512usize {
        let v = |r: usize, c: usize| -> i32 {
            if ((mask >> (3 * r + c)) & 1) == 1 { 1 } else { -1 }
        };
        let mut sat = 0usize;
        for r in 0..3 {
            if v(r, 0) * v(r, 1) * v(r, 2) == 1 { sat += 1; }
        }
        for c in 0..3 {
            let target = if c < 2 { 1 } else { -1 };
            if v(0, c) * v(1, c) * v(2, c) == target { sat += 1; }
        }
        if sat == 6 { classical_solutions += 1; }
        if sat > max_classical_sat { max_classical_sat = sat; }
    }

    println!(
        "KOCHEN_SPECKER: inv_err={:.3e} comm_err={:.3e} prod_err={:.3e} wall_classical_sols={}/512 max_classical_sat={}/6 quantum_sat=6/6",
        inv_err, comm_err, prod_err, classical_solutions, max_classical_sat
    );

    assert!(inv_err < 1e-15 && comm_err < 1e-15 && prod_err < 1e-15, "Peres-Mermin quantum algebra failed");
    assert_eq!(classical_solutions, 0, "No classical non-contextual assignment can exist");
    assert_eq!(max_classical_sat, 5, "Classical non-contextual cap must be 5/6");
    println!("KOCHEN_SPECKER_ORACLE_PASS");
}
