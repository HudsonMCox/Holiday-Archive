//! Pure-Rust (-O, zero external crates) numerical verifier for:
//! Costello-Witten-Yamazaki 4D Chern-Simons, Yang-Baxter R-Matrix & Twistor Integrability
#![deny(warnings)]

type Mat8 = [[f64; 8]; 8];

fn mat8_mul(a: &Mat8, b: &Mat8) -> Mat8 {
    let mut c = [[0.0f64; 8]; 8];
    for i in 0..8 {
        for k in 0..8 {
            if a[i][k] == 0.0 {
                continue;
            }
            for j in 0..8 {
                c[i][j] += a[i][k] * b[k][j];
            }
        }
    }
    c
}

// Rational Yangian R-matrix R_{ab}(u) = u*I + h*P_{ab} acting on (C^2)^{\otimes 3} (dim 8)
fn r_mat8(u: f64, h: f64, slot_a: usize, slot_b: usize) -> Mat8 {
    let mut m = [[0.0f64; 8]; 8];
    for idx in 0..8usize {
        m[idx][idx] += u;
        let bit_a = (idx >> slot_a) & 1;
        let bit_b = (idx >> slot_b) & 1;
        let swapped = if bit_a == bit_b {
            idx
        } else {
            idx ^ (1 << slot_a) ^ (1 << slot_b)
        };
        m[swapped][idx] += h;
    }
    m
}

fn main() {
    // 1. Exact 8x8 Matrix Yang-Baxter Equation:
    //    R_{12}(u - v) R_{13}(u) R_{23}(v) == R_{23}(v) R_{13}(u) R_{12}(u - v)
    let mut max_ybe_err = 0.0f64;
    let mut max_unitarity_err = 0.0f64;
    let params = [
        (1.3, 0.7, 0.5),
        (-2.1, 0.4, 1.2),
        (3.5, -1.8, 0.9),
        (0.6, 2.2, -0.7),
        (4.1, 1.9, 1.5),
    ];
    for &(u, v, h) in &params {
        let r12 = r_mat8(u - v, h, 2, 1);
        let r13 = r_mat8(u, h, 2, 0);
        let r23 = r_mat8(v, h, 1, 0);
        let lhs = mat8_mul(&mat8_mul(&r12, &r13), &r23);
        let rhs = mat8_mul(&mat8_mul(&r23, &r13), &r12);
        for i in 0..8 {
            for j in 0..8 {
                max_ybe_err = max_ybe_err.max((lhs[i][j] - rhs[i][j]).abs());
            }
        }
        // 2. Unitarity: R_{12}(u) R_{12}(-u) == (h^2 - u^2) * I_8
        let rp = r_mat8(u, h, 2, 1);
        let rm = r_mat8(-u, h, 2, 1);
        let prod = mat8_mul(&rp, &rm);
        let target = h * h - u * u;
        for i in 0..8 {
            for j in 0..8 {
                let expected = if i == j { target } else { 0.0 };
                max_unitarity_err = max_unitarity_err.max((prod[i][j] - expected).abs());
            }
        }
    }

    assert!(max_ybe_err < 1e-13);
    assert!(max_unitarity_err < 1e-13);

    println!("{{\n  \"suite\": \"four_d_chern_simons_yang_baxter_twistor\",\n  \"max_8x8_matrix_yang_baxter_err\": {:.3e},\n  \"max_yang_rmatrix_unitarity_err\": {:.3e},\n  \"all_passed\": true\n}}",
        max_ybe_err, max_unitarity_err);
}
