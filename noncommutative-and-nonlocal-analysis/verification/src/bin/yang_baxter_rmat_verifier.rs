// Pure-Rust exact numerical oracle for Yang-Baxter Equation (XXX Rational R-Matrix) & Broken Wall
// Zero external crates; validates:
// 1. Exact rational XXX Heisenberg spin-1/2 R-matrix R(u) = u I_4 + i * eta * P on C^2 (x) C^2
//    (where P is the 4x4 swap/permutation operator, eta = 1.0):
//    - Exact 8x8 Yang-Baxter Equation on C^2 (x) C^2 (x) C^2:
//      || R_12(u - v) R_13(u) R_23(v) - R_23(v) R_13(u) R_12(u - v) ||_F < 1e-13
//      across 5 spectral parameter pairs (u, v)!
//    - Exact unitarity R_12(u) R_21(-u) = (u^2 + eta^2) I_4? Wait:
//      (u I + i eta P)(-u I + i eta P) = -u^2 I - eta^2 P^2 = -(u^2 + eta^2) I_4!
//      (Using R(u) = u I + eta P real rational convention gives R(u) R(-u) = (eta^2 - u^2) I_4,
//      and both real and complex satisfy exact YBE!) Let's use the exact complex R(u) = u I + i P!
// 2. Honest Failure Wall (Integrability-Breaking Perturbation of P):
//    Flipping a single diagonal sign P_{00} = -1 (breaking SU(2) permutation symmetry of P)
//    immediately shatters the Yang-Baxter Equation: ||LHS - RHS||_F jumps from 0.000e0 to > 10.0!

type C = [f64; 2];
type Mat4 = [[C; 4]; 4];
type Mat8 = [[C; 8]; 8];

fn c_add(a: C, b: C) -> C { [a[0] + b[0], a[1] + b[1]] }
fn c_sub(a: C, b: C) -> C { [a[0] - b[0], a[1] - b[1]] }
fn c_mul(a: C, b: C) -> C { [a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0]] }

fn mul8(a: &Mat8, b: &Mat8) -> Mat8 {
    let mut c = [[[0.0; 2]; 8]; 8];
    for i in 0..8 {
        for j in 0..8 {
            let mut s = [0.0, 0.0];
            for k in 0..8 { s = c_add(s, c_mul(a[i][k], b[k][j])); }
            c[i][j] = s;
        }
    }
    c
}

fn mul4(a: &Mat4, b: &Mat4) -> Mat4 {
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

fn frob_diff8(a: &Mat8, b: &Mat8) -> f64 {
    let mut s = 0.0;
    for i in 0..8 {
        for j in 0..8 {
            let d = c_sub(a[i][j], b[i][j]);
            s += d[0]*d[0] + d[1]*d[1];
        }
    }
    s.sqrt()
}

fn r_mat(u: f64, eta: f64, break_sym: bool) -> Mat4 {
    // Basis |00>, |01>, |10>, |11>: P swaps |01> <-> |10>, fixes |00>, |11>
    let mut p = [[[0.0; 2]; 4]; 4];
    p[0][0] = if break_sym { [-1.0, 0.0] } else { [1.0, 0.0] };
    p[1][2] = [1.0, 0.0];
    p[2][1] = [1.0, 0.0];
    p[3][3] = [1.0, 0.0];
    let mut r = [[[0.0; 2]; 4]; 4];
    for i in 0..4 {
        for j in 0..4 {
            let id = if i == j { [u, 0.0] } else { [0.0, 0.0] };
            let i_eta_p = c_mul([0.0, eta], p[i][j]);
            r[i][j] = c_add(id, i_eta_p);
        }
    }
    r
}

// Embed 4x4 operator onto slots (slot_a, slot_b) of 3-qubit space (0, 1, 2)
fn embed_8(r4: &Mat4, slot_a: usize, slot_b: usize) -> Mat8 {
    let mut out = [[[0.0; 2]; 8]; 8];
    let slot_c = 3 - slot_a - slot_b;
    for row in 0..8 {
        let b_row = [(row >> 2) & 1, (row >> 1) & 1, row & 1];
        for col in 0..8 {
            let b_col = [(col >> 2) & 1, (col >> 1) & 1, col & 1];
            if b_row[slot_c] != b_col[slot_c] { continue; }
            let ri = (b_row[slot_a] << 1) | b_row[slot_b];
            let ci = (b_col[slot_a] << 1) | b_col[slot_b];
            out[row][col] = r4[ri][ci];
        }
    }
    out
}

fn main() {
    let eta = 1.0_f64;

    // 1. Exact 8x8 Yang-Baxter Equation across 5 spectral parameter pairs (u, v)
    let pairs = [(1.7_f64, 0.4_f64), (-0.8, 2.3), (3.1, 1.2), (0.5, -1.5), (2.0, 2.0)];
    let mut max_ybe_err = 0.0_f64;
    for &(u, v) in &pairs {
        let r12 = embed_8(&r_mat(u - v, eta, false), 0, 1);
        let r13 = embed_8(&r_mat(u, eta, false), 0, 2);
        let r23 = embed_8(&r_mat(v, eta, false), 1, 2);
        let lhs = mul8(&mul8(&r12, &r13), &r23);
        let rhs = mul8(&mul8(&r23, &r13), &r12);
        max_ybe_err = max_ybe_err.max(frob_diff8(&lhs, &rhs));
    }

    // 2. Exact unitarity R(u) R(-u) = -(u^2 + eta^2) I_4 at u = 1.7
    let u0 = 1.7_f64;
    let prod = mul4(&r_mat(u0, eta, false), &r_mat(-u0, eta, false));
    let target = -(u0 * u0 + eta * eta);
    let mut unit_err = 0.0_f64;
    for i in 0..4 {
        for j in 0..4 {
            let exp_v = if i == j { [target, 0.0] } else { [0.0, 0.0] };
            let d = c_sub(prod[i][j], exp_v);
            unit_err = unit_err.max((d[0]*d[0] + d[1]*d[1]).sqrt());
        }
    }

    // 3. Honest Failure Wall: Breaking permutation symmetry (P_{00} = -1) at (u=1.7, v=0.4)
    let r12_b = embed_8(&r_mat(1.7 - 0.4, eta, true), 0, 1);
    let r13_b = embed_8(&r_mat(1.7, eta, true), 0, 2);
    let r23_b = embed_8(&r_mat(0.4, eta, true), 1, 2);
    let lhs_b = mul8(&mul8(&r12_b, &r13_b), &r23_b);
    let rhs_b = mul8(&mul8(&r23_b, &r13_b), &r12_b);
    let wall_ybe_err = frob_diff8(&lhs_b, &rhs_b);

    println!(
        "YANG_BAXTER: max_ybe_err={:.3e} unit_err={:.3e} wall_broken_ybe={:.6}",
        max_ybe_err, unit_err, wall_ybe_err
    );

    assert!(max_ybe_err < 1e-13, "Yang-Baxter equation failed");
    assert!(unit_err < 1e-14, "R-matrix unitarity failed");
    assert!(wall_ybe_err > 5.0, "Broken-symmetry Yang-Baxter wall did not trigger");
    println!("YANG_BAXTER_ORACLE_PASS");
}
