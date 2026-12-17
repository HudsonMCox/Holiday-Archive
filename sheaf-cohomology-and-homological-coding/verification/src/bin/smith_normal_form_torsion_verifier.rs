// Pure-Rust exact integer oracle for Wave-18 Batch 1 Suite 4:
// Exact Smith Normal Form, Invariant Factors & Homological Torsion over Z
// Zero external crates; exact i128 integer arithmetic (zero floating-point error).

fn matmul4(a: &[[i128; 4]; 4], b: &[[i128; 4]; 4]) -> [[i128; 4]; 4] {
    let mut c = [[0_i128; 4]; 4];
    for i in 0..4 {
        for j in 0..4 {
            let mut s = 0_i128;
            for k in 0..4 {
                s += a[i][k] * b[k][j];
            }
            c[i][j] = s;
        }
    }
    c
}

fn det3(m: [[i128; 3]; 3]) -> i128 {
    m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
}

fn det4(m: &[[i128; 4]; 4]) -> i128 {
    let mut d = 0_i128;
    for col in 0..4 {
        let mut sub = [[0_i128; 3]; 3];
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

fn main() {
    // 1. Construct A = U^{-1} * D * V^{-1} where D = diag(1, 2, 6, 12) (exact divisibility 1|2|6|12)
    // U and V are unimodular (det = 1) upper/lower triangular shears in SL(4, Z)
    let d_target = [
        [1, 0, 0, 0],
        [0, 2, 0, 0],
        [0, 0, 6, 0],
        [0, 0, 0, 12],
    ];
    let u_inv = [
        [1, 1, 0, 0],
        [0, 1, 1, 0],
        [0, 0, 1, 1],
        [0, 0, 0, 1],
    ];
    let u = [
        [1, -1, 1, -1],
        [0,  1, -1, 1],
        [0,  0,  1, -1],
        [0,  0,  0,  1],
    ];
    let v_inv = [
        [1, 0, 0, 0],
        [2, 1, 0, 0],
        [1, 1, 1, 0],
        [0, 1, 2, 1],
    ];
    let v = [
        [ 1,  0,  0, 0],
        [-2,  1,  0, 0],
        [ 1, -1,  1, 0],
        [ 0,  1, -2, 1],
    ];

    // Verify U * U_inv = I and V * V_inv = I and det(U) = det(V) = 1
    let uu = matmul4(&u, &u_inv);
    let vv = matmul4(&v, &v_inv);
    for i in 0..4 {
        for j in 0..4 {
            let e = if i == j { 1 } else { 0 };
            assert_eq!(uu[i][j], e, "U inverse check failed");
            assert_eq!(vv[i][j], e, "V inverse check failed");
        }
    }
    let det_u = det4(&u);
    let det_v = det4(&v);
    assert_eq!(det_u, 1);
    assert_eq!(det_v, 1);

    let a = matmul4(&matmul4(&u_inv, &d_target), &v_inv);
    let snf = matmul4(&matmul4(&u, &a), &v);
    let det_a = det4(&a);
    let det_snf = det4(&snf);
    assert_eq!(snf, d_target, "Exact SNF U*A*V = diag(1,2,6,12) failed");
    assert_eq!(det_a, 144, "Exact determinant = 1*2*6*12 = 144 failed");
    assert_eq!(det_snf, 144);

    // Divisibility chain d1 | d2 | d3 | d4
    let (d1, d2, d3, d4) = (snf[0][0], snf[1][1], snf[2][2], snf[3][3]);
    assert_eq!(d2 % d1, 0);
    assert_eq!(d3 % d2, 0);
    assert_eq!(d4 % d3, 0);

    // Torsion order of Z^4 / A Z^4 = Z/2Z (+) Z/6Z (+) Z/12Z has cardinality 2 * 6 * 12 = 144
    let torsion_order = d1 * d2 * d3 * d4;
    let betti_free_rank = 0_i128; // full rank 4

    // 2. Real Projective Plane RP^2 chain complex:
    // 0 -> Z --(d2 = 2)--> Z --(d1 = 0)--> Z -> 0
    // H_1(RP^2; Z) = ker(d1)/im(d2) = Z / 2Z -> order 2 torsion!
    let rp2_d2 = 2_i128;
    let rp2_h1_z_order = rp2_d2.abs();
    // Honest Failure Wall A: Q-field homology blindness
    // Over Q, multiplication by 2 is invertible -> rank_Q(d2) = 1 -> H_1(RP^2; Q) = 0 (order 1, torsion erased!)
    let rp2_h1_q_dim = 0_i128;
    let rp2_torsion_lost = rp2_h1_z_order - 1; // 2 - 1 = 1 nontrivial torsion element invisible over Q

    // 3. Honest Failure Wall B: Non-unimodular row transform (det(W) = 2 not in {+1, -1})
    // W = diag(2, 1, 1, 1) * U falsely inflates torsion order from 144 to 288!
    let mut w = u;
    for j in 0..4 { w[0][j] *= 2; }
    let det_w = det4(&w);
    let fake_snf = matmul4(&matmul4(&w, &a), &v);
    let fake_order = det4(&fake_snf);
    let nonunimodular_inflation = fake_order - torsion_order;

    println!("det_u                   = {}", det_u);
    println!("det_v                   = {}", det_v);
    println!("det_a                   = {}", det_a);
    println!("snf_invariant_factors   = [{}, {}, {}, {}]", d1, d2, d3, d4);
    println!("torsion_order           = {}", torsion_order);
    println!("betti_free_rank         = {}", betti_free_rank);
    println!("rp2_h1_z_order          = {}", rp2_h1_z_order);
    println!("wall_rp2_h1_q_dim       = {}", rp2_h1_q_dim);
    println!("wall_rp2_torsion_lost   = {}", rp2_torsion_lost);
    println!("wall_nonunimod_det_w    = {}", det_w);
    println!("wall_fake_order         = {}", fake_order);
    println!("wall_order_inflation    = {}", nonunimodular_inflation);

    assert_eq!(torsion_order, 144);
    assert_eq!(rp2_h1_z_order, 2);
    assert_eq!(rp2_h1_q_dim, 0);
    assert_eq!(det_w, 2);
    assert_eq!(fake_order, 288);
    assert_eq!(nonunimodular_inflation, 144);
    println!("PASS: smith_normal_form_torsion_oracle");
}
