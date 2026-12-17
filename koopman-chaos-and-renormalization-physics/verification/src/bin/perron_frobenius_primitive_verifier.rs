// Pure-Rust exact numerical oracle for Wave-20 Batch 1 Suite 2:
// Perron-Frobenius Primitive Mixing, Wielandt Exponent & Imprimitive Period-2 Oscillation Wall
// Zero external crates; deterministic IEEE-754 f64 arithmetic.

fn matmul3(a: [[f64; 3]; 3], b: [[f64; 3]; 3]) -> [[f64; 3]; 3] {
    let mut c = [[0.0_f64; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            for k in 0..3 { c[i][j] += a[i][k] * b[k][j]; }
        }
    }
    c
}

fn matvec3(a: [[f64; 3]; 3], v: [f64; 3]) -> [f64; 3] {
    [
        a[0][0] * v[0] + a[0][1] * v[1] + a[0][2] * v[2],
        a[1][0] * v[0] + a[1][1] * v[1] + a[1][2] * v[2],
        a[2][0] * v[0] + a[2][1] * v[1] + a[2][2] * v[2],
    ]
}

fn main() {
    // 1. Primitive 3x3 column-stochastic Markov transition matrix P (0 entries in P, strictly > 0 by P^2!):
    // P = [[0.5, 0.5, 0.0], [0.5, 0.0, 0.5], [0.0, 0.5, 0.5]] (symmetric doubly stochastic!)
    // Exact stationary distribution pi = [1/3, 1/3, 1/3], eigenvalues {1, 1/2, -1/2} -> SLEM = 1/2!
    let p = [
        [0.5_f64, 0.5, 0.0],
        [0.5, 0.0, 0.5],
        [0.0, 0.5, 0.5],
    ];
    let p2 = matmul3(p, p);
    let mut min_p2 = f64::INFINITY;
    for i in 0..3 {
        for j in 0..3 {
            if p2[i][j] < min_p2 { min_p2 = p2[i][j]; }
        }
    }
    // Iterate v_{k+1} = P v_k from v_0 = [1, 0, 0] for 40 steps -> decays as (1/2)^k!
    let mut v = [1.0_f64, 0.0, 0.0];
    let pi = [1.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0];
    for _ in 0..40 {
        v = matvec3(p, v);
    }
    let mix_err_40 = ((v[0] - pi[0]).abs() + (v[1] - pi[1]).abs() + (v[2] - pi[2]).abs()) * 0.5;
    let exact_bound_40 = 0.5_f64.powi(40); // 9.095e-13

    // 2. Wielandt matrix W_3 (primitive exponent = (n-1)^2 + 1 = 5 for n = 3!):
    // W = [[0, 1, 0], [0, 0, 1], [1, 1, 0]] -> W^4 still has a zero, W^5 is STRICTLY positive!
    let w = [
        [0.0_f64, 1.0, 0.0],
        [0.0, 0.0, 1.0],
        [1.0, 1.0, 0.0],
    ];
    let w2 = matmul3(w, w);
    let w4 = matmul3(w2, w2);
    let w5 = matmul3(w4, w);
    let mut zeros_w4 = 0_usize;
    let mut min_w5 = f64::INFINITY;
    for i in 0..3 {
        for j in 0..3 {
            if w4[i][j] == 0.0 { zeros_w4 += 1; }
            if w5[i][j] < min_w5 { min_w5 = w5[i][j]; }
        }
    }

    // 3. Honest Failure Wall: Imprimitive 3-cycle permutation matrix C_3 (irreducible, NOT primitive!)
    // C_3 = [[0, 0, 1], [1, 0, 0], [0, 1, 0]] has eigenvalues {1, e^{2pi i/3}, e^{-2pi i/3}} (ALL |lambda| = 1!).
    // Iterating from [1, 0, 0] NEVER mixes to [1/3, 1/3, 1/3]: TV distance stays stuck at 2/3 FOREVER!
    let c3 = [
        [0.0_f64, 0.0, 1.0],
        [1.0, 0.0, 0.0],
        [0.0, 1.0, 0.0],
    ];
    let mut vc = [1.0_f64, 0.0, 0.0];
    for _ in 0..40 {
        vc = matvec3(c3, vc);
    }
    let wall_tv_40 = ((vc[0] - pi[0]).abs() + (vc[1] - pi[1]).abs() + (vc[2] - pi[2]).abs()) * 0.5; // exact 2/3!
    let wall_ratio = wall_tv_40 / mix_err_40; // > 1e11x worse!

    println!("min_p2_entry      = {:.12}", min_p2);
    println!("mix_err_40        = {:.6e} (bound = {:.6e})", mix_err_40, exact_bound_40);
    println!("wielandt_zeros_w4 = {}", zeros_w4);
    println!("wielandt_min_w5   = {:.12}", min_w5);
    println!("wall_c3_tv_40     = {:.12}", wall_tv_40);
    println!("wall_tv_ratio     = {:.6e}", wall_ratio);

    assert!((min_p2 - 0.25).abs() < 1e-15, "P^2 positivity failed");
    assert!(mix_err_40 < 1e-12, "Primitive mixing failed");
    assert_eq!(zeros_w4, 1, "Wielandt W^4 must still have 1 zero entry");
    assert!(min_w5 >= 1.0, "Wielandt W^5 must be strictly positive");
    assert!((wall_tv_40 - 2.0 / 3.0).abs() < 1e-14, "Wall: C_3 TV must stay 2/3 forever");
    assert!(wall_ratio > 1e11, "Wall: imprimitive TV exceeds primitive by >1e11x");
    println!("PASS: perron_frobenius_primitive_oracle");
}
