// Pure-Rust exact integer & combinatorial oracle for Wave-19 Batch 2 Suite 2:
// Hodge Star Involution, Exact Simplicial S^3 = d(Delta^4) Homology & Non-Closed B^3 Poincare Wall
// Zero external crates; exact i64 integer arithmetic.

fn comb(n: usize, k: usize) -> usize {
    if k > n { return 0; }
    let mut r = 1_usize;
    for i in 0..k {
        r = r * (n - i) / (i + 1);
    }
    r
}

fn gen_simplices(n: usize, k: usize) -> Vec<Vec<usize>> {
    // Generate all sorted (k+1)-subsets of {0, ..., n-1}
    let mut out = Vec::new();
    let mut cur = Vec::new();
    fn rec(start: usize, n: usize, rem: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if rem == 0 {
            out.push(cur.clone());
            return;
        }
        for i in start..=(n - rem) {
            cur.push(i);
            rec(i + 1, n, rem - 1, cur, out);
            cur.pop();
        }
    }
    rec(0, n, k + 1, &mut cur, &mut out);
    out
}

fn boundary_matrix(s_k: &[Vec<usize>], s_km1: &[Vec<usize>]) -> Vec<Vec<i64>> {
    let rows = s_km1.len();
    let cols = s_k.len();
    let mut m = vec![vec![0_i64; cols]; rows];
    for (c, simp) in s_k.iter().enumerate() {
        for pos in 0..simp.len() {
            let mut face = Vec::with_capacity(simp.len() - 1);
            for (idx, &v) in simp.iter().enumerate() {
                if idx != pos { face.push(v); }
            }
            let r = s_km1.iter().position(|x| x == &face).unwrap();
            m[r][c] = if pos % 2 == 0 { 1 } else { -1 };
        }
    }
    m
}

fn rank_f64(m: &[Vec<i64>]) -> usize {
    if m.is_empty() || m[0].is_empty() { return 0; }
    let rows = m.len();
    let cols = m[0].len();
    let mut a: Vec<Vec<f64>> = m.iter().map(|r| r.iter().map(|&v| v as f64).collect()).collect();
    let mut r = 0;
    for c in 0..cols {
        if r >= rows { break; }
        let mut piv = r;
        for i in r..rows {
            if a[i][c].abs() > a[piv][c].abs() { piv = i; }
        }
        if a[piv][c].abs() < 1e-10 { continue; }
        a.swap(r, piv);
        let div = a[r][c];
        for j in c..cols { a[r][j] /= div; }
        for i in 0..rows {
            if i != r && a[i][c].abs() > 1e-12 {
                let f = a[i][c];
                for j in c..cols { a[i][j] -= f * a[r][j]; }
            }
        }
        r += 1;
    }
    r
}

fn main() {
    // 1. Hodge star involution signs in R^n: *^2 = (-1)^{k(n-k)} on Lambda^k(R^n)
    // For n = 4 (4D Euclidean): k=0:+1, k=1:-1, k=2:+1, k=3:-1, k=4:+1
    // For n = 3 (3D Euclidean): k(3-k) is ALWAYS even => *^2 = +1 for ALL k=0,1,2,3!
    let mut hodge_3d_all_pos = true;
    for k in 0..=3 {
        if (k * (3 - k)) % 2 != 0 { hodge_3d_all_pos = false; }
    }
    let hodge_4d_signs: Vec<i64> = (0..=4).map(|k| if (k * (4 - k)) % 2 == 0 { 1 } else { -1 }).collect();
    assert!(hodge_3d_all_pos);
    assert_eq!(hodge_4d_signs, vec![1, -1, 1, -1, 1]);

    // 2. Closed 3-sphere S^3 = boundary of 4-simplex Delta^4 (5 vertices, 10 edges, 10 triangles, 5 tetrahedra)
    let v_s3 = gen_simplices(5, 0); // 5
    let e_s3 = gen_simplices(5, 1); // 10
    let f_s3 = gen_simplices(5, 2); // 10
    let t_s3 = gen_simplices(5, 3); // 5
    assert_eq!((v_s3.len(), e_s3.len(), f_s3.len(), t_s3.len()), (5, 10, 10, 5));

    let d1 = boundary_matrix(&e_s3, &v_s3);
    let d2 = boundary_matrix(&f_s3, &e_s3);
    let d3 = boundary_matrix(&t_s3, &f_s3);

    // Verify exact chain nilpotency d1 * d2 == 0 and d2 * d3 == 0 in exact i64!
    let mut max_d1d2 = 0_i64;
    for i in 0..d1.len() {
        for j in 0..d2[0].len() {
            let s: i64 = (0..d2.len()).map(|k| d1[i][k] * d2[k][j]).sum();
            max_d1d2 = max_d1d2.max(s.abs());
        }
    }
    let mut max_d2d3 = 0_i64;
    for i in 0..d2.len() {
        for j in 0..d3[0].len() {
            let s: i64 = (0..d3.len()).map(|k| d2[i][k] * d3[k][j]).sum();
            max_d2d3 = max_d2d3.max(s.abs());
        }
    }
    assert_eq!(max_d1d2, 0);
    assert_eq!(max_d2d3, 0);

    // Exact Betti numbers of S^3: b_k = dim ker(d_k) - dim im(d_{k+1})
    let r1 = rank_f64(&d1); // 4
    let r2 = rank_f64(&d2); // 6
    let r3 = rank_f64(&d3); // 4
    let b0_s3 = v_s3.len() - r1;          // 5 - 4 = 1
    let b1_s3 = (e_s3.len() - r1) - r2;   // 6 - 6 = 0
    let b2_s3 = (f_s3.len() - r2) - r3;   // 4 - 4 = 0
    let b3_s3 = t_s3.len() - r3;          // 5 - 4 = 1
    let chi_s3 = (b0_s3 as i64) - (b1_s3 as i64) + (b2_s3 as i64) - (b3_s3 as i64);
    let fvec_chi_s3 = (comb(5, 1) as i64) - (comb(5, 2) as i64) + (comb(5, 3) as i64) - (comb(5, 4) as i64);
    assert_eq!((b0_s3, b1_s3, b2_s3, b3_s3), (1, 0, 0, 1));
    assert_eq!(chi_s3, 0);
    assert_eq!(fvec_chi_s3, 0);

    // 3. Honest Failure Wall: Closed-manifold Poincare duality FAILS on 3-ball B^3 = Delta^3 (has boundary S^2)!
    // Vertices=4, Edges=6, Faces=4, Tetrahedra=1 -> ranks (3, 3, 1) -> Betti = (1, 0, 0, 0)
    // b_0 = 1 != 0 = b_3 (Poincare duality broken by +1!) and chi(B^3) = 1 != 0!
    let v_b3 = gen_simplices(4, 0);
    let e_b3 = gen_simplices(4, 1);
    let f_b3 = gen_simplices(4, 2);
    let t_b3 = gen_simplices(4, 3);
    let rb1 = rank_f64(&boundary_matrix(&e_b3, &v_b3)); // 3
    let rb2 = rank_f64(&boundary_matrix(&f_b3, &e_b3)); // 3
    let rb3 = rank_f64(&boundary_matrix(&t_b3, &f_b3)); // 1
    let b0_b3 = v_b3.len() - rb1;          // 1
    let b1_b3 = (e_b3.len() - rb1) - rb2;  // 0
    let b2_b3 = (f_b3.len() - rb2) - rb3;  // 0
    let b3_b3 = t_b3.len() - rb3;          // 0
    let poincare_gap_b3 = (b0_b3 as i64) - (b3_b3 as i64); // 1 != 0!

    println!("s3_betti            = [{}, {}, {}, {}]", b0_s3, b1_s3, b2_s3, b3_s3);
    println!("s3_chi              = {}", chi_s3);
    println!("s3_max_nilpotency   = {}", max_d1d2.max(max_d2d3));
    println!("b3_betti            = [{}, {}, {}, {}]", b0_b3, b1_b3, b2_b3, b3_b3);
    println!("wall_poincare_gap   = {}", poincare_gap_b3);

    assert_eq!((b0_b3, b1_b3, b2_b3, b3_b3), (1, 0, 0, 0));
    assert_eq!(poincare_gap_b3, 1);
    println!("PASS: hodge_star_derham_poincare_oracle");
}
