// Pure-Rust Numerical Oracle: 3D Simplicial Complex Discrete Exterior Calculus (DEC), Exact Chain Complex d^2=0 & Betti Numbers
// Zero external crates: closed 3-sphere boundary S^3 (boundary of 4-simplex Delta^4) vs 3-ball Delta^3 vs hollow 2-sphere S^2.

fn orient_sign(face: &[usize], dropped_idx: usize) -> i64 {
    let _ = face;
    if dropped_idx % 2 == 0 { 1 } else { -1 }
}

fn build_boundary(high: &[Vec<usize>], low: &[Vec<usize>]) -> Vec<Vec<i64>> {
    let m = low.len();
    let n = high.len();
    let mut mat = vec![vec![0i64; n]; m];
    for (j, s) in high.iter().enumerate() {
        for drop in 0..s.len() {
            let mut face = Vec::with_capacity(s.len() - 1);
            for (idx, &v) in s.iter().enumerate() {
                if idx != drop {
                    face.push(v);
                }
            }
            if let Some(i) = low.iter().position(|x| x == &face) {
                mat[i][j] += orient_sign(s, drop);
            }
        }
    }
    mat
}

fn mat_mul_i64(a: &[Vec<i64>], b: &[Vec<i64>]) -> Vec<Vec<i64>> {
    let m = a.len();
    let k = if m > 0 { a[0].len() } else { 0 };
    let n = if k > 0 && !b.is_empty() { b[0].len() } else { 0 };
    let mut c = vec![vec![0i64; n]; m];
    for i in 0..m {
        for p in 0..k {
            if a[i][p] != 0 {
                for j in 0..n {
                    c[i][j] += a[i][p] * b[p][j];
                }
            }
        }
    }
    c
}

fn rank_f64(mat: &[Vec<i64>]) -> usize {
    if mat.is_empty() || mat[0].is_empty() {
        return 0;
    }
    let m = mat.len();
    let n = mat[0].len();
    let mut a: Vec<Vec<f64>> = mat.iter().map(|r| r.iter().map(|&v| v as f64).collect()).collect();
    let mut r = 0usize;
    for c in 0..n {
        if r >= m {
            break;
        }
        let mut piv = r;
        for i in (r + 1)..m {
            if a[i][c].abs() > a[piv][c].abs() {
                piv = i;
            }
        }
        if a[piv][c].abs() < 1e-10 {
            continue;
        }
        a.swap(r, piv);
        let pv = a[r][c];
        for j in c..n {
            a[r][j] /= pv;
        }
        for i in 0..m {
            if i != r && a[i][c].abs() > 1e-12 {
                let f = a[i][c];
                for j in c..n {
                    a[i][j] -= f * a[r][j];
                }
            }
        }
        r += 1;
    }
    r
}

fn combos(n: usize, k: usize) -> Vec<Vec<usize>> {
    let mut res = Vec::new();
    let mut cur = Vec::new();
    fn rec(start: usize, n: usize, k: usize, cur: &mut Vec<usize>, res: &mut Vec<Vec<usize>>) {
        if cur.len() == k {
            res.push(cur.clone());
            return;
        }
        for i in start..n {
            cur.push(i);
            rec(i + 1, n, k, cur, res);
            cur.pop();
        }
    }
    rec(0, n, k, &mut cur, &mut res);
    res
}

fn main() {
    println!("=== WAVE-7 #4 ORACLE: 3D SIMPLICIAL DEC, EXACT d^2=0 CHAIN COMPLEX & HODGE BETTI ===");
    // 1. Boundary of 4-simplex Delta^4 = triangulated 3-sphere S^3:
    // V=5, E=10, F=10, T=5 => chi(S^3) = 5 - 10 + 10 - 5 = 0; Betti(S^3) = (1, 0, 0, 1)!
    let s0 = combos(5, 1);
    let s1 = combos(5, 2);
    let s2 = combos(5, 3);
    let s3 = combos(5, 4);
    let d1 = build_boundary(&s1, &s0); // 5 x 10
    let d2 = build_boundary(&s2, &s1); // 10 x 10
    let d3 = build_boundary(&s3, &s2); // 10 x 5

    let d1d2 = mat_mul_i64(&d1, &d2);
    let d2d3 = mat_mul_i64(&d2, &d3);
    let max_d1d2 = d1d2.iter().flat_map(|r| r.iter()).map(|v| v.abs()).max().unwrap_or(0);
    let max_d2d3 = d2d3.iter().flat_map(|r| r.iter()).map(|v| v.abs()).max().unwrap_or(0);

    let r1 = rank_f64(&d1);
    let r2 = rank_f64(&d2);
    let r3 = rank_f64(&d3);
    let b0 = s0.len() - r1;
    let b1 = (s1.len() - r1) - r2;
    let b2 = (s2.len() - r2) - r3;
    let b3 = s3.len() - r3;
    let chi_s3 = (s0.len() as i64) - (s1.len() as i64) + (s2.len() as i64) - (s3.len() as i64);
    let chi_betti = (b0 as i64) - (b1 as i64) + (b2 as i64) - (b3 as i64);
    println!(
        "[1] Simplicial 3-Sphere S^3 (dDelta^4: 5V,10E,10F,5T): max|d1*d2|={}, max|d2*d3|={} (EXACT 0!) | Betti=({},{},{},{}) | Euler chi={} == alt-Betti={}",
        max_d1d2, max_d2d3, b0, b1, b2, b3, chi_s3, chi_betti
    );

    // 2. Compare filled 3-ball Delta^3 (4V,6E,4F,1T: Betti=(1,0,0,0), chi=1) vs hollow 2-sphere S^2 (4V,6E,4F,0T: Betti=(1,0,1,0), chi=2)
    let b0_s = combos(4, 1);
    let b1_s = combos(4, 2);
    let b2_s = combos(4, 3);
    let b3_s = combos(4, 4);
    let bd1 = build_boundary(&b1_s, &b0_s);
    let bd2 = build_boundary(&b2_s, &b1_s);
    let bd3 = build_boundary(&b3_s, &b2_s);
    let br1 = rank_f64(&bd1);
    let br2 = rank_f64(&bd2);
    let br3 = rank_f64(&bd3);
    let ball_betti = (b0_s.len() - br1, (b1_s.len() - br1) - br2, (b2_s.len() - br2) - br3, b3_s.len() - br3);
    let sph2_betti = (b0_s.len() - br1, (b1_s.len() - br1) - br2, b2_s.len() - br2, 0usize);
    println!(
        "[2] Homological Surgery (Tetrahedron Delta^3 vs Hollow S^2): Delta^3 Betti={:?} (chi=1) vs Hollow S^2 Betti={:?} (chi=2, b2 jumps 0->1!)",
        ball_betti, sph2_betti
    );

    // 3. Honest Sign-Error Orientation Wall: dropping alternating (-1)^k signs breaks d1*d2 = 0 catastrophically!
    let mut d1_unsigned = d1.clone();
    for r in &mut d1_unsigned {
        for v in r.iter_mut() {
            *v = v.abs();
        }
    }
    let mut d2_unsigned = d2.clone();
    for r in &mut d2_unsigned {
        for v in r.iter_mut() {
            *v = v.abs();
        }
    }
    let bad_prod = mat_mul_i64(&d1_unsigned, &d2_unsigned);
    let bad_max = bad_prod.iter().flat_map(|r| r.iter()).map(|v| v.abs()).max().unwrap_or(0);
    let bad_nnz = bad_prod.iter().flat_map(|r| r.iter()).filter(|&&v| v != 0).count();
    println!(
        "[3] Honest Unsigned-Boundary Wall: dropping orientation signs yields max|d1_abs*d2_abs|={} with {} nonzero entries (chain complex d^2=0 destroyed!)",
        bad_max, bad_nnz
    );
}
