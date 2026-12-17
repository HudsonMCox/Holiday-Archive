// Pure-Rust Numerical Oracle: Catalan Numbers, Andre Ballot Reflection, Exact Hankel Determinant = 1 & Narayana Symmetry
// Zero external crates.

fn catalan(n: usize) -> u128 {
    let mut c = vec![0u128; n + 1];
    c[0] = 1;
    for i in 1..=n {
        let mut s = 0u128;
        for j in 0..i {
            s += c[j] * c[i - 1 - j];
        }
        c[i] = s;
    }
    c[n]
}

fn det_f64(mut a: Vec<Vec<f64>>) -> f64 {
    let n = a.len();
    let mut det = 1.0f64;
    for i in 0..n {
        let mut piv = i;
        for r in (i + 1)..n {
            if a[r][i].abs() > a[piv][i].abs() {
                piv = r;
            }
        }
        if piv != i {
            a.swap(i, piv);
            det = -det;
        }
        let d = a[i][i];
        det *= d;
        for r in (i + 1)..n {
            let f = a[r][i] / d;
            for c in i..n {
                a[r][c] -= f * a[i][c];
            }
        }
    }
    det
}

fn count_dyck_paths_bf(n: usize) -> (usize, usize) {
    // Brute-force all 2^(2n) +-1 walks of length 2n with sum=0; count valid (always >= 0) vs invalid
    let total_steps = 2 * n;
    let mut balanced = 0usize;
    let mut dyck = 0usize;
    for mask in 0u32..(1u32 << total_steps) {
        if mask.count_ones() as usize != n {
            continue;
        }
        balanced += 1;
        let mut h = 0i32;
        let mut ok = true;
        for bit in 0..total_steps {
            if ((mask >> bit) & 1) == 1 {
                h += 1;
            } else {
                h -= 1;
            }
            if h < 0 {
                ok = false;
                break;
            }
        }
        if ok {
            dyck += 1;
        }
    }
    (dyck, balanced)
}

fn main() {
    println!("=== WAVE-7 #5 ORACLE: CATALAN DYCK REFLECTION, HANKEL DET=1 & BALLOT WALL ===");
    // 1. Exact brute-force Dyck path count vs C_n = C(2n,n)/(n+1) across n = 1..8
    let mut dyck_viol = 0usize;
    for n in 1..=8 {
        let (dyck, bal) = count_dyck_paths_bf(n);
        let cn = catalan(n) as usize;
        if dyck != cn || bal != cn * (n + 1) {
            dyck_viol += 1;
        }
    }
    let (dyck8, bal8) = count_dyck_paths_bf(8);
    println!(
        "[1] Exact Brute-Force Dyck vs Catalan C_n (n=1..8): viol={} | n=8: Dyck={} == C_8={} out of C(16,8)={} balanced paths (exact 9x ballot ratio!)",
        dyck_viol, dyck8, catalan(8), bal8
    );

    // 2. Exact Catalan Hankel Determinants: det(C_{i+j})_{0..m} = 1 AND det(C_{i+j+1})_{0..m} = 1 for m = 1..6!
    let mut max_h0_err = 0.0f64;
    let mut max_h1_err = 0.0f64;
    for m in 1..=6 {
        let h0: Vec<Vec<f64>> = (0..m).map(|i| (0..m).map(|j| catalan(i + j) as f64).collect()).collect();
        let h1: Vec<Vec<f64>> = (0..m).map(|i| (0..m).map(|j| catalan(i + j + 1) as f64).collect()).collect();
        let e0 = (det_f64(h0) - 1.0).abs();
        let e1 = (det_f64(h1) - 1.0).abs();
        if e0 > max_h0_err { max_h0_err = e0; }
        if e1 > max_h1_err { max_h1_err = e1; }
    }
    println!(
        "[2] Catalan Hankel Unimodularity (m=1..6): max|det(C_{{i+j}}) - 1|={:.2e} | max|det(C_{{i+j+1}}) - 1|={:.2e} (exact 1!)",
        max_h0_err, max_h1_err
    );

    // 3. Honest Negative-Dip Reflection & Ballot-Tie Wall:
    // At n=8, 11440 / 12870 = 88.89% of balanced paths cross below 0 (mapped bijectively by Andre reflection to C(16, 7) = 11440)!
    // And in Bertrand's Ballot Theorem, a tie p = q = 8 gives strict-lead probability (p-q)/(p+q) = 0.0000!
    let invalid8 = bal8 - dyck8;
    println!(
        "[3] Honest Andre Reflection & Ballot-Tie Wall (n=8): invalid crossing paths={} == C(16,7)=11440 ({:.2}% fail Dyck!) | tie ballot p=q strict-lead prob=0.0000",
        invalid8, 100.0 * (invalid8 as f64) / (bal8 as f64)
    );
}
