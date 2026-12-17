// Galois Fundamental Theorem: Subgroup-Subfield Lattice of Q(cbrt(2), omega)/Q (Gal = S_3)
// and Non-Normal Subfield Boundary Q(cbrt(2))/Q (|Aut| = 1 < [K:Q] = 3).

fn perm_mul(a: [usize; 3], b: [usize; 3]) -> [usize; 3] {
    [a[b[0]], a[b[1]], a[b[2]]]
}

fn perm_inv(a: [usize; 3]) -> [usize; 3] {
    let mut r = [0usize; 3];
    for i in 0..3 {
        r[a[i]] = i;
    }
    r
}

fn main() {
    // S_3 acting on roots {r0 = cbrt(2), r1 = omega*cbrt(2), r2 = omega^2*cbrt(2)}
    let s3: [[usize; 3]; 6] = [
        [0, 1, 2], // e
        [1, 2, 0], // (0 1 2)
        [2, 0, 1], // (0 2 1)
        [0, 2, 1], // (1 2) fixes r0 = cbrt(2)
        [2, 1, 0], // (0 2) fixes r1
        [1, 0, 2], // (0 1) fixes r2
    ];

    // Enumerate all subgroups of S_3 by subset closure (2^6 = 64 subsets)
    let mut subgroups: Vec<Vec<usize>> = Vec::new();
    let mut normal_count = 0usize;
    let mut order2_non_normal = 0usize;
    for mask in 1usize..(1usize << 6) {
        if (mask & 1) == 0 {
            continue;
        }
        let elems: Vec<usize> = (0..6).filter(|&i| (mask >> i) & 1 == 1).collect();
        let mut closed = true;
        for &a in &elems {
            for &b in &elems {
                let p = perm_mul(s3[a], s3[b]);
                let idx = s3.iter().position(|&x| x == p).unwrap();
                if (mask >> idx) & 1 == 0 {
                    closed = false;
                    break;
                }
            }
            if !closed {
                break;
            }
        }
        if closed {
            // Check normality: g H g^{-1} = H for all g in S_3
            let mut is_normal = true;
            for g in 0..6 {
                let gi = perm_inv(s3[g]);
                for &h in &elems {
                    let c = perm_mul(perm_mul(s3[g], s3[h]), gi);
                    let idx = s3.iter().position(|&x| x == c).unwrap();
                    if (mask >> idx) & 1 == 0 {
                        is_normal = false;
                        break;
                    }
                }
                if !is_normal {
                    break;
                }
            }
            if is_normal {
                normal_count += 1;
            } else if elems.len() == 2 {
                order2_non_normal += 1;
            }
            subgroups.push(elems);
        }
    }
    assert_eq!(subgroups.len(), 6); // {e}, A_3, 3 order-2 subgroups, S_3
    assert_eq!(normal_count, 3);    // {e}, A_3, S_3
    assert_eq!(order2_non_normal, 3);

    // Numerical verification of roots of x^3 - 2 = 0 and Galois action on discriminant
    let c2 = 2.0_f64.cbrt();
    let wr = -0.5_f64;
    let wi = (3.0_f64).sqrt() / 2.0;
    let roots = [
        (c2, 0.0_f64),
        (c2 * wr, c2 * wi),
        (c2 * wr, -c2 * wi),
    ];
    let c_mul = |a: (f64, f64), b: (f64, f64)| (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0);
    let mut max_root_err = 0.0_f64;
    for &z in &roots {
        let z3 = c_mul(c_mul(z, z), z);
        let err = ((z3.0 - 2.0).powi(2) + z3.1.powi(2)).sqrt();
        if err > max_root_err {
            max_root_err = err;
        }
    }
    assert!(max_root_err < 1e-14);

    // Discriminant Delta = prod_{i<j} (r_i - r_j)^2 = -108 (so sqrt(Delta) = 6*sqrt(-3) fixed by A_3)
    let c_sub = |a: (f64, f64), b: (f64, f64)| (a.0 - b.0, a.1 - b.1);
    let d01 = c_sub(roots[0], roots[1]);
    let d02 = c_sub(roots[0], roots[2]);
    let d12 = c_sub(roots[1], roots[2]);
    let sqrt_disc = c_mul(c_mul(d01, d02), d12);
    let disc = c_mul(sqrt_disc, sqrt_disc);
    let disc_err = ((disc.0 - (-108.0)).powi(2) + disc.1.powi(2)).sqrt();
    assert!(disc_err < 1e-12);

    // Non-normal boundary: Q(cbrt(2)) subset R has only 1 real root of x^3 - 2 = 0,
    // so |Aut(Q(cbrt(2))/Q)| = 1 < [Q(cbrt(2)):Q] = 3.
    let real_roots_count = roots.iter().filter(|z| z.1.abs() < 1e-12).count();
    assert_eq!(real_roots_count, 1);

    println!(
        "GALOIS_CORRESP_PASS subgroups={} normal={} non_normal_ord2={} root_err={:.3e} disc_err={:.3e} real_aut={}",
        subgroups.len(), normal_count, order2_non_normal, max_root_err, disc_err, real_roots_count
    );
}
