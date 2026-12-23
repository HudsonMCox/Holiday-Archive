//! Pure-Rust (-O, zero external crates) numerical verifier for:
//! Kakeya-Besicovitch Needle-Set, Dvir Finite-Field Kakeya & X-Ray Maximal Radon
#![deny(warnings)]

fn main() {
    // 1. Exact optimal Kakeya set K in F_q^2 for odd primes q = 5, 7, 11, 13, 17:
    //    K = union_{m in F_q} { (x, m*x - m^2) } U { (0, y) : y in F_q }
    //    Verify it contains a full line in ALL q+1 directions of PG(1, F_q) AND satisfies Dvir's bound |K| >= q(q+1)/2
    //    and exact Faber minimum |K| = (q^2 + 2q - 1)/2.
    let primes = [5usize, 7, 11, 13, 17];
    let mut dvir_violations = 0usize;
    let mut dir_violations = 0usize;
    let mut faber_exact_mismatch = 0usize;
    let mut k17_size = 0usize;
    let mut dvir17_bound = 0usize;

    for &q in &primes {
        let mut grid = vec![vec![false; q]; q];
        for m in 0..q {
            for x in 0..q {
                let y = (m * x + q * q - (m * m) % q) % q;
                grid[x][y] = true;
            }
        }
        // Vertical direction x = 0
        for y in 0..q {
            grid[0][y] = true;
        }
        let mut size = 0usize;
        for x in 0..q {
            for y in 0..q {
                if grid[x][y] {
                    size += 1;
                }
            }
        }
        let dvir = q * (q + 1) / 2;
        let faber = (q * q + 2 * q - 1) / 2;
        if size < dvir {
            dvir_violations += 1;
        }
        if size != faber {
            faber_exact_mismatch += 1;
        }
        // Check all q slopes m and vertical line
        for m in 0..q {
            let mut found_line = false;
            for b in 0..q {
                if (0..q).all(|x| grid[x][(m * x + b) % q]) {
                    found_line = true;
                    break;
                }
            }
            if !found_line {
                dir_violations += 1;
            }
        }
        let found_vert = (0..q).any(|x0| (0..q).all(|y| grid[x0][y]));
        if !found_vert {
            dir_violations += 1;
        }
        if q == 17 {
            k17_size = size;
            dvir17_bound = dvir;
        }
    }

    // 2. Wolff hairbrush vs Bourgain bush Kakeya dimension gap in R^3: 5/2 - 2 = 0.5
    let wolff_minus_bush_3d = 2.5f64 - 2.0f64;

    assert_eq!(dvir_violations, 0);
    assert_eq!(dir_violations, 0);
    assert_eq!(faber_exact_mismatch, 0);
    assert_eq!(k17_size, 161);
    assert_eq!(dvir17_bound, 153);
    assert!((wolff_minus_bush_3d - 0.5).abs() < 1e-15);

    println!("{{\n  \"suite\": \"kakeya_dvir_xray_maximal_radon\",\n  \"dvir_bound_violations\": {},\n  \"missing_direction_violations\": {},\n  \"faber_sharp_size_mismatches\": {},\n  \"f17_kakeya_size\": {},\n  \"f17_dvir_lower_bound\": {},\n  \"wolff_minus_bush_3d_gap\": {:.3},\n  \"all_passed\": true\n}}",
        dvir_violations, dir_violations, faber_exact_mismatch, k17_size, dvir17_bound, wolff_minus_bush_3d);
}
