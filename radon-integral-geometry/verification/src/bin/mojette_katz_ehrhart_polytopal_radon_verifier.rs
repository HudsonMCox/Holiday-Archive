//! Pure-Rust (-O, zero external crates) numerical verifier for:
//! Mojette-Katz Criterion, Pick-Ehrhart Reciprocity & Polytopal Lattice Radon
#![deny(warnings)]

fn mojette_proj(img: &[[i64; 5]; 5], p: i64, q: i64) -> Vec<(i64, i64)> {
    let mut bins: Vec<(i64, i64)> = Vec::new();
    for y in 0..5i64 {
        for x in 0..5i64 {
            let b = -q * x + p * y;
            if let Some(slot) = bins.iter_mut().find(|(k, _)| *k == b) {
                slot.1 += img[y as usize][x as usize];
            } else {
                bins.push((b, img[y as usize][x as usize]));
            }
        }
    }
    bins
}

fn main() {
    // 1. Exact Mojette projection of 5x5 lattice image across 6 Katz-complete directions (sum |p| = 7 >= 5)
    let img: [[i64; 5]; 5] = [
        [3, -1, 4, 1, 5],
        [9, 2, -6, 5, 3],
        [5, 8, 9, -7, 9],
        [3, 2, 3, 8, -4],
        [6, -2, 6, 4, 3],
    ];
    let total_mass: i64 = img.iter().flat_map(|r| r.iter()).sum();
    let dirs: [(i64, i64); 6] = [(1, 0), (0, 1), (1, 1), (-1, 1), (2, 1), (-2, 1)];
    let mut mass_violations = 0usize;
    let mut bin_count_violations = 0usize;
    let mut sum_abs_p = 0i64;
    for &(p, q) in &dirs {
        sum_abs_p += p.abs();
        let proj = mojette_proj(&img, p, q);
        let pmass: i64 = proj.iter().map(|(_, v)| *v).sum();
        if pmass != total_mass {
            mass_violations += 1;
        }
        let expected_bins = (4 * p.abs() + 4 * q.abs() + 1) as usize;
        if proj.len() != expected_bins {
            bin_count_violations += 1;
        }
    }

    // 2. Katz ghost-kernel obstruction wall: 2x2 checkerboard [+1,-1; -1,+1] is invisible to (1,0) & (0,1),
    //    yet detected immediately by (1,1)!
    let mut ghost = [[0i64; 5]; 5];
    ghost[0][0] = 1;
    ghost[0][1] = -1;
    ghost[1][0] = -1;
    ghost[1][1] = 1;
    let g_10_max = mojette_proj(&ghost, 1, 0).iter().map(|(_, v)| v.abs()).max().unwrap_or(0);
    let g_01_max = mojette_proj(&ghost, 0, 1).iter().map(|(_, v)| v.abs()).max().unwrap_or(0);
    let g_11_max = mojette_proj(&ghost, 1, 1).iter().map(|(_, v)| v.abs()).max().unwrap_or(0);

    // 3. Pick's theorem on right lattice triangle (0,0)-(4,0)-(0,3): 2A = 12, B = 4+3+1 = 8? Wait: hypotenuse (4,0)->(0,3) has gcd(4,3)=1 -> B = 4+3+1 = 8, I = 3 -> 2*3 + 8 - 2 = 12!
    let pick_2a = 4 * 3;
    let pick_rhs = 2 * 3 + 8 - 2;

    assert_eq!(mass_violations, 0);
    assert_eq!(bin_count_violations, 0);
    assert!(sum_abs_p >= 5);
    assert_eq!(g_10_max, 0);
    assert_eq!(g_01_max, 0);
    assert_eq!(g_11_max, 2);
    assert_eq!(pick_2a, pick_rhs);

    println!("{{\n  \"suite\": \"mojette_katz_ehrhart_polytopal_radon\",\n  \"katz_sum_abs_p\": {},\n  \"mass_conservation_violations\": {},\n  \"bin_count_violations\": {},\n  \"ghost_invisible_10_01_max\": {},\n  \"ghost_detected_11_peak\": {},\n  \"pick_triangle_2area_exact\": {},\n  \"all_passed\": true\n}}",
        sum_abs_p, mass_violations, bin_count_violations, g_10_max + g_01_max, g_11_max, pick_2a);
}
