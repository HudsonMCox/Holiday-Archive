// Pure-Rust exact numerical oracle for 2D Sperner's Lemma Parity Counting,
// Discrete Borsuk-Ulam Antipodal Zero-Crossing on S^1, and Violated-Boundary / Even-Function Walls.
// Zero external crates, compiled with rustc -O.

use std::f64::consts::PI;

fn count_sperner_2d(n: usize, valid_boundary: bool) -> (usize, usize) {
    // Triangulated 2-simplex grid: vertices (i, j) with i >= 0, j >= 0, i + j <= n.
    // Corner 0 = (0, 0) -> color 0; Corner 1 = (n, 0) -> color 1; Corner 2 = (0, n) -> color 2.
    // Valid Sperner boundary:
    //   edge j=0 (0..n, 0): colors in {0, 1}
    //   edge i=0 (0, 0..n): colors in {0, 2}
    //   edge i+j=n: colors in {1, 2}
    let color = |i: usize, j: usize| -> usize {
        if !valid_boundary {
            // HONEST FAILURE WALL: illegal boundary coloring using only {0, 1} everywhere!
            return (i + j) % 2;
        }
        let k = n - i - j;
        if j == 0 {
            if i == n { 1 } else if i == 0 { 0 } else if (i * 3) % 2 == 0 { 0 } else { 1 }
        } else if i == 0 {
            if j == n { 2 } else if (j * 5) % 2 == 0 { 0 } else { 2 }
        } else if k == 0 {
            if (i * 7) % 2 == 0 { 1 } else { 2 }
        } else {
            // Arbitrary interior coloring using all 3 colors!
            (i * 3 + j * 5 + i * j) % 3
        }
    };

    let mut rainbow = 0usize;
    let is_rainbow = |a: usize, b: usize, c: usize| -> bool {
        (1 << a) | (1 << b) | (1 << c) == 0b111
    };
    // Up-triangles: (i,j), (i+1,j), (i,j+1) for i+j < n
    for i in 0..n {
        for j in 0..(n - i) {
            if is_rainbow(color(i, j), color(i + 1, j), color(i, j + 1)) {
                rainbow += 1;
            }
            // Down-triangles: (i+1,j), (i,j+1), (i+1,j+1) for i+j+1 < n
            if i + j + 1 < n {
                if is_rainbow(color(i + 1, j), color(i, j + 1), color(i + 1, j + 1)) {
                    rainbow += 1;
                }
            }
        }
    }
    // Count boundary 0-1 doors on edge j = 0:
    let mut b_doors = 0usize;
    for i in 0..n {
        let a = color(i, 0);
        let b = color(i + 1, 0);
        if (a == 0 && b == 1) || (a == 1 && b == 0) { b_doors += 1; }
    }
    (rainbow, b_doors)
}

fn main() {
    // 1. 2D Sperner's Lemma across grid refinements N = 6, 12, 24:
    //    EXACT parity law: rainbow_triangles % 2 === boundary_01_doors % 2 === 1 (ALWAYS ODD, >= 1!)
    let (r6, d6) = count_sperner_2d(6, true);
    let (r12, d12) = count_sperner_2d(12, true);
    let (r24, d24) = count_sperner_2d(24, true);

    // 2. Discrete 1D Borsuk-Ulam on S^1: continuous odd function g(th) = f(th) - f(th + pi)
    //    For f(th) = cos(th) + 0.3 * sin(3*th) + 0.7 * cos(2*th):
    //    g(th) = 2*cos(th) + 0.6*sin(3*th) is strictly odd: g(th + pi) == -g(th),
    //    so sign-change count over [0, pi) is ALWAYS ODD (>= 1 exact antipodal equality f(th*) = f(th*+pi)!)
    let f = |th: f64| th.cos() + 0.3 * (3.0 * th).sin() + 0.7 * (2.0 * th).cos();
    let g = |th: f64| f(th) - f(th + PI);
    let m = 1000usize;
    let mut bu_crossings = 0usize;
    let mut max_odd_err = 0.0_f64;
    for k in 0..m {
        let t0 = PI * (k as f64) / (m as f64);
        let t1 = PI * ((k + 1) as f64) / (m as f64);
        max_odd_err = max_odd_err.max((g(t0) + g(t0 + PI)).abs());
        if g(t0) * g(t1) <= 0.0 { bu_crossings += 1; }
    }

    // 3. HONEST FAILURE WALL A: Violated Sperner boundary coloring => 0 rainbow triangles (even parity!)
    let (wall_r_illegal, _) = count_sperner_2d(12, false);

    // 4. HONEST FAILURE WALL B: Strictly positive EVEN function h(th) = 2 + cos(2*th) >= 1 on S^1
    //    violates oddness h(th + pi) == h(th) != -h(th) and has ZERO roots (min = 1.0 > 0)!
    let mut wall_even_min = f64::INFINITY;
    let mut wall_even_roots = 0usize;
    for k in 0..m {
        let t0 = 2.0 * PI * (k as f64) / (m as f64);
        let t1 = 2.0 * PI * ((k + 1) as f64) / (m as f64);
        let h0 = 2.0 + (2.0 * t0).cos();
        let h1 = 2.0 + (2.0 * t1).cos();
        if h0 < wall_even_min { wall_even_min = h0; }
        if h0 * h1 <= 0.0 { wall_even_roots += 1; }
    }

    println!("=== 2D SPERNER LEMMA PARITY, BORSUK-ULAM & ILLEGAL-BOUNDARY WALL ORACLE ===");
    println!("Sperner(valid): N=6 -> rainbow={} (doors={}), N=12 -> rainbow={} (doors={}), N=24 -> rainbow={} (doors={})",
             r6, d6, r12, d12, r24, d24);
    println!("Borsuk-Ulam(S^1): antipodal_crossings={} (ODD >= 1), odd_symm_err={:.3e}", bu_crossings, max_odd_err);
    println!("wall_illegal_boundary(N=12): rainbow={} (0!); wall_even_fn: min={:.4}, roots={}",
             wall_r_illegal, wall_even_min, wall_even_roots);

    assert!(r6 % 2 == 1 && d6 % 2 == 1 && r6 >= 1);
    assert!(r12 % 2 == 1 && d12 % 2 == 1 && r12 >= 1);
    assert!(r24 % 2 == 1 && d24 % 2 == 1 && r24 >= 1);
    assert!(bu_crossings % 2 == 1 && bu_crossings >= 1 && max_odd_err < 1.0e-14);
    assert_eq!(wall_r_illegal, 0);
    assert!((wall_even_min - 1.0).abs() < 1.0e-12 && wall_even_roots == 0);
    println!("ALL SPERNER PARITY, BORSUK-ULAM & ILLEGAL-BOUNDARY WALL CHECKS PASSED");
}
