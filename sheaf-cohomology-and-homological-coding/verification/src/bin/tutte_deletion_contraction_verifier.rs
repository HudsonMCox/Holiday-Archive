// Pure-Rust exact integer oracle for Tutte Polynomial Deletion-Contraction,
// Graph Matroid Specializations (Cayley Trees, Acyclic Orientations, Chromatic Poly),
// and Bridge-Recursion / Non-Self-Dual Failure Wall.
// Zero external crates, compiled with rustc -O.

// Exact Tutte polynomial evaluation T_G(x, y) via recursive deletion-contraction on multigraphs
fn count_components(n: usize, edges: &[(usize, usize)]) -> usize {
    let mut parent: Vec<usize> = (0..n).collect();
    fn find(p: &mut [usize], mut a: usize) -> usize {
        while p[a] != a { p[a] = p[p[a]]; a = p[a]; }
        a
    }
    for &(u, v) in edges {
        let ru = find(&mut parent, u);
        let rv = find(&mut parent, v);
        if ru != rv { parent[ru] = rv; }
    }
    let mut roots = Vec::new();
    for i in 0..n {
        let r = find(&mut parent, i);
        if !roots.contains(&r) { roots.push(r); }
    }
    roots.len()
}

fn tutte(n: usize, edges: &[(usize, usize)], x: i64, y: i64) -> i64 {
    if edges.is_empty() { return 1; }
    let e = edges[0];
    let rest: Vec<(usize, usize)> = edges[1..].to_vec();
    // Loop check
    if e.0 == e.1 {
        return y * tutte(n, &rest, x, y);
    }
    // Bridge check: removing e increases connected components
    let c_full = count_components(n, edges);
    let c_del = count_components(n, &rest);
    if c_del > c_full {
        return x * tutte(n, &rest, x, y);
    }
    // Ordinary edge: T(G) = T(G \ e) + T(G / e)
    let del_val = tutte(n, &rest, x, y);
    // Contract e.1 into e.0
    let (u, v) = e;
    let contracted: Vec<(usize, usize)> = rest.iter().map(|&(a, b)| {
        let na = if a == v { u } else { a };
        let nb = if b == v { u } else { b };
        (na, nb)
    }).collect();
    // Remap vertices to 0..n-1? Not needed if we just keep vertex index set, Wait: count_components only checks relative increase!
    // Even cleaner: count_components on same n still works identically because vertex v is isolated in contracted!
    let con_val = tutte(n, &contracted, x, y);
    del_val + con_val
}

// Closed-form Tutte polynomial of K4: x^3 + 3x^2 + 2x + 4xy + 2y + 3y^2 + y^3
fn tutte_k4_closed(x: i64, y: i64) -> i64 {
    x * x * x + 3 * x * x + 2 * x + 4 * x * y + 2 * y + 3 * y * y + y * y * y
}

fn main() {
    // 1. Complete graph K4 (4 vertices, 6 edges, self-dual planar!)
    let k4 = vec![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];

    // Verify recursive deletion-contraction matches closed form on 25 (x, y) grid points AND self-duality T(x,y) == T(y,x)!
    let mut k4_mismatch = 0usize;
    let mut k4_dual_mismatch = 0usize;
    for x in -2..=3 {
        for y in -2..=3 {
            let t_rec = tutte(4, &k4, x, y);
            let t_cls = tutte_k4_closed(x, y);
            let t_swp = tutte(4, &k4, y, x);
            if t_rec != t_cls { k4_mismatch += 1; }
            if t_rec != t_swp { k4_dual_mismatch += 1; }
        }
    }

    // 2. Canonical K4 Matroid Specializations:
    let k4_trees = tutte(4, &k4, 1, 1);        // Cayley: 4^(4-2) = 16
    let k4_forests = tutte(4, &k4, 2, 1);      // 38
    let k4_conn = tutte(4, &k4, 1, 2);         // 38 (equals forests by self-duality!)
    let k4_subsets = tutte(4, &k4, 2, 2);      // 2^6 = 64
    let k4_acyclic = tutte(4, &k4, 2, 0);      // 4! = 24
    // Chromatic polynomial P_G(k) = (-1)^(n - c) * k^c * T_G(1 - k, 0), here n=4, c=1 => -k * T(1-k, 0)
    let k4_chrom_3 = -3 * tutte(4, &k4, 1 - 3, 0); // 0 (K4 is NOT 3-colorable!)
    let k4_chrom_4 = -4 * tutte(4, &k4, 1 - 4, 0); // 24 = 4*3*2*1
    let k4_chrom_5 = -5 * tutte(4, &k4, 1 - 5, 0); // 120 = 5*4*3*2

    // 3. HONEST FAILURE WALL A: Applying ordinary-edge recursion T(G\e) + T(G/e) blindly to a bridge!
    //    Path tree P4 (4 vertices, 3 bridges): exact T_{P4}(x, y) = x^3 => at x=3, T = 27.
    //    Blind deletion+contraction on a bridge yields T(P3) + T(P3) = 2*x^2 => at x=3, gives 18 (deficit = 9)!
    let p4 = vec![(0, 1), (1, 2), (2, 3)];
    let p4_exact_x3 = tutte(4, &p4, 3, 1); // exact 27
    let p4_naive_bridge_x3 = tutte(4, &p4[1..], 3, 1) + tutte(4, &p4[1..], 3, 1); // 9 + 9 = 18!
    let wall_bridge_err = p4_exact_x3 - p4_naive_bridge_x3; // exact 9!

    // 4. HONEST FAILURE WALL B: Diamond graph D = K4 \ e (5 edges, NOT self-dual!)
    //    T_D(2, 1) = 24 (forests) != 14 = T_D(1, 2) (1 + 5 + 8 connected spanning subgraphs), asymmetry gap = 10!
    let diamond = vec![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)];
    let d_forests = tutte(4, &diamond, 2, 1);
    let d_conn = tutte(4, &diamond, 1, 2);
    let wall_non_selfdual_gap = (d_forests - d_conn).abs();

    println!("=== TUTTE POLYNOMIAL DELETION-CONTRACTION & MATROID WALL ORACLE ===");
    println!("K4(36 grid pts): closed_form_mismatches={}, self_dual_mismatches={}", k4_mismatch, k4_dual_mismatch);
    println!("K4 specs: trees={}, forests={}, conn={}, subsets={}, acyclic={}",
             k4_trees, k4_forests, k4_conn, k4_subsets, k4_acyclic);
    println!("K4 chromatic: P(3)={}, P(4)={}, P(5)={}", k4_chrom_3, k4_chrom_4, k4_chrom_5);
    println!("wall_bridge(P4,x=3): exact={}, naive_del_con={}, err={}",
             p4_exact_x3, p4_naive_bridge_x3, wall_bridge_err);
    println!("wall_non_selfdual(Diamond): T(2,1)={}, T(1,2)={}, gap={}",
             d_forests, d_conn, wall_non_selfdual_gap);

    assert_eq!(k4_mismatch, 0);
    assert_eq!(k4_dual_mismatch, 0);
    assert_eq!((k4_trees, k4_forests, k4_conn, k4_subsets, k4_acyclic), (16, 38, 38, 64, 24));
    assert_eq!((k4_chrom_3, k4_chrom_4, k4_chrom_5), (0, 24, 120));
    assert_eq!((p4_exact_x3, p4_naive_bridge_x3, wall_bridge_err), (27, 18, 9));
    assert_eq!((d_forests, d_conn, wall_non_selfdual_gap), (24, 14, 10));
    println!("ALL TUTTE DELETION-CONTRACTION & MATROID WALL CHECKS PASSED");
}
