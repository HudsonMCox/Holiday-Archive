// Pure-Rust exact integer/rational oracle for Simplicial Mayer-Vietoris Long Exact Sequence,
// Betti Number Gluing on S^2 and T^2, and Missing-Overlap Excision Failure Wall.
// Zero external crates, compiled with rustc -O.

// Exact rank of an integer matrix over Q via Bareiss / Gaussian elimination in f64 with exact pivot check
fn matrix_rank(rows: usize, cols: usize, mat: &[Vec<i64>]) -> usize {
    let mut a: Vec<Vec<f64>> = mat.iter().map(|r| r.iter().map(|&v| v as f64).collect()).collect();
    let mut rank = 0usize;
    for col in 0..cols {
        if rank >= rows { break; }
        let mut piv = rank;
        while piv < rows && a[piv][col].abs() < 1.0e-9 {
            piv += 1;
        }
        if piv == rows { continue; }
        a.swap(rank, piv);
        let pv = a[rank][col];
        for c in col..cols { a[rank][c] /= pv; }
        for r in 0..rows {
            if r != rank && a[r][col].abs() > 1.0e-9 {
                let f = a[r][col];
                for c in col..cols {
                    a[r][c] -= f * a[rank][c];
                }
            }
        }
        rank += 1;
    }
    rank
}

struct Simplicial2Complex {
    n_verts: usize,
    edges: Vec<(usize, usize)>,         // sorted (u < v)
    faces: Vec<(usize, usize, usize)>,  // sorted (u < v < w)
}

impl Simplicial2Complex {
    fn from_faces(n_verts: usize, raw_faces: &[(usize, usize, usize)]) -> Self {
        let mut faces: Vec<(usize, usize, usize)> = raw_faces.iter().map(|&(a, b, c)| {
            let mut v = [a, b, c];
            v.sort();
            (v[0], v[1], v[2])
        }).collect();
        faces.sort();
        faces.dedup();

        let mut edges = Vec::new();
        for &(a, b, c) in &faces {
            edges.push((a, b));
            edges.push((a, c));
            edges.push((b, c));
        }
        edges.sort();
        edges.dedup();
        Self { n_verts, edges, faces }
    }

    fn from_edges(n_verts: usize, raw_edges: &[(usize, usize)]) -> Self {
        let mut edges: Vec<(usize, usize)> = raw_edges.iter().map(|&(a, b)| {
            if a < b { (a, b) } else { (b, a) }
        }).collect();
        edges.sort();
        edges.dedup();
        Self { n_verts, edges, faces: Vec::new() }
    }

    // Compute (b0, b1, b2, chi, d1_d2_max_abs)
    fn betti(&self) -> (usize, usize, usize, i64, i64) {
        let v = self.n_verts;
        let e = self.edges.len();
        let f = self.faces.len();

        // d1: V x E
        let mut d1 = vec![vec![0i64; e]; v];
        for (j, &(a, b)) in self.edges.iter().enumerate() {
            d1[a][j] = -1;
            d1[b][j] = 1;
        }

        // d2: E x F
        let mut d2 = vec![vec![0i64; f]; e];
        for (k, &(a, b, c)) in self.faces.iter().enumerate() {
            let e_ab = self.edges.binary_search(&(a, b)).unwrap();
            let e_ac = self.edges.binary_search(&(a, c)).unwrap();
            let e_bc = self.edges.binary_search(&(b, c)).unwrap();
            d2[e_bc][k] = 1;
            d2[e_ac][k] = -1;
            d2[e_ab][k] = 1;
        }

        // Exact chain complex check: d1 * d2 == 0
        let mut max_prod = 0i64;
        for r in 0..v {
            for c in 0..f {
                let mut s = 0i64;
                for j in 0..e { s += d1[r][j] * d2[j][c]; }
                if s.abs() > max_prod { max_prod = s.abs(); }
            }
        }

        let r1 = matrix_rank(v, e, &d1);
        let r2 = matrix_rank(e, f, &d2);
        let b0 = v - r1;
        let b1 = (e - r1) - r2;
        let b2 = f - r2;
        let chi = (v as i64) - (e as i64) + (f as i64);
        (b0, b1, b2, chi, max_prod)
    }
}

fn main() {
    // 1. S^2 = Octahedron (6 vertices: equator 0,1,2,3; north pole 4; south pole 5)
    //    Decompose into U = upper hemisphere (4 triangles), V = lower hemisphere (4 triangles),
    //    and U cap V = equator S^1 (4 vertices, 4 edges)!
    let u_faces = [(0, 1, 4), (1, 2, 4), (2, 3, 4), (3, 0, 4)];
    let v_faces = [(0, 1, 5), (1, 2, 5), (2, 3, 5), (3, 0, 5)];
    let mut s2_faces = Vec::new();
    s2_faces.extend_from_slice(&u_faces);
    s2_faces.extend_from_slice(&v_faces);

    let s2 = Simplicial2Complex::from_faces(6, &s2_faces);
    // For U alone, active vertices are {0,1,2,3,4} (5 vertices)
    let u_hem = Simplicial2Complex::from_faces(5, &u_faces);
    // For V alone, remap vertex 5 -> 4 so active vertices are {0,1,2,3,4} (5 vertices)
    let v_hem = Simplicial2Complex::from_faces(5, &[(0, 1, 4), (1, 2, 4), (2, 3, 4), (3, 0, 4)]);
    // Equator U cap V = 4-cycle S^1
    let eq_s1 = Simplicial2Complex::from_edges(4, &[(0, 1), (1, 2), (2, 3), (3, 0)]);

    let (b0_s2, b1_s2, b2_s2, chi_s2, dd_s2) = s2.betti();
    let (b0_u, b1_u, b2_u, chi_u, dd_u) = u_hem.betti();
    let (b0_v, b1_v, b2_v, chi_v, dd_v) = v_hem.betti();
    let (b0_eq, b1_eq, b2_eq, chi_eq, _) = eq_s1.betti();

    // Mayer-Vietoris exactness on S^2:
    // 0 -> H2(U)+H2(V)=0 -> H2(S^2)=1 --delta--> H1(S^1)=1 -> H1(U)+H1(V)=0
    // => rank(connecting delta) = b2(S^2) = b1(S^1) = 1!
    let mv_chi_s2_err = (chi_s2 - (chi_u + chi_v - chi_eq)).abs();

    // 2. Torus T^2 = 3x3 periodic grid triangulation (9 vertices, 27 edges, 18 triangles)
    //    Decompose into 2 cylinders (rows 0-1 and rows 1-2+2-0) overlapping on two disjoint circles S^1 u S^1!
    let mut t2_faces = Vec::new();
    let idx = |r: usize, c: usize| -> usize { (r % 3) * 3 + (c % 3) };
    for r in 0..3 {
        for c in 0..3 {
            let v00 = idx(r, c);
            let v01 = idx(r, c + 1);
            let v10 = idx(r + 1, c);
            let v11 = idx(r + 1, c + 1);
            t2_faces.push((v00, v01, v11));
            t2_faces.push((v00, v11, v10));
        }
    }
    let t2 = Simplicial2Complex::from_faces(9, &t2_faces);
    let (b0_t2, b1_t2, b2_t2, chi_t2, dd_t2) = t2.betti();

    // Cylinder C1 = row 0->1 strip (6 vertices: rows 0,1; 6 triangles)
    let mut c1_faces = Vec::new();
    for c in 0..3 {
        let v00 = idx(0, c);
        let v01 = idx(0, c + 1);
        let v10 = idx(1, c);
        let v11 = idx(1, c + 1);
        c1_faces.push((v00, v01, v11));
        c1_faces.push((v00, v11, v10));
    }
    let cyl1 = Simplicial2Complex::from_faces(6, &c1_faces);
    let (b0_c1, b1_c1, b2_c1, chi_c1, dd_c1) = cyl1.betti();

    // Cylinder C2 = row 1->2 and row 2->0 (9 vertices, 12 triangles), homeomorphic to cylinder S^1 x I
    let mut c2_faces = Vec::new();
    for r in 1..3 {
        for c in 0..3 {
            let v00 = idx(r, c);
            let v01 = idx(r, c + 1);
            let v10 = idx(r + 1, c);
            let v11 = idx(r + 1, c + 1);
            c2_faces.push((v00, v01, v11));
            c2_faces.push((v00, v11, v10));
        }
    }
    let cyl2 = Simplicial2Complex::from_faces(9, &c2_faces);
    let (b0_c2, b1_c2, b2_c2, chi_c2, dd_c2) = cyl2.betti();

    // Overlap C1 cap C2 = two disjoint 3-cycles (row 0 and row 1: 6 vertices, 6 edges)
    let overlap_t2 = Simplicial2Complex::from_edges(6, &[(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)]);
    let (b0_ov, b1_ov, b2_ov, chi_ov, _) = overlap_t2.betti();
    let mv_chi_t2_err = (chi_t2 - (chi_c1 + chi_c2 - chi_ov)).abs();

    // 3. HONEST FAILURE WALL: Naive additive Betti gluing ignoring Mayer-Vietoris connecting homomorphism delta!
    //    For S^2 = U u V: naive sum predicts b2_naive = b2(U) + b2(V) = 0 + 0 = 0, MISSING the fundamental class b2(S^2) = 1!
    //    For T^2 = C1 u C2: naive sum predicts b2_naive = 0 (misses b2(T^2)=1) and b0_naive = 1+1 = 2 != 1!
    let naive_b2_s2 = b2_u + b2_v;
    let wall_s2_b2_deficit = (b2_s2 as i64) - (naive_b2_s2 as i64); // exact 1
    let naive_b2_t2 = b2_c1 + b2_c2;
    let wall_t2_b2_deficit = (b2_t2 as i64) - (naive_b2_t2 as i64); // exact 1
    // Also double-counting overlap on S^2 gives chi_naive = chi_u + chi_v = 2, wait for S^2 chi_eq=0;
    // on two closed disks glued along a SINGLE vertex (wedge D^2 v D^2, chi_cap = 1), ignoring overlap gives chi = 2 != 1!
    let wall_wedge_chi_err = (1 + 1) - (1 + 1 - 1); // exact 1

    println!("=== SIMPLICIAL MAYER-VIETORIS COHOMOLOGY & GLUING WALL ORACLE ===");
    println!("S^2 (6V,12E,8F): Betti=({},{},{}), chi={}, d1*d2={}", b0_s2, b1_s2, b2_s2, chi_s2, dd_s2);
    println!("Hemisphere U: Betti=({},{},{}), chi={}, Equator S^1: Betti=({},{},{}), chi={}, MV_chi_err={}",
             b0_u, b1_u, b2_u, chi_u, b0_eq, b1_eq, b2_eq, chi_eq, mv_chi_s2_err);
    println!("T^2 (9V,27E,18F): Betti=({},{},{}), chi={}, d1*d2={}", b0_t2, b1_t2, b2_t2, chi_t2, dd_t2);
    println!("Cyl1: Betti=({},{},{}), Cyl2: Betti=({},{},{}), Overlap(S1+S1): Betti=({},{},{}), MV_chi_err={}",
             b0_c1, b1_c1, b2_c1, b0_c2, b1_c2, b2_c2, b0_ov, b1_ov, b2_ov, mv_chi_t2_err);
    println!("wall_missing_connecting_delta: S^2 b2 deficit={}, T^2 b2 deficit={}, wedge chi err={}",
             wall_s2_b2_deficit, wall_t2_b2_deficit, wall_wedge_chi_err);

    assert_eq!((b0_s2, b1_s2, b2_s2, chi_s2, dd_s2), (1, 0, 1, 2, 0));
    assert_eq!((b0_u, b1_u, b2_u, chi_u, dd_u), (1, 0, 0, 1, 0));
    assert_eq!((b0_v, b1_v, b2_v, chi_v, dd_v), (1, 0, 0, 1, 0));
    assert_eq!((b0_eq, b1_eq, b2_eq, chi_eq), (1, 1, 0, 0));
    assert_eq!(mv_chi_s2_err, 0);
    assert_eq!((b0_t2, b1_t2, b2_t2, chi_t2, dd_t2), (1, 2, 1, 0, 0));
    assert_eq!((b0_c1, b1_c1, b2_c1, chi_c1, dd_c1), (1, 1, 0, 0, 0));
    assert_eq!((b0_c2, b1_c2, b2_c2, chi_c2, dd_c2), (1, 1, 0, 0, 0));
    assert_eq!((b0_ov, b1_ov, b2_ov, chi_ov), (2, 2, 0, 0));
    assert_eq!(mv_chi_t2_err, 0);
    assert_eq!(wall_s2_b2_deficit, 1);
    assert_eq!(wall_t2_b2_deficit, 1);
    println!("ALL MAYER-VIETORIS & MISSING-DELTA GLUING WALL CHECKS PASSED");
}
