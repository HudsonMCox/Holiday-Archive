// Pure-Rust exact numerical oracle for Kitaev Toric Code Z_2 Topological Stabilizers & Genus-0 Wall
// Zero external crates; validates:
// 1. Exact L x L (L = 3, V = 9 vertices, E = 18 edges/qubits, F = 9 plaquettes) Kitaev Toric Code
//    on T^2 (genus g = 1, chi = V - E + F = 0):
//    - All 9*9 = 81 star-plaquette pairs (A_v, B_p) share an EVEN number of edges (0 or 2),
//      certifying exact pairwise commutation [A_v, B_p] = 0 with 0 violations!
//    - Exact GF(2) Gaussian rank of the 9x18 star parity matrix H_X is 8 (= V - 1, since prod A_v = I)
//      and of the 9x18 plaquette parity matrix H_Z is 8 (= F - 1, since prod B_p = I), giving
//      exact encoded logical qubits k = E - rank(H_X) - rank(H_Z) = 18 - 8 - 8 = 2 (2^2 = 4-fold
//      topological ground-state degeneracy = 2^{2g}!).
//    - Exact non-contractible logical Wilson loops (Xbar_1, Zbar_1, Xbar_2, Zbar_2) commute with
//      ALL 18 stabilizers (0 syndrome) and obey exact canonical Pauli anticommutation
//      {Xbar_i, Zbar_j} = 0 iff i == j (overlap parity = delta_{ij})!
// 2. Honest Failure Wall (Genus-0 Sphere / Cube Surface Topology, chi = V - E + F = 2):
//    On the topological 2-sphere S^2 (exact cube graph: V = 8, E = 12, F = 6, chi = 8 - 12 + 6 = 2),
//    star-plaquette commutation still holds (0 violations!), yet rank(H_X) = V - 1 = 7 and
//    rank(H_Z) = F - 1 = 5, collapsing logical qubits to k = E - 7 - 5 = 12 - 12 = 0 (unique
//    trivial ground state, zero protected topological qubits!).

fn gf2_rank(mut rows: Vec<u32>, n_cols: usize) -> usize {
    let mut rank = 0usize;
    for col in 0..n_cols {
        let mut piv = None;
        for r in rank..rows.len() {
            if (rows[r] >> col) & 1 == 1 {
                piv = Some(r);
                break;
            }
        }
        if let Some(p) = piv {
            rows.swap(rank, p);
            let piv_row = rows[rank];
            for r in (rank + 1)..rows.len() {
                if (rows[r] >> col) & 1 == 1 {
                    rows[r] ^= piv_row;
                }
            }
            rank += 1;
        }
    }
    rank
}

fn main() {
    // 1. Kitaev Toric Code on 3x3 Torus: 18 edges indexed as:
    // Horizontal edges h(x, y) = x + 3*y (0..8), Vertical edges v(x, y) = 9 + x + 3*y (9..17)
    let l = 3usize;
    let h_edge = |x: usize, y: usize| -> usize { (x % l) + l * (y % l) };
    let v_edge = |x: usize, y: usize| -> usize { 9 + (x % l) + l * (y % l) };

    let mut stars: Vec<u32> = Vec::new();
    let mut plaqs: Vec<u32> = Vec::new();
    for y in 0..l {
        for x in 0..l {
            // Star A_v at vertex (x, y): 4 incident edges
            let mut smask = 0u32;
            smask |= 1u32 << h_edge(x, y);
            smask |= 1u32 << h_edge(x + l - 1, y);
            smask |= 1u32 << v_edge(x, y);
            smask |= 1u32 << v_edge(x, y + l - 1);
            stars.push(smask);

            // Plaquette B_p at cell (x, y): 4 boundary edges
            let mut pmask = 0u32;
            pmask |= 1u32 << h_edge(x, y);
            pmask |= 1u32 << h_edge(x, y + 1);
            pmask |= 1u32 << v_edge(x, y);
            pmask |= 1u32 << v_edge(x + 1, y);
            plaqs.push(pmask);
        }
    }

    // Check all 81 star-plaquette commutations (even overlap)
    let mut comm_viols_torus = 0usize;
    for &s in &stars {
        for &p in &plaqs {
            if (s & p).count_ones() % 2 != 0 { comm_viols_torus += 1; }
        }
    }
    // Check global product constraints XOR_v A_v = 0, XOR_p B_p = 0
    let xor_stars = stars.iter().fold(0u32, |acc, &m| acc ^ m);
    let xor_plaqs = plaqs.iter().fold(0u32, |acc, &m| acc ^ m);

    let rank_x_torus = gf2_rank(stars.clone(), 18);
    let rank_z_torus = gf2_rank(plaqs.clone(), 18);
    let k_torus = 18 - rank_x_torus - rank_z_torus; // exact 2 logical qubits!
    let deg_torus = 1usize << k_torus; // exact 4!

    // Logical Wilson loops on 3x3 torus:
    // Z1 (primal horizontal loop along y=0): h(0,0), h(1,0), h(2,0)
    // X1 (dual vertical loop crossing y=0): h(0,0), h(0,1), h(0,2)
    // Z2 (primal vertical loop along x=0): v(0,0), v(0,1), v(0,2)
    // X2 (dual horizontal loop crossing x=0): v(0,0), v(1,0), v(2,0)
    let z1 = (1u32 << h_edge(0, 0)) | (1u32 << h_edge(1, 0)) | (1u32 << h_edge(2, 0));
    let x1 = (1u32 << h_edge(0, 0)) | (1u32 << h_edge(0, 1)) | (1u32 << h_edge(0, 2));
    let z2 = (1u32 << v_edge(0, 0)) | (1u32 << v_edge(0, 1)) | (1u32 << v_edge(0, 2));
    let x2 = (1u32 << v_edge(0, 0)) | (1u32 << v_edge(1, 0)) | (1u32 << v_edge(2, 0));

    let mut logical_syn_viols = 0usize;
    for &s in &stars {
        if (s & z1).count_ones() % 2 != 0 || (s & z2).count_ones() % 2 != 0 { logical_syn_viols += 1; }
    }
    for &p in &plaqs {
        if (p & x1).count_ones() % 2 != 0 || (p & x2).count_ones() % 2 != 0 { logical_syn_viols += 1; }
    }
    let anticomm_ok = (x1 & z1).count_ones() % 2 == 1
        && (x2 & z2).count_ones() % 2 == 1
        && (x1 & z2).count_ones() % 2 == 0
        && (x2 & z1).count_ones() % 2 == 0;

    // 2. Honest Failure Wall: Genus-0 2-Sphere (Cube: V=8, E=12, F=6, chi=2)
    // Vertices 0..7 as 3-bit coordinates (x,y,z); 12 edges:
    // 0..3: x-edges (y,z), 4..7: y-edges (x,z), 8..11: z-edges (x,y)
    let mut cube_edges: Vec<(usize, usize)> = Vec::new();
    for v in 0..8usize {
        for bit in 0..3usize {
            if (v >> bit) & 1 == 0 {
                cube_edges.push((v, v | (1 << bit)));
            }
        }
    }
    assert_eq!(cube_edges.len(), 12);
    let edge_idx = |a: usize, b: usize| -> usize {
        let (u, w) = if a < b { (a, b) } else { (b, a) };
        cube_edges.iter().position(|&e| e == (u, w)).unwrap()
    };
    let mut s2_stars = Vec::new();
    for v in 0..8usize {
        let mut m = 0u32;
        for (idx, &(a, b)) in cube_edges.iter().enumerate() {
            if a == v || b == v { m |= 1u32 << idx; }
        }
        s2_stars.push(m);
    }
    // 6 faces of the cube
    let faces = [
        [0, 1, 3, 2], [4, 5, 7, 6],
        [0, 1, 5, 4], [2, 3, 7, 6],
        [0, 2, 6, 4], [1, 3, 7, 5],
    ];
    let mut s2_plaqs = Vec::new();
    for f in faces {
        let mut m = 0u32;
        for i in 0..4 { m |= 1u32 << edge_idx(f[i], f[(i + 1) % 4]); }
        s2_plaqs.push(m);
    }
    let mut comm_viols_s2 = 0usize;
    for &s in &s2_stars {
        for &p in &s2_plaqs {
            if (s & p).count_ones() % 2 != 0 { comm_viols_s2 += 1; }
        }
    }
    let rank_x_s2 = gf2_rank(s2_stars, 12);
    let rank_z_s2 = gf2_rank(s2_plaqs, 12);
    let k_s2 = 12 - rank_x_s2 - rank_z_s2; // exact 0 logical qubits!

    println!(
        "TORIC_CODE: torus=(comm_viols={}, xor=({},{}), rX={}, rZ={}, k={}, deg={}, log_viols={}, anticomm={}) wall_S2=(comm_viols={}, rX={}, rZ={}, k={})",
        comm_viols_torus, xor_stars, xor_plaqs, rank_x_torus, rank_z_torus, k_torus, deg_torus, logical_syn_viols, anticomm_ok, comm_viols_s2, rank_x_s2, rank_z_s2, k_s2
    );

    assert_eq!(comm_viols_torus, 0, "Torus stabilizers must commute");
    assert_eq!(xor_stars, 0, "Product of all stars must be I");
    assert_eq!(xor_plaqs, 0, "Product of all plaquettes must be I");
    assert_eq!(k_torus, 2, "Torus must encode exactly k=2 logical qubits (deg=4)");
    assert_eq!(logical_syn_viols, 0, "Logical loops must have 0 syndrome");
    assert!(anticomm_ok, "Canonical logical Pauli anticommutation failed");
    assert_eq!(comm_viols_s2, 0, "S^2 cube stabilizers commute");
    assert_eq!(k_s2, 0, "Genus-0 sphere wall must collapse logical qubits to k=0!");
    println!("TORIC_CODE_ORACLE_PASS");
}
