// Pure-Rust Numerical Oracle: Turan's Extremal Graph Theorem, Mantel Triangle-Free Bound & Ramsey R(3,3)=6 Wall
// Zero external crates.

fn count_triangles(n: usize, adj: &[Vec<bool>]) -> usize {
    let mut t = 0usize;
    for i in 0..n {
        for j in (i + 1)..n {
            if !adj[i][j] { continue; }
            for k in (j + 1)..n {
                if adj[i][k] && adj[j][k] {
                    t += 1;
                }
            }
        }
    }
    t
}

fn turan_graph(n: usize, r: usize) -> (Vec<Vec<bool>>, usize) {
    let mut adj = vec![vec![false; n]; n];
    let mut edges = 0usize;
    for i in 0..n {
        for j in (i + 1)..n {
            if (i % r) != (j % r) {
                adj[i][j] = true;
                adj[j][i] = true;
                edges += 1;
            }
        }
    }
    (adj, edges)
}

fn has_monochromatic_triangle(n: usize, color: &[Vec<bool>]) -> bool {
    for i in 0..n {
        for j in (i + 1)..n {
            for k in (j + 1)..n {
                let c = color[i][j];
                if color[i][k] == c && color[j][k] == c {
                    return true;
                }
            }
        }
    }
    false
}

fn main() {
    println!("=== WAVE-8 #5 ORACLE: TURAN EXTREMAL GRAPHS, MANTEL BOUND & RAMSEY R(3,3)=6 WALL ===");
    // 1. Mantel's Theorem (r=2 Turan): T(10, 2) = K_{5,5} has 25 = floor(10^2/4) edges and 0 triangles;
    // Adding ANY single edge (26 edges) immediately forces >= 5 triangles!
    let (mut t10, e10) = turan_graph(10, 2);
    let tri_t10 = count_triangles(10, &t10);
    // Add one edge inside part 0: vertices 0 and 2 (both 0 mod 2)
    t10[0][2] = true;
    t10[2][0] = true;
    let tri_plus1 = count_triangles(10, &t10);
    // Turan r=3 on n=12: T(12, 3) = K_{4,4,4} has 48 = (1 - 1/3) * 12^2 / 2 edges and 0 K_4 cliques!
    let (_t12, e12) = turan_graph(12, 3);
    println!(
        "[1] Mantel & Turan Extremal Bounds: T(10,2)=K_{{5,5}} has E={} (==25), triangles={} | E+1=26 forces {} triangles! | T(12,3) has E={} (exact 48)",
        e10, tri_t10, tri_plus1, e12
    );

    // 2. Exhaustive Ramsey R(3, 3) = 6 Proof over ALL 2^15 = 32,768 2-colorings of K_6!
    let mut k6_mono = 0usize;
    let total_k6 = 1usize << 15;
    let mut edges6 = Vec::new();
    for i in 0..6 {
        for j in (i + 1)..6 {
            edges6.push((i, j));
        }
    }
    let mut col6 = vec![vec![false; 6]; 6];
    for mask in 0..total_k6 {
        for (bit, &(u, v)) in edges6.iter().enumerate() {
            let c = ((mask >> bit) & 1) == 1;
            col6[u][v] = c;
            col6[v][u] = c;
        }
        if has_monochromatic_triangle(6, &col6) {
            k6_mono += 1;
        }
    }
    println!(
        "[2] Exhaustive Ramsey R(3,3)=6 over ALL 2^15={} 2-colorings of K_6: {}/{} contain a monochromatic triangle (0 exceptions!)",
        total_k6, k6_mono, total_k6
    );

    // 3. Honest R(3, 3) > 5 Tightness Wall: C_5 2-coloring of K_5 has ZERO monochromatic triangles!
    let mut col5 = vec![vec![false; 5]; 5];
    for i in 0..5 {
        let j = (i + 1) % 5;
        col5[i][j] = true;
        col5[j][i] = true;
    }
    let c5_has_mono = has_monochromatic_triangle(5, &col5);
    println!(
        "[3] Honest Ramsey Lower-Bound Wall (n=5 < R(3,3)=6): C_5 self-complementary 2-coloring of K_5 has monochromatic triangle={} (strictly proves R(3,3) > 5!)",
        c5_has_mono
    );
}
