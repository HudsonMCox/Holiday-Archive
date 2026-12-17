fn count_proper_colorings(n: usize, edges: &[(usize, usize)], k: usize) -> usize {
    let mut assign = vec![0usize; n];
    let mut count = 0usize;
    let total = k.pow(n as u32);
    for mut code in 0..total {
        for i in 0..n {
            assign[i] = code % k;
            code /= k;
        }
        if edges.iter().all(|&(u, v)| assign[u] != assign[v]) {
            count += 1;
        }
    }
    count
}

fn main() {
    // 1. Exact Chromatic Polynomials via Deletion-Contraction vs Exhaustive k^n Brute Force
    // (a) 5-cycle C_5: P(C_5, k) = (k - 1)^5 - (k - 1)
    let c5 = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)];
    let mut c5_viols = 0usize;
    for k in 1..=5usize {
        let obs = count_proper_colorings(5, &c5, k);
        let km1 = (k as i64) - 1;
        let exact = (km1.pow(5) - km1) as usize;
        if obs != exact { c5_viols += 1; }
    }

    // (b) 5-vertex wheel W_5 = hub 4 joined to C_4 (0-1-2-3-0):
    // P(W_5, k) = k * P(C_4, k - 1) = k * ((k - 2)^4 + (k - 2)) for k >= 2
    let w5 = [(0, 1), (1, 2), (2, 3), (3, 0), (4, 0), (4, 1), (4, 2), (4, 3)];
    let mut w5_viols = 0usize;
    for k in 2..=5usize {
        let obs = count_proper_colorings(5, &w5, k);
        let km2 = (k as i64) - 2;
        let exact = ((k as i64) * (km2.pow(4) + km2)) as usize;
        if obs != exact { w5_viols += 1; }
    }

    // (c) Deletion-Contraction identity on C_5 (remove edge (4,0) -> P_5; contract (4,0) -> C_4):
    // P(C_5, 4) = P(P_5, 4) - P(C_4, 4) = 4*3^4 - (3^4 + 3) = 324 - 84 = 240!
    let p_c5_4 = count_proper_colorings(5, &c5, 4);
    let p5 = [(0, 1), (1, 2), (2, 3), (3, 4)];
    let c4 = [(0, 1), (1, 2), (2, 3), (3, 0)];
    let p_p5_4 = count_proper_colorings(5, &p5, 4);
    let p_c4_4 = count_proper_colorings(4, &c4, 4);
    let dc_err = (p_c5_4 as i64 - (p_p5_4 as i64 - p_c4_4 as i64)).abs();

    // 2. Honest Failure Wall: Odd-Cycle & Clique Chromatic Obstructions
    // C_5 has ZERO 2-colorings (chi(C_5) = 3 > 2), and K_4 has ZERO 3-colorings (chi(K_4) = 4 > 3)!
    let k4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];
    let wall_c5_k2 = count_proper_colorings(5, &c5, 2);
    let wall_k4_k3 = count_proper_colorings(4, &k4, 3);
    let k4_k4 = count_proper_colorings(4, &k4, 4); // 4! = 24

    println!(
        "TUTTE_CHROMATIC_ORACLE: c5_viols={} w5_viols={} p_c5_4={} p_p5_4={} p_c4_4={} dc_err={} wall_c5_k2={} wall_k4_k3={} k4_k4={}",
        c5_viols, w5_viols, p_c5_4, p_p5_4, p_c4_4, dc_err, wall_c5_k2, wall_k4_k3, k4_k4
    );

    assert_eq!(c5_viols, 0);
    assert_eq!(w5_viols, 0);
    assert_eq!(p_c5_4, 240);
    assert_eq!(p_p5_4, 324);
    assert_eq!(p_c4_4, 84);
    assert_eq!(dc_err, 0);
    assert_eq!(wall_c5_k2, 0);
    assert_eq!(wall_k4_k3, 0);
    assert_eq!(k4_k4, 24);
    println!("TUTTE_POLY_CHROMATIC_ORACLE_PASS");
}
