fn eval_clause(assign: &[bool], clause: &[(usize, bool)]) -> bool {
    clause.iter().any(|&(var, pos)| assign[var] == pos)
}

fn main() {
    // 1. Symmetric Lovasz Local Lemma regime: k = 4, p = 1/16, max dependency degree d = 3
    // LLL condition: e * p * (d + 1) = e * (1/16) * 4 = e / 4 = 0.67957 < 1!
    // Construct 4-SAT on n = 64 variables, m = 32 clauses (disjoint pairs of blocks share <= 1 variable => d <= 3)
    let n = 64usize;
    let m = 32usize;
    let mut clauses: Vec<Vec<(usize, bool)>> = Vec::with_capacity(m);
    let mut state: u64 = 0x1234_5678_9ABC_DEF0;
    let mut next_bit = || -> bool {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (state >> 63) == 1
    };
    // Each clause i uses variables (2*i) % n, (2*i + 1) % n, (2*i + 2) % n, (2*i + 3) % n
    // Clauses i and j share a variable iff |i - j| <= 1 (mod m), so max dependency degree d = 2!
    // Wait: let's make it exactly d = 2 => e * (1/16) * 3 = 0.5097 < 1!
    for i in 0..m {
        let mut cl = Vec::with_capacity(4);
        for off in 0..4 {
            cl.push(((2 * i + off) % n, next_bit()));
        }
        clauses.push(cl);
    }
    let mut max_deg = 0usize;
    for i in 0..m {
        let mut deg = 0usize;
        for j in 0..m {
            if i == j { continue; }
            if clauses[i].iter().any(|&(u, _)| clauses[j].iter().any(|&(v, _)| u == v)) {
                deg += 1;
            }
        }
        if deg > max_deg { max_deg = deg; }
    }
    let lll_lhs = std::f64::consts::E * (1.0 / 16.0) * ((max_deg + 1) as f64);

    // Moser-Tardos resampling algorithm across 20 random initializations
    let mut total_resamples = 0usize;
    let mut solved = 0usize;
    for _ in 0..20 {
        let mut assign: Vec<bool> = (0..n).map(|_| next_bit()).collect();
        let mut resamples = 0usize;
        loop {
            let bad = clauses.iter().position(|cl| !eval_clause(&assign, cl));
            match bad {
                None => {
                    solved += 1;
                    total_resamples += resamples;
                    break;
                }
                Some(idx) => {
                    for &(var, _) in &clauses[idx] {
                        assign[var] = next_bit();
                    }
                    resamples += 1;
                    assert!(resamples < 5000);
                }
            }
        }
    }
    let avg_resamples = (total_resamples as f64) / 20.0;

    // 2. Exact LLL lower bound check on small n = 12, k = 3, m = 6, d = 1
    // Clauses: (0,1,2), (2,3,4), (4,5,6), (6,7,8), (8,9,10), (10,11,0) -> d = 2, p = 1/8
    // e * p * (d + 1) = 3e / 8 = 1.019 -> instead use 3 disjoint pairs: (0,1,2),(2,3,4); (5,6,7),(7,8,9); (10,11,0) wait:
    // 6 clauses with d = 1: pairs (0,1,2)&(2,3,4), (4? no 5,6,7)&(7,8,9), plus (10,11,?) -> use n=10, m=4: (0,1,2),(2,3,4),(5,6,7),(7,8,9) -> d=1, p=1/8, e*p*(d+1) = e/4 = 0.6796 < 1!
    let small_clauses: Vec<Vec<(usize, bool)>> = vec![
        vec![(0, true), (1, false), (2, true)],
        vec![(2, false), (3, true), (4, true)],
        vec![(5, false), (6, false), (7, true)],
        vec![(7, false), (8, true), (9, false)],
    ];
    let mut sat_count = 0usize;
    for mask in 0..(1usize << 10) {
        let a: Vec<bool> = (0..10).map(|b| ((mask >> b) & 1) == 1).collect();
        if small_clauses.iter().all(|cl| eval_clause(&a, cl)) {
            sat_count += 1;
        }
    }
    let exact_prob = (sat_count as f64) / 1024.0;
    // Asymmetric LLL bound with x = 1/4: p = 1/8 <= x (1 - x)^1 = 3/16 => Pr >= (1 - 1/4)^4 = (3/4)^4 = 81/256 = 0.31640625
    let lll_lower = (0.75_f64).powi(4);

    // 3. Honest Failure Wall: Complete 3-SAT contradiction on 3 variables (all 8 signed clauses)
    // p = 1/8, d = 7 => e * p * (d + 1) = e = 2.71828 > 1 => 0/8 satisfying assignments!
    let mut unsat_sat_count = 0usize;
    for mask in 0..8usize {
        let a = [(mask & 1) == 1, ((mask >> 1) & 1) == 1, ((mask >> 2) & 1) == 1];
        let mut all_ok = true;
        for cmask in 0..8usize {
            let cl = [(0, (cmask & 1) == 1), (1, ((cmask >> 1) & 1) == 1), (2, ((cmask >> 2) & 1) == 1)];
            if !eval_clause(&a, &cl) {
                all_ok = false;
                break;
            }
        }
        if all_ok { unsat_sat_count += 1; }
    }
    let wall_lll_lhs = std::f64::consts::E * (1.0 / 8.0) * 8.0;

    println!(
        "LOVASZ_LOCAL_ORACLE: max_deg={} lll_lhs={:.6} solved={}/20 avg_resamples={:.2} exact_prob={:.8} lll_lower={:.8} wall_lll_lhs={:.6} wall_sat={}/8",
        max_deg, lll_lhs, solved, avg_resamples, exact_prob, lll_lower, wall_lll_lhs, unsat_sat_count
    );

    assert_eq!(max_deg, 2);
    assert!(lll_lhs < 0.52);
    assert_eq!(solved, 20);
    assert!(exact_prob > lll_lower);
    assert!((exact_prob - 9.0 / 16.0).abs() < 1e-15);
    assert!(wall_lll_lhs > 2.71);
    assert_eq!(unsat_sat_count, 0);
    println!("LOVASZ_LOCAL_LEMMA_SAT_ORACLE_PASS");
}
