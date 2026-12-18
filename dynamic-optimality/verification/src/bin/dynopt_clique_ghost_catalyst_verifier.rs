// Standalone Pure-Rust Verifier (Module 27):
// 1. Constructive Arbitrary Clique K_m in G_BB_L (m = 3..8): verifies exact clique edges,
//    coordinate monotonicity p(v_0) > ... > p(v_{m-1}), K_5 non-planarity, K_6..K_8 refutation
//    of |E(H')| <= 2*|V(H')|, exact cubic Wilber-2 law W_2(K_m) = m*(m-1)*(m+4), w_2(v_{m-1}) = 2*(m-1),
//    and full-graph weighted peeling BB_peel <= 0.5000.
// 2. Exhaustive verification (n = 2..8, 46,232 permutations) of the Unconditional Empty-Subtree
//    Single-Grid and Three-Grid Flip Dichotomy (occupied child-subtree => w1_g >= 2; w3 = 3 => all 3 empty).
// 3. Constructive OutStar_k (k = 8..128) verification refuting one-sided G_2A out_deg/w3 & in_deg/w3.
// 4. Ghost-Catalyst 3-Core Accounting verification on BitRev_64..512 and evolutionary G_2A 3-cores.

use std::collections::BTreeSet;

fn to_perm(seq: &[i64]) -> Vec<usize> {
    let mut idx: Vec<(i64, usize)> = seq.iter().enumerate().map(|(i, &v)| (v, i)).collect();
    idx.sort();
    let mut p = vec![0usize; seq.len()];
    for (rank, &(_, orig)) in idx.iter().enumerate() {
        p[orig] = rank;
    }
    p
}

fn next_perm(a: &mut [usize]) -> bool {
    let n = a.len();
    if n < 2 {
        return false;
    }
    let mut i = n - 2;
    while a[i] >= a[i + 1] {
        if i == 0 {
            return false;
        }
        i -= 1;
    }
    let mut j = n - 1;
    while a[j] <= a[i] {
        j -= 1;
    }
    a.swap(i, j);
    a[i + 1..].reverse();
    true
}

fn build_km_exact(m: usize) -> (Vec<usize>, Vec<usize>) {
    let max_slots = 2 * m + 6;
    let blk_w = (max_slots as i64 + 8) * 100_000;
    let base = |j: usize| -> i64 { ((m - j) as i64) * blk_w };
    let col = |j: usize, s: usize| -> i64 { base(j) + 100_000 * ((max_slots + 2 - s) as i64) };
    let pv = |j: usize| -> i64 {
        if j == 0 {
            base(1) + 100_000 * (max_slots as i64 + 6)
        } else {
            base(j) + 100_000 * (max_slots as i64 + 4)
        }
    };
    let between = |j: usize, s: usize, off: i64| -> i64 { col(j, s) - 50_000 + off };

    let mut seq: Vec<i64> = Vec::new();
    let mut far_r: i64 = pv(0) + 10_000;
    let mut off: i64 = 0;
    let mut v_rows: Vec<usize> = Vec::new();

    for j in 1..m {
        let hi = j + m + 4;
        for s in 0..=hi {
            seq.push(col(j, s));
        }
    }
    far_r += 10;
    seq.push(far_r);

    for i in 0..m {
        for j in (i + 1)..m {
            let hi = j + m + 3 - i;
            for s in (i + 1)..hi {
                off += 1;
                seq.push(between(j, s, off));
                off += 1;
                seq.push(between(j, s, off));
                far_r += 10;
                seq.push(far_r);
                off += 1;
                seq.push(between(j, s, off));
                for k in (s + 1)..=hi {
                    off += 1;
                    seq.push(between(j, k, off));
                }
                far_r += 10;
                seq.push(far_r);
            }
        }
        v_rows.push(seq.len());
        seq.push(pv(i));
    }

    (to_perm(&seq), v_rows)
}

fn w2_and_gbb(perm: &[usize]) -> (Vec<usize>, Vec<(usize, usize, bool)>) {
    let n = perm.len();
    let mut ly = vec![-1i64; n];
    let mut tp = vec![0u8; n];
    let mut w2 = vec![0usize; n];
    let mut b2b = Vec::new();
    for t in 0..n {
        let xt = perm[t];
        let mut lo: Option<usize> = None;
        let mut hi: Option<usize> = None;
        let mut ls: Option<bool> = None;
        let mut cw2 = 0usize;
        for s in (0..t).rev() {
            let xs = perm[s];
            if xs < xt {
                if lo.map_or(true, |v| xs > v) {
                    lo = Some(xs);
                    if ls == Some(true) {
                        cw2 += 1;
                    }
                    ls = Some(false);
                }
            } else if hi.map_or(true, |v| xs < v) {
                hi = Some(xs);
                if ls == Some(false) {
                    cw2 += 1;
                }
                ls = Some(true);
            }
        }
        w2[t] = cw2;
        let mut touched = vec![(xt, 0u8)];
        let mut by = -1i64;
        for x in (0..xt).rev() {
            let y = ly[x];
            if y > by {
                by = y;
                let yu = y as usize;
                let px = perm[yu];
                let ntp = if px == x {
                    1
                } else if px < x {
                    2
                } else {
                    if tp[x] == 3 {
                        b2b.push((yu, t, true));
                    }
                    3
                };
                touched.push((x, ntp));
            }
        }
        let mut byr = -1i64;
        for x in (xt + 1)..n {
            let y = ly[x];
            if y > byr {
                byr = y;
                let yu = y as usize;
                let px = perm[yu];
                let ntp = if px == x {
                    1
                } else if px > x {
                    2
                } else {
                    if tp[x] == 3 {
                        b2b.push((yu, t, false));
                    }
                    3
                };
                touched.push((x, ntp));
            }
        }
        for &(x, ntp) in &touched {
            ly[x] = t as i64;
            tp[x] = ntp;
        }
    }
    (w2, b2b)
}

fn w3_per_row(perm: &[usize]) -> Vec<usize> {
    let n = perm.len();
    let mut p2 = 1usize;
    while p2 < n {
        p2 <<= 1;
    }
    let tot = 4 * p2;
    let shifts = [0usize, p2 / 3, (2 * p2) / 3];
    let mut out = vec![0usize; n];
    for &sh in &shifts {
        let mut last = vec![0u8; 2 * tot];
        for (t, &x) in perm.iter().enumerate() {
            let mut idx = tot + x + sh;
            let mut fl = 0usize;
            while idx > 1 {
                let side = if (idx & 1) == 0 { 1u8 } else { 2u8 };
                let par = idx >> 1;
                if last[par] != 0 && last[par] != side {
                    fl += 1;
                }
                last[par] = side;
                idx = par;
            }
            out[t] += fl;
        }
    }
    out
}

fn g2a_edges(perm: &[usize]) -> Vec<(usize, usize)> {
    let n = perm.len();
    let mut ly = vec![-1i64; n];
    let mut edges = Vec::new();
    for t in 0..n {
        let xt = perm[t];
        let mut touched = vec![xt];
        let mut by = -1i64;
        for x in (0..xt).rev() {
            let y = ly[x];
            if y > by {
                by = y;
                let yu = y as usize;
                if perm[yu] < x {
                    edges.push((yu, t));
                }
                touched.push(x);
            }
        }
        let mut byr = -1i64;
        for x in (xt + 1)..n {
            let y = ly[x];
            if y > byr {
                byr = y;
                let yu = y as usize;
                if perm[yu] > x {
                    edges.push((yu, t));
                }
                touched.push(x);
            }
        }
        for &x in &touched {
            ly[x] = t as i64;
        }
    }
    edges
}

fn verify_part1_km_cliques() {
    println!("=== PART 1: EXACT CONSTRUCTIVE K_m CLIQUES IN G_BB_L (m = 3..8) ===");
    for m in 3..=8 {
        let (perm, v_rows) = build_km_exact(m);
        let n = perm.len();
        let (w2, b2b) = w2_and_gbb(&perm);

        // Verify coordinate monotonicity p(v_0) > p(v_1) > ... > p(v_{m-1})
        for i in 0..(m - 1) {
            assert!(
                perm[v_rows[i]] > perm[v_rows[i + 1]],
                "Clique coordinate monotonicity failed at m={}, i={}",
                m,
                i
            );
        }

        // Verify ALL m*(m-1)/2 left-scan T2B edges exist
        let left_edges: BTreeSet<(usize, usize)> = b2b
            .iter()
            .filter(|&&(_, _, is_left)| is_left)
            .map(|&(y, t, _)| (y, t))
            .collect();
        let mut ce = 0usize;
        for a in 0..m {
            for b in (a + 1)..m {
                assert!(
                    left_edges.contains(&(v_rows[a], v_rows[b])),
                    "Missing K_{} edge ({},{})",
                    m,
                    a,
                    b
                );
                ce += 1;
            }
        }
        let target_e = m * (m - 1) / 2;
        assert_eq!(ce, target_e);

        // Verify exact W2(K_m) = m*(m-1)*(m+4) and w2(v_{m-1}) = 2*(m-1)
        let w2_km: usize = v_rows.iter().map(|&r| w2[r]).sum();
        let w2_last = w2[v_rows[m - 1]];
        assert_eq!(w2_km, m * (m - 1) * (m + 4));
        assert_eq!(w2_last, 2 * (m - 1));

        // Verify full-graph G_BB weighted peeling <= 0.5000
        let mut adj = vec![BTreeSet::new(); n];
        for &(y, t, _) in &b2b {
            adj[y].insert(t);
            adj[t].insert(y);
        }
        let mut deg: Vec<usize> = adj.iter().map(|s| s.len()).collect();
        let mut al: Vec<bool> = deg.iter().map(|&d| d > 0).collect();
        let mut rem = al.iter().filter(|&&b| b).count();
        let mut max_peel = 0.0f64;
        while rem > 0 {
            let mut bv = 0;
            let mut br = f64::INFINITY;
            for v in 0..n {
                if al[v] {
                    let r = (deg[v] as f64) / (w2[v].max(1) as f64);
                    if r < br {
                        br = r;
                        bv = v;
                    }
                }
            }
            if br > max_peel {
                max_peel = br;
            }
            al[bv] = false;
            rem -= 1;
            for &u in &adj[bv] {
                if al[u] {
                    deg[u] -= 1;
                }
            }
        }
        assert!(
            max_peel <= 0.5000001,
            "BB_peel exceeded 0.5 on K_{}: {}",
            m,
            max_peel
        );
        if m == 5 {
            assert!(ce > 3 * m - 6, "K_5 must violate planar edge bound");
        }
        if m >= 6 {
            assert!(
                ce > 2 * m,
                "K_{} must violate avg-deg-4 contracted core bound",
                m
            );
        }
        println!(
            "  K_{:<2} (n={:<4}): edges={:>2}/{:<2} | E/V={:.3} | W2(K_m)={:>3} (= m*(m-1)*(m+4)) | w2_last={:>2} | full BB_peel={:.4}",
            m,
            n,
            ce,
            target_e,
            (ce as f64) / (m as f64),
            w2_km,
            w2_last,
            max_peel
        );
    }
}

fn verify_part2_empty_subtree_dichotomy() {
    println!("\n=== PART 2: EXHAUSTIVE EMPTY-SUBTREE FLIP DICHOTOMY (n = 2..8, 46,232 perms) ===");
    let mut total_perms = 0usize;
    let mut total_checks = 0usize;
    let mut w3_eq_3_count = 0usize;

    for n in 2..=8 {
        let mut p2 = 1usize;
        while p2 < n {
            p2 <<= 1;
        }
        let tot = 4 * p2;
        let shifts = [0usize, p2 / 3, (2 * p2) / 3];
        let mut p: Vec<usize> = (0..n).collect();
        loop {
            total_perms += 1;
            let mut w1_per_grid = vec![vec![0usize; n]; 3];
            let mut occupied_per_grid = vec![vec![false; n]; 3];

            for (g, &sh) in shifts.iter().enumerate() {
                let mut last = vec![0u8; 2 * tot];
                let mut seen = vec![false; 2 * tot];
                for t in 0..n {
                    let leaf = tot + p[t] + sh;
                    if t >= 1 {
                        let prev_leaf = tot + p[t - 1] + sh;
                        // Find LCA(prev_leaf, leaf) and the child subtree of LCA containing leaf
                        let mut a = prev_leaf;
                        let mut b = leaf;
                        while (a >> 1) != (b >> 1) {
                            a >>= 1;
                            b >>= 1;
                        }
                        // Now b is the child of LCA containing leaf!
                        let occ = seen[b];
                        occupied_per_grid[g][t] = occ;
                    }
                    let mut idx = leaf;
                    let mut fl = 0usize;
                    while idx > 1 {
                        seen[idx] = true;
                        let side = if (idx & 1) == 0 { 1u8 } else { 2u8 };
                        let par = idx >> 1;
                        if last[par] != 0 && last[par] != side {
                            fl += 1;
                        }
                        last[par] = side;
                        idx = par;
                    }
                    seen[1] = true;
                    w1_per_grid[g][t] = fl;
                }
            }

            for t in 1..n {
                total_checks += 1;
                let mut w3 = 0usize;
                for g in 0..3 {
                    let fl = w1_per_grid[g][t];
                    assert!(fl >= 1, "Base single-grid flip floor violated");
                    if occupied_per_grid[g][t] {
                        assert!(
                            fl >= 2,
                            "Occupied child-subtree failed to force w1_g >= 2"
                        );
                    }
                    w3 += fl;
                }
                if w3 == 3 {
                    w3_eq_3_count += 1;
                    for g in 0..3 {
                        assert!(
                            !occupied_per_grid[g][t],
                            "w3 == 3 must force all 3 child-subtrees empty"
                        );
                    }
                }
            }
            if !next_perm(&mut p) {
                break;
            }
        }
    }
    println!(
        "  Verified {} permutations ({} row-checks, {} w3==3 rows): 0 violations!",
        total_perms, total_checks, w3_eq_3_count
    );
}

fn verify_part3_outstar_and_ghost_catalyst() {
    println!("\n=== PART 3: OUTSTAR REFUTATION & GHOST-CATALYST 3-CORE ACCOUNTING ===");
    for &k in &[8usize, 16, 32, 64, 128] {
        let mut seq: Vec<i64> = Vec::new();
        for j in 1..=k {
            seq.push((j as i64) * 10);
        }
        seq.push(0);
        for j in (1..=k).rev() {
            seq.push((j as i64) * 10 + 5);
        }
        let p = to_perm(&seq);
        let edges = g2a_edges(&p);
        let w3 = w3_per_row(&p);
        let out_k = edges.iter().filter(|&&(y, _)| y == k).count();
        let in_k = edges.iter().filter(|&&(_, t)| t == k).count();
        assert_eq!(out_k, k - 1);
        assert_eq!(in_k, k - 1);
        if k == 128 {
            assert_eq!(out_k, 127);
            assert!(out_k > 7 * w3[k]);
        }
        println!(
            "  OutStar_k{:<3} (n={:<3}): out_deg(y)={:<3}, in_deg(y)={:<3}, w3(y)={:<2}, ratio={:.4}",
            k,
            p.len(),
            out_k,
            in_k,
            w3[k],
            (out_k as f64) / (w3[k] as f64)
        );
    }

    // Ghost-catalyst accounting on BitRev_64..512
    for &n in &[64usize, 128, 256, 512] {
        let bits = n.trailing_zeros();
        let p: Vec<usize> = (0..n)
            .map(|i| i.reverse_bits() >> (usize::BITS - bits))
            .collect();
        let edges = g2a_edges(&p);
        let fw3 = w3_per_row(&p);
        let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
        for &(y, t) in &edges {
            adj[y].push(t);
            adj[t].push(y);
        }
        let mut al = vec![true; n];
        let mut deg: Vec<usize> = adj.iter().map(|v| v.len()).collect();
        loop {
            let mut ch = false;
            for v in 0..n {
                if al[v] && deg[v] < 3 {
                    al[v] = false;
                    ch = true;
                    for &u in &adj[v] {
                        if al[u] {
                            deg[u] -= 1;
                        }
                    }
                }
            }
            if !ch {
                break;
            }
        }
        let verts: Vec<usize> = (0..n).filter(|&v| al[v]).collect();
        let sub_seq: Vec<i64> = verts.iter().map(|&v| p[v] as i64).collect();
        let sub_p = to_perm(&sub_seq);
        let sw3 = w3_per_row(&sub_p);
        let sub_edges = g2a_edges(&sub_p);
        let sub_set: BTreeSet<(usize, usize)> = sub_edges
            .iter()
            .map(|&(y, t)| (verts[y], verts[t]))
            .collect();
        let mut e_full = 0usize;
        let mut e_surv = 0usize;
        for &(y, t) in &edges {
            if al[y] && al[t] {
                e_full += 1;
                if sub_set.contains(&(y, t)) {
                    e_surv += 1;
                }
            }
        }
        let e_ghost = e_full - e_surv;
        let full_w3: usize = verts.iter().map(|&v| fw3[v]).sum();
        let sub_w3: usize = sw3.iter().sum();
        let delta_w3 = full_w3 - sub_w3;
        assert!(
            2 * e_full <= full_w3,
            "2*E_full <= fullW3 violated on BitRev_{}",
            n
        );
        assert!(
            2 * e_surv <= sub_w3,
            "2*E_surv <= subW3 violated on BitRev_{}",
            n
        );
        println!(
            "  BitRev_{:<3} 3-core: E_full={:<4} (surv={}, ghost={}) | fullW3={:<4} (sub={}, delta=+{}) | 2E/fullW3={:.4}",
            n,
            e_full,
            e_surv,
            e_ghost,
            full_w3,
            sub_w3,
            delta_w3,
            (2 * e_full) as f64 / (full_w3 as f64)
        );
    }

    // Reproducible n=48 evolutionary Ghost-Catalyst witness (2*E_full > subW3 yet 2*E_surv <= subW3 & 2*E_ghost <= deltaW3)
    let mut rng: u64 = 0xDEADBEEF12345678;
    let mut nxt = || -> u64 {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };
    let n = 48usize;
    let mut best_p: Vec<usize> = (0..n).collect();
    for i in (1..n).rev() {
        let j = (nxt() as usize) % (i + 1);
        best_p.swap(i, j);
    }
    let eval_sw = |p: &[usize]| -> f64 {
        let edges = g2a_edges(p);
        let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
        for &(y, t) in &edges {
            adj[y].push(t);
            adj[t].push(y);
        }
        let mut al = vec![true; n];
        let mut deg: Vec<usize> = adj.iter().map(|v| v.len()).collect();
        loop {
            let mut ch = false;
            for v in 0..n {
                if al[v] && deg[v] < 3 {
                    al[v] = false;
                    ch = true;
                    for &u in &adj[v] {
                        if al[u] {
                            deg[u] -= 1;
                        }
                    }
                }
            }
            if !ch {
                break;
            }
        }
        let ec = edges.iter().filter(|&&(y, t)| al[y] && al[t]).count();
        if ec == 0 {
            return 0.0;
        }
        let sub_seq: Vec<i64> = (0..n).filter(|&v| al[v]).map(|v| p[v] as i64).collect();
        let sw: usize = w3_per_row(&to_perm(&sub_seq)).iter().sum();
        (2 * ec) as f64 / (sw.max(1) as f64)
    };
    let mut best_sc = eval_sw(&best_p);
    for _ in 0..25_000 {
        let mut c = best_p.clone();
        let a = (nxt() as usize) % n;
        let b = (nxt() as usize) % n;
        c.swap(a, b);
        let s = eval_sw(&c);
        if s >= best_sc {
            best_sc = s;
            best_p = c;
        }
    }
    let edges = g2a_edges(&best_p);
    let fw3 = w3_per_row(&best_p);
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    for &(y, t) in &edges {
        adj[y].push(t);
        adj[t].push(y);
    }
    let mut al = vec![true; n];
    let mut deg: Vec<usize> = adj.iter().map(|v| v.len()).collect();
    loop {
        let mut ch = false;
        for v in 0..n {
            if al[v] && deg[v] < 3 {
                al[v] = false;
                ch = true;
                for &u in &adj[v] {
                    if al[u] {
                        deg[u] -= 1;
                    }
                }
            }
        }
        if !ch {
            break;
        }
    }
    let verts: Vec<usize> = (0..n).filter(|&v| al[v]).collect();
    let sub_seq: Vec<i64> = verts.iter().map(|&v| best_p[v] as i64).collect();
    let sub_p = to_perm(&sub_seq);
    let sw3 = w3_per_row(&sub_p);
    let sub_edges = g2a_edges(&sub_p);
    let sub_set: BTreeSet<(usize, usize)> = sub_edges
        .iter()
        .map(|&(y, t)| (verts[y], verts[t]))
        .collect();
    let mut e_full = 0usize;
    let mut e_surv = 0usize;
    for &(y, t) in &edges {
        if al[y] && al[t] {
            e_full += 1;
            if sub_set.contains(&(y, t)) {
                e_surv += 1;
            }
        }
    }
    let e_ghost = e_full - e_surv;
    let full_w3: usize = verts.iter().map(|&v| fw3[v]).sum();
    let sub_w3: usize = sw3.iter().sum();
    let delta_w3 = full_w3 - sub_w3;
    assert!(2 * e_full > sub_w3, "Expected 2*E_full > subW3 refutation witness");
    assert!(2 * e_surv <= sub_w3, "2*E_surv <= subW3 failed on n=48 witness");
    assert!(2 * e_ghost <= delta_w3, "2*E_ghost <= deltaW3 failed on n=48 witness");
    assert!(2 * e_full <= full_w3, "2*E_full <= fullW3 failed on n=48 witness");
    println!(
        "  EvoSubW3_48 3-core: E_full={} (surv={}, ghost={}) | fullW3={} (sub={}, delta=+{}) | 2E/subW3={:.4} (>1!) | 2E/fullW3={:.4} (<=1!)",
        e_full,
        e_surv,
        e_ghost,
        full_w3,
        sub_w3,
        delta_w3,
        (2 * e_full) as f64 / (sub_w3 as f64),
        (2 * e_full) as f64 / (full_w3 as f64)
    );
}

fn main() {
    verify_part1_km_cliques();
    verify_part2_empty_subtree_dichotomy();
    verify_part3_outstar_and_ghost_catalyst();
    println!("\nALL MODULE 27 PURE-RUST CHECKS PASSED (0 violations).");
}
