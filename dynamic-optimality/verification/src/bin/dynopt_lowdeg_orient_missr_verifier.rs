// Dynamic Optimality — One-Step Low-Degree Flip Orientation & Honest K_{a,2} Right-Miss Separation Verifier
// Zero external crates; compile with: rustc -O -D warnings bst_dynopt_r34_lowdeg_orient_missr_verifier.rs

use std::collections::{BTreeMap, BTreeSet};

fn to_perm(seq: &[i64]) -> Vec<usize> {
    let mut idx: Vec<(i64, usize)> = seq.iter().enumerate().map(|(i, &v)| (v, i)).collect();
    idx.sort();
    let mut p = vec![0usize; seq.len()];
    for (rank, &(_, orig)) in idx.iter().enumerate() {
        p[orig] = rank;
    }
    p
}

fn bit_reversal(n: usize) -> Vec<usize> {
    let bits = n.trailing_zeros();
    (0..n).map(|i| i.reverse_bits() >> (usize::BITS - bits)).collect()
}

fn build_outstar(k: usize) -> Vec<usize> {
    let mut seq = Vec::new();
    seq.push(0i64);
    for i in 0..k {
        seq.push(10000 - (i as i64) * 20);
        seq.push(10000 - (i as i64) * 20 + 5);
    }
    seq.push(20000i64);
    to_perm(&seq)
}

fn build_t2a_v5_farleftp(k: usize, m: usize) -> Vec<usize> {
    let stride = 2 * m + 4;
    let far_pad = 10 * (k + 2) * stride;
    let left_total = far_pad + (k + 2) * stride;
    let xt = left_total + 4;
    let n = xt + 3 * k + 24;
    let mut used = vec![false; n];
    let mut out = Vec::with_capacity(n);
    let mut pu = |x: usize| {
        if x < n && !used[x] {
            used[x] = true;
            out.push(x);
        }
    };
    pu(xt + 1);
    for j in 0..k {
        let base = left_total - (j + 1) * stride;
        let rj = xt + 4 + 2 * (k - j) + 1;
        let rjp = xt + 4 + 2 * (k - j);
        for r in 0..m {
            pu(base + 3 + 2 * r);
        }
        pu(rj);
        pu(rjp);
        pu(far_pad - 2 * j - 2);
    }
    pu(xt + 2);
    pu(xt);
    for x in 0..n {
        pu(x);
    }
    out
}

fn build_b2b_de_v8(k: usize) -> Vec<usize> {
    let stride = 10;
    let left_total = (k + 2) * stride;
    let xt = left_total + 4;
    let w = xt + 1;
    let wp = xt + 3 * k + 16;
    let n = wp + 5 * k + 32;
    let mut used = vec![false; n];
    let mut out = Vec::with_capacity(n);
    let mut pu = |x: usize| {
        if x < n && !used[x] {
            used[x] = true;
            out.push(x);
        }
    };
    pu(w);
    pu(wp);
    for j in 0..k {
        let base = left_total - (j + 1) * stride;
        let (gj, d2, hj, xj, x_blk, x_buf) = (base + 1, base + 2, base + 4, base + 6, base + 7, base + 8);
        let (sj, sjp, qj) = (wp + 4 + 3 * (k - j) + 2, wp + 4 + 3 * (k - j) + 1, wp + 4 + 3 * (k - j));
        let (rl1, rl2, rj) = (xt + 4 + 3 * (k - j) + 2, xt + 4 + 3 * (k - j) + 1, xt + 4 + 3 * (k - j));
        pu(x_buf);
        pu(x_blk);
        pu(rl1);
        pu(rl2);
        pu(sj);
        pu(sjp);
        pu(xj);
        pu(hj);
        pu(d2);
        pu(qj);
        pu(gj);
        pu(rj);
    }
    pu(xt + 2);
    pu(xt);
    for x in 0..n {
        pu(x);
    }
    out
}

fn build_k_kr(k: usize, r: usize) -> Vec<usize> {
    let p_area = k + 4;
    let zone_w = 2 * k + 8;
    let n = p_area + r * zone_w + 2 * k + 16;
    let mut used = vec![false; n];
    let mut out = Vec::with_capacity(n);
    let mut pu = |x: usize| {
        if x < n && !used[x] {
            used[x] = true;
            out.push(x);
        }
    };
    for j in 0..k {
        for z in 0..r {
            let zb = p_area + z * zone_w;
            pu(zb + 2 * j + 2);
        }
        pu(p_area - 1 - j);
    }
    for z in 0..r {
        let zb = p_area + z * zone_w;
        pu(zb + zone_w - 2);
    }
    for x in 0..n {
        pu(x);
    }
    out
}

fn build_kab_de_sealed(a: usize, b: usize, reversed: bool) -> Vec<usize> {
    let slot_w = 10i64;
    let blk_w = (3 * a as i64 + 6) * slot_w;
    let base_blk = |j: usize| -> i64 { ((b - j) as i64) * blk_w };
    let base_lsa = |j: usize, i: usize| -> i64 { base_blk(j) + (2 * i as i64 + 1) * slot_w };
    let base_lsb = |j: usize, i: usize| -> i64 { base_blk(j) + (2 * i as i64 + 2) * slot_w };
    let base_slot = |j: usize, i: usize| -> i64 {
        let idx = if reversed { i } else { a - 1 - i };
        base_blk(j) + (2 * a as i64 + 2 + idx as i64) * slot_w
    };
    let pv = |j: usize| -> i64 { base_blk(j) + (3 * a as i64 + 3) * slot_w };
    let w_elev: i64 = pv(0) + 100;
    let total_steps = 4 * a * b + 4 * a + 20;
    let wp_elev: i64 = w_elev + (total_steps as i64) * 10 + 1000;
    let mut seq = Vec::new();
    let mut r_cur = wp_elev - 10;
    let mut q_cur = wp_elev + (total_steps as i64) * 50 + 1000;
    seq.push(w_elev);
    seq.push(wp_elev);
    let emit_slot = |seq: &mut Vec<i64>, q_cur: &mut i64, sb: i64| {
        let (xj, hj2, hj, d2, gj) = (sb + 6, sb + 5, sb + 4, sb + 2, sb + 1);
        seq.push(xj);
        seq.push(hj);
        let ss = *q_cur;
        *q_cur -= 2;
        seq.push(ss);
        seq.push(hj2);
        seq.push(d2);
        let qj = *q_cur;
        *q_cur -= 2;
        seq.push(qj);
        seq.push(gj);
    };
    for i in 0..a {
        let s1 = q_cur;
        q_cur -= 2;
        seq.push(s1);
        let s2 = q_cur;
        q_cur -= 2;
        seq.push(s2);
        for j in 0..b {
            emit_slot(&mut seq, &mut q_cur, base_slot(j, i));
            emit_slot(&mut seq, &mut q_cur, base_lsb(j, i));
            emit_slot(&mut seq, &mut q_cur, base_lsa(j, i));
        }
        let ri = r_cur;
        r_cur -= 2;
        seq.push(ri);
    }
    for j in 0..b {
        seq.push(pv(j));
    }
    to_perm(&seq)
}

struct FlipStats {
    n_edges: usize,
    load_tb: usize,
    load_ge: usize,
    degen: usize,
    core3_v: usize,
    hub_degen: usize,
    peel_rounds: usize,
    deep_lca_load: usize,
}

fn analyze_edges(nv: usize, edges: &[(usize, usize)], node_id: &[usize]) -> FlipStats {
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); nv];
    let mut deg = vec![0usize; nv];
    let mut load_tb = vec![0usize; nv];
    let mut load_ge = vec![0usize; nv];
    let mut deep_lca = vec![0usize; nv];
    for &(u, v) in edges {
        adj[u].push(v);
        adj[v].push(u);
        deg[u] += 1;
        deg[v] += 1;
    }
    for &(u, v) in edges {
        if (deg[u], u) < (deg[v], v) {
            load_tb[u] += 1;
        } else {
            load_tb[v] += 1;
        }
        if deg[v] >= deg[u] {
            load_ge[u] += 1;
        }
        if deg[u] >= deg[v] {
            load_ge[v] += 1;
        }
        // Higher heap index = deeper tree node in the complete binary tree
        if node_id[u] > node_id[v] || (node_id[u] == node_id[v] && u < v) {
            deep_lca[u] += 1;
        } else {
            deep_lca[v] += 1;
        }
    }

    // Exact degeneracy
    let mut rem_deg = deg.clone();
    let mut removed = vec![false; nv];
    let mut degen = 0usize;
    let mut active = 0usize;
    for i in 0..nv {
        if deg[i] > 0 {
            active += 1;
        } else {
            removed[i] = true;
        }
    }
    let mut left = active;
    while left > 0 {
        let mut best_d = usize::MAX;
        let mut best_v = 0;
        for v in 0..nv {
            if !removed[v] && rem_deg[v] < best_d {
                best_d = rem_deg[v];
                best_v = v;
            }
        }
        degen = degen.max(best_d);
        removed[best_v] = true;
        left -= 1;
        for &w in &adj[best_v] {
            if !removed[w] {
                rem_deg[w] -= 1;
            }
        }
    }

    // Parallel wave-peeling (peel all vertices with current deg <= 2 per round)
    let mut pdeg = deg.clone();
    let mut prem = vec![false; nv];
    let mut pleft = 0usize;
    for i in 0..nv {
        if deg[i] > 0 {
            pleft += 1;
        } else {
            prem[i] = true;
        }
    }
    let mut peel_rounds = 0usize;
    while pleft > 0 {
        let wave: Vec<usize> = (0..nv).filter(|&v| !prem[v] && pdeg[v] <= 2).collect();
        if wave.is_empty() {
            break;
        }
        peel_rounds += 1;
        for &v in &wave {
            prem[v] = true;
            pleft -= 1;
        }
        for &v in &wave {
            for &w in &adj[v] {
                if !prem[w] {
                    pdeg[w] -= 1;
                }
            }
        }
    }
    let core3_v = pleft;

    // Hub subgraph H[deg >= 3] degeneracy
    let is_hub: Vec<bool> = (0..nv).map(|v| deg[v] >= 3).collect();
    let mut hdeg = vec![0usize; nv];
    let mut hrem = vec![true; nv];
    let mut hleft = 0usize;
    for &(u, v) in edges {
        if is_hub[u] && is_hub[v] {
            hdeg[u] += 1;
            hdeg[v] += 1;
        }
    }
    for v in 0..nv {
        if is_hub[v] && hdeg[v] > 0 {
            hrem[v] = false;
            hleft += 1;
        }
    }
    let mut hub_degen = 0usize;
    while hleft > 0 {
        let mut bd = usize::MAX;
        let mut bv = 0;
        for v in 0..nv {
            if !hrem[v] && hdeg[v] < bd {
                bd = hdeg[v];
                bv = v;
            }
        }
        hub_degen = hub_degen.max(bd);
        hrem[bv] = true;
        hleft -= 1;
        for &w in &adj[bv] {
            if !hrem[w] {
                hdeg[w] -= 1;
            }
        }
    }

    FlipStats {
        n_edges: edges.len(),
        load_tb: load_tb.into_iter().max().unwrap_or(0),
        load_ge: load_ge.into_iter().max().unwrap_or(0),
        degen,
        core3_v,
        hub_degen,
        peel_rounds,
        deep_lca_load: deep_lca.into_iter().max().unwrap_or(0),
    }
}

fn eval_single_grid(perm: &[usize], sh_mode: usize) -> (FlipStats, FlipStats, FlipStats) {
    let n = perm.len();
    let mut p2 = 1usize;
    while p2 < n {
        p2 <<= 1;
    }
    let tot = 4 * p2;
    let sh = match sh_mode {
        0 => 0,
        1 => p2 / 3,
        _ => (2 * p2) / 3,
    };
    let mut flip_set: BTreeSet<(usize, usize)> = BTreeSet::new();
    let mut last = vec![0u8; 2 * tot];
    for t in 0..n {
        let mut idx = tot + perm[t] + sh;
        while idx > 1 {
            let s = if (idx & 1) == 0 { 1 } else { 2 };
            let pr = idx >> 1;
            if last[pr] != 0 && last[pr] != s {
                flip_set.insert((pr, t));
            }
            last[pr] = s;
            idx = pr;
        }
    }
    let mut ly = vec![-1i64; n];
    let mut el = Vec::new();
    let mut er = Vec::new();
    for t in 0..n {
        let xt = perm[t];
        let mut touched = vec![xt];
        let mut by = -1i64;
        for x in (0..xt).rev() {
            let y = ly[x];
            if y > by {
                by = y;
                if perm[y as usize] < x {
                    el.push((y as usize, t, x));
                }
                touched.push(x);
            }
        }
        let mut byr = -1i64;
        for x in (xt + 1)..n {
            let y = ly[x];
            if y > byr {
                byr = y;
                if perm[y as usize] > x {
                    er.push((y as usize, t, x));
                }
                touched.push(x);
            }
        }
        for &x in &touched {
            ly[x] = t as i64;
        }
    }
    let lca_of = |a_pos: usize, b_pos: usize| -> usize {
        let mut a = tot + a_pos + sh;
        let mut b = tot + b_pos + sh;
        while a != b {
            a >>= 1;
            b >>= 1;
        }
        a
    };
    let mut vmap: BTreeMap<(usize, usize), usize> = BTreeMap::new();
    let mut node_id: Vec<usize> = Vec::new();
    let mut map_e = |es: &[(usize, usize, usize)]| -> Vec<(usize, usize)> {
        let mut out = Vec::with_capacity(es.len());
        for &(y, t, x) in es {
            let wt = lca_of(x, perm[t]);
            let mut cur = (tot + perm[t] + sh) >> 1;
            let mut lt = 0usize;
            loop {
                if flip_set.contains(&(cur, t)) {
                    lt = cur;
                }
                if cur == wt || cur <= 1 {
                    break;
                }
                cur >>= 1;
            }
            let wy = lca_of(perm[y], x);
            let mut cy = (tot + perm[y] + sh) >> 1;
            let mut lyn = 0usize;
            loop {
                if flip_set.contains(&(cy, y)) {
                    lyn = cy;
                }
                if cy == wy || cy <= 1 {
                    break;
                }
                cy >>= 1;
            }
            let u = *vmap.entry((lyn, y)).or_insert_with(|| {
                let id = node_id.len();
                node_id.push(lyn);
                id
            });
            let v = *vmap.entry((lt, t)).or_insert_with(|| {
                let id = node_id.len();
                node_id.push(lt);
                id
            });
            out.push((u, v));
        }
        out
    };
    let gl = map_e(&el);
    let gr = map_e(&er);
    let mut gall = gl.clone();
    gall.extend_from_slice(&gr);
    let nv = node_id.len();
    (
        analyze_edges(nv, &gl, &node_id),
        analyze_edges(nv, &gr, &node_id),
        analyze_edges(nv, &gall, &node_id),
    )
}

fn eval_ka2_summary(c: &[usize]) -> (usize, usize, usize, usize, usize, usize, usize, i64, bool) {
    let n = c.len();
    let mut ly = vec![-1i64; n];
    let mut tp = vec![0u8; n];
    let mut in_map: Vec<BTreeMap<usize, usize>> = vec![BTreeMap::new(); n];
    let mut snap_ly: Vec<Vec<i64>> = Vec::with_capacity(n);
    for t in 0..n {
        let xt = c[t];
        let mut touched = vec![(xt, 0u8)];
        let mut by = -1i64;
        for x in (0..xt).rev() {
            let y = ly[x];
            if y > by {
                by = y;
                let yu = y as usize;
                let px = c[yu];
                let ntp = if px == x {
                    1
                } else if px < x {
                    2
                } else {
                    if tp[x] == 3 {
                        in_map[t].insert(yu, x);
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
                let px = c[yu];
                let ntp = if px == x { 1 } else if px > x { 2 } else { 3 };
                touched.push((x, ntp));
            }
        }
        for &(x, ntp) in &touched {
            ly[x] = t as i64;
            tp[x] = ntp;
        }
        snap_ly.push(ly.clone());
    }
    let mut max_a = 0usize;
    let mut w2_at_max_a = 0usize;
    let mut miss_l = 0usize;
    let mut ml_shield_viol = 0usize;
    let mut miss_r = 0usize;
    let mut mr_shield_viol = 0usize;
    let mut max_mr_pair = 0usize;
    let mut min_w2_minus_a = 999i64;
    let mut any_w2_below_2a = false;
    for v1 in 0..n {
        if in_map[v1].len() < 2 {
            continue;
        }
        let pv1 = c[v1];
        let mut lo: Option<usize> = None;
        let mut hi: Option<usize> = None;
        let mut ls: Option<bool> = None;
        let mut w2 = 0usize;
        for s in (0..v1).rev() {
            let xs = c[s];
            if xs < pv1 {
                if lo.map_or(true, |q| xs > q) {
                    lo = Some(xs);
                    if ls == Some(true) {
                        w2 += 1;
                    }
                    ls = Some(false);
                }
            } else if hi.map_or(true, |q| xs < q) {
                hi = Some(xs);
                if ls == Some(false) {
                    w2 += 1;
                }
                ls = Some(true);
            }
        }
        for v0 in 0..n {
            if c[v0] <= pv1 || in_map[v0].len() < 2 {
                continue;
            }
            let common: Vec<usize> = in_map[v1]
                .keys()
                .filter(|u| in_map[v0].contains_key(u))
                .cloned()
                .collect();
            let a = common.len();
            if a < 2 {
                continue;
            }
            if a > max_a {
                max_a = a;
                w2_at_max_a = w2;
            }
            if a >= 3 && w2 < 2 * a {
                any_w2_below_2a = true;
            }
            min_w2_minus_a = min_w2_minus_a.min((w2 as i64) - (a as i64));
            let mut mr_p = 0usize;
            for idx in 1..a {
                let (um, ui) = (common[idx - 1], common[idx]);
                let xi = in_map[v1][&ui];
                let mut max_l: Option<usize> = None;
                let mut l_i = n;
                for s in (ui + 1)..v1 {
                    if c[s] < pv1 {
                        max_l = Some(max_l.map_or(c[s], |q| q.max(c[s])));
                    } else {
                        l_i = l_i.min(c[s]);
                    }
                }
                let mut m_l: Option<usize> = None;
                for s in (um + 1)..=ui {
                    if c[s] < pv1 {
                        m_l = Some(m_l.map_or(c[s], |q| q.max(c[s])));
                    }
                }
                if m_l.map_or(true, |m| max_l.map_or(false, |mx| m <= mx)) {
                    miss_l += 1;
                }
                if let Some(m) = m_l {
                    if m + 1 < xi {
                        for col in (m + 1)..xi {
                            if snap_ly[ui][col] >= ui as i64 {
                                ml_shield_viol += 1;
                                break;
                            }
                        }
                    }
                }
                let mut m_r: Option<usize> = None;
                for s in (um + 1)..=ui {
                    if c[s] > pv1 {
                        m_r = Some(m_r.map_or(c[s], |q| q.min(c[s])));
                    }
                }
                if let Some(mr_val) = m_r {
                    if pv1 + 1 < mr_val
                        && ((pv1 + 1)..mr_val).any(|col| snap_ly[ui][col] >= ui as i64)
                    {
                        mr_shield_viol += 1;
                    }
                    if mr_val >= l_i {
                        miss_r += 1;
                        mr_p += 1;
                    }
                } else {
                    miss_r += 1;
                    mr_p += 1;
                }
            }
            max_mr_pair = max_mr_pair.max(mr_p);
        }
    }
    (
        max_a,
        w2_at_max_a,
        miss_l,
        ml_shield_viol,
        miss_r,
        mr_shield_viol,
        max_mr_pair,
        min_w2_minus_a,
        any_w2_below_2a,
    )
}

fn main() {
    println!("=== SUITE 1: STRUCTURED & EXHAUSTIVE 7! SINGLE-GRID LOW-DEGREE ORIENTATION ===");
    let structured: Vec<(&str, Vec<usize>)> = vec![
        ("BitRev_256", bit_reversal(256)),
        ("BitRev_1024", bit_reversal(1024)),
        ("BitRev_2048", bit_reversal(2048)),
        ("OutStar_k128", build_outstar(128)),
        ("FarLeftP_k32", build_t2a_v5_farleftp(32, 4)),
        ("B2B_DE_k64", build_b2b_de_v8(64)),
        ("K_kr_32_32", build_k_kr(32, 32)),
    ];
    for (name, p) in &structured {
        for g in 0..3 {
            let (sl, sr, _sa) = eval_single_grid(p, g);
            assert!(sl.load_tb <= 2, "{} g={} H_L load_tb={} > 2", name, g, sl.load_tb);
            assert!(sr.load_tb <= 2, "{} g={} H_R load_tb={} > 2", name, g, sr.load_tb);
            assert_eq!(sl.core3_v, 0, "{} g={} H_L core3_v != 0", name, g);
            assert_eq!(sr.core3_v, 0, "{} g={} H_R core3_v != 0", name, g);
            assert!(sl.degen <= 2 && sr.degen <= 2, "{} g={} degen > 2", name, g);
            assert!(sl.peel_rounds <= 3 && sr.peel_rounds <= 3, "{} g={} peel_rounds > 3", name, g);
            if g == 0 {
                println!(
                    "  {:<13} g=0 | H_L(E={:<4} tb={} ge={} deg={} rds={} dl={:<2}) | H_R(E={:<4} tb={} deg={} rds={} dl={:<2})",
                    name, sl.n_edges, sl.load_tb, sl.load_ge, sl.degen, sl.peel_rounds, sl.deep_lca_load,
                    sr.n_edges, sr.load_tb, sr.degen, sr.peel_rounds, sr.deep_lca_load
                );
            }
            if *name == "FarLeftP_k32" && g == 0 {
                assert!(sl.deep_lca_load >= 32, "Expected FarLeftP_k32 deep_lca_load >= 32");
            }
            if *name == "B2B_DE_k64" && g == 0 {
                assert!(sl.deep_lca_load <= 2, "Expected B2B_DE_k64 deep_lca_load <= 2");
            }
        }
    }

    // Exhaustive 7! x 3g = 15,120 grids
    let mut p7: Vec<usize> = (0..7).collect();
    let (mut e7_ltb, mut e7_lge, mut e7_atb, mut e7_age, mut grids7) = (0, 0, 0, 0, 0);
    loop {
        for g in 0..3 {
            let (sl, _sr, sa) = eval_single_grid(&p7, g);
            e7_ltb = e7_ltb.max(sl.load_tb);
            e7_lge = e7_lge.max(sl.load_ge);
            e7_atb = e7_atb.max(sa.load_tb);
            e7_age = e7_age.max(sa.load_ge);
            assert_eq!(sl.core3_v, 0);
            grids7 += 1;
        }
        let mut i = 6usize;
        while i > 0 && p7[i - 1] >= p7[i] {
            i -= 1;
        }
        if i == 0 {
            break;
        }
        let mut j = 6usize;
        while p7[j] <= p7[i - 1] {
            j -= 1;
        }
        p7.swap(i - 1, j);
        p7[i..].reverse();
    }
    assert_eq!(grids7, 15_120);
    assert!(e7_ltb <= 1 && e7_lge <= 1 && e7_atb <= 2 && e7_age <= 2);
    println!(
        "  Exhaustive 7! x 3g ({} grids): H_L(tb<={}, ge<={}) | H_all(tb<={}, ge<={})",
        grids7, e7_ltb, e7_lge, e7_atb, e7_age
    );

    println!("\n=== SUITE 2: DIRECT EVOLUTIONARY LOW-DEGREE & HUB-GRADIENT STRESS-TEST ===");
    let mut rng: u64 = 0x5555666677778888;
    let mut nxt = || -> u64 {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };
    for &n in &[48usize, 64, 96] {
        let mut bp: Vec<usize> = (0..n).collect();
        for i in (1..n).rev() {
            let j = (nxt() as usize) % (i + 1);
            bp.swap(i, j);
        }
        let (mut bl, _, mut ba) = eval_single_grid(&bp, 0);
        let steps = if n <= 64 { 2000 } else { 1000 };
        for _ in 0..steps {
            let mut c = bp.clone();
            let i = (nxt() as usize) % n;
            let j = (nxt() as usize) % n;
            c.swap(i, j);
            let (sl, _, sa) = eval_single_grid(&c, 0);
            assert!(sl.load_tb <= 3 && sl.load_ge <= 3, "EvoLowDeg H_L exceeded 3!");
            assert!(sa.load_tb <= 5 && sa.load_ge <= 5, "EvoLowDeg H_all exceeded 5!");
            assert_eq!(sl.core3_v, 0, "EvoLowDeg found 3-core in H_0^(L)!");
            assert!(sl.degen <= 2 && sl.hub_degen <= 2 && sl.peel_rounds <= 3);
            let s_new = sl.load_tb * 10000 + sl.load_ge * 100 + sa.load_tb * 10 + sa.load_ge;
            let s_old = bl.load_tb * 10000 + bl.load_ge * 100 + ba.load_tb * 10 + ba.load_ge;
            if s_new >= s_old {
                bl = sl;
                ba = sa;
                bp = c;
            }
        }
        println!(
            "  EvoLowDeg n={:<2} ({} steps): H_L(tb={}, ge={}, deg={}, rds={}) | H_all(tb={}, ge={})",
            n, steps, bl.load_tb, bl.load_ge, bl.degen, bl.peel_rounds, ba.load_tb, ba.load_ge
        );
    }

    println!("\n=== SUITE 3: CONSTRUCTIVE FWD_SEALED VS REV_SEALED K_{{a,3}} COLLAPSE ===");
    for &a in &[3usize, 4, 5, 6, 8] {
        let pf = build_kab_de_sealed(a, 3, false);
        let pr = build_kab_de_sealed(a, 3, true);
        let (fa, fw2, fml, fms, fmr, _, _, _, _) = eval_ka2_summary(&pf);
        let (ra, _, _, _, _, _, _, _, _) = eval_ka2_summary(&pr);
        assert_eq!(fa, a, "FWD_SEALED expected max_a == {}", a);
        assert_eq!(fw2, 2 * a, "FWD_SEALED expected w2 == 2a");
        assert_eq!(fml, 0);
        assert_eq!(fms, 0);
        assert_eq!(fmr, 0);
        assert_eq!(ra, 0, "REV_SEALED expected max_a == 0");
        println!(
            "  K_{{{},3}} | FWD_SEALED: max_a={}, w2={} (2a={}) | REV_SEALED: max_a={}",
            a, fa, fw2, 2 * a, ra
        );
    }

    println!("\n=== SUITE 4: HONEST K_{{4,3}} M_R / miss_R / w2 < 2a SEPARATION & w2 >= a RESILIENCE ===");
    let mut p = build_kab_de_sealed(4, 3, false);
    let n = p.len();
    let mut tot_miss_l = 0usize;
    let mut tot_ml_sh = 0usize;
    let mut tot_miss_r = 0usize;
    let mut tot_mr_sh = 0usize;
    let mut max_mr_pair = 0usize;
    let mut min_w2_minus_a = 999i64;
    let mut saw_w2_below_2a = false;
    let mut best_diff = 999i64;
    let mut rng2: u64 = 0x42424242DEADBEEF;
    let mut nxt2 = || -> u64 {
        rng2 ^= rng2 << 13;
        rng2 ^= rng2 >> 7;
        rng2 ^= rng2 << 17;
        rng2
    };
    for _ in 0..2500 {
        let mut c = p.clone();
        let i = (nxt2() as usize) % n;
        let j = (nxt2() as usize) % n;
        c.swap(i, j);
        let (ma, _w2_ma, ml, msh, mr, mrsh, mrp, diff, below_2a) = eval_ka2_summary(&c);
        tot_miss_l += ml;
        tot_ml_sh += msh;
        tot_miss_r += mr;
        tot_mr_sh += mrsh;
        max_mr_pair = max_mr_pair.max(mrp);
        if ma >= 2 {
            min_w2_minus_a = min_w2_minus_a.min(diff);
            if below_2a {
                saw_w2_below_2a = true;
            }
        }
        if ma >= 4 && (mr > 0 || mrsh > 0 || diff <= best_diff || (nxt2() & 3) == 0) {
            best_diff = best_diff.min(diff);
            p = c;
        }
    }
    assert_eq!(tot_miss_l, 0, "miss_L must remain 0!");
    assert_eq!(tot_ml_sh, 0, "M_L-Shield must remain 0!");
    assert!(tot_mr_sh > 0, "Expected honest M_R-Shield > 0 refutation!");
    assert!(tot_miss_r > 0, "Expected honest miss_R > 0 refutation!");
    assert!(saw_w2_below_2a, "Expected honest w2 < 2a refutation!");
    assert!(max_mr_pair <= 1, "max_miss_R/pair exceeded 1!");
    assert!(min_w2_minus_a >= 1, "w2(v1) < a violated!");
    println!(
        "  Evo K_{{4,3}} (2,500 steps): miss_L={}, M_L_shield_viol={}, honest_M_R_shield={}, honest_miss_R={}, w2<2a_witnessed={}, max_miss_R/pair={}, min(w2-a)={:+}",
        tot_miss_l, tot_ml_sh, tot_mr_sh, tot_miss_r, saw_w2_below_2a, max_mr_pair, min_w2_minus_a
    );
    println!("\nALL MODULE 34 VERIFICATION ASSERTIONS PASSED (0 FAILURES).");
}
