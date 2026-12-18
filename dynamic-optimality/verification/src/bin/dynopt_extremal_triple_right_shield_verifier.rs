// Dynamic Optimality — Single-Tree Extremal-Triple Flip Peeling & Unconditional K_{a,2} Right-Killer Shield Verifier
// Zero external crates; compile with: rustc -O -D warnings bst_dynopt_r35_extremal_triple_right_shield_verifier.rs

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

fn build_kab_de_sealed(a: usize, b: usize, unshielded_killer: bool) -> Vec<usize> {
    let slot_w = 10i64;
    let blk_w = (3 * a as i64 + 10) * slot_w;
    let base_blk = |j: usize| -> i64 { ((b - j) as i64) * blk_w };
    let base_lsa = |j: usize, i: usize| -> i64 { base_blk(j) + (2 * i as i64 + 1) * slot_w };
    let base_lsb = |j: usize, i: usize| -> i64 { base_blk(j) + (2 * i as i64 + 2) * slot_w };
    let base_slot = |j: usize, i: usize| -> i64 {
        base_blk(j) + (2 * a as i64 + 2 + (a - 1 - i) as i64) * slot_w
    };
    let pv = |j: usize| -> i64 { base_blk(j) + (3 * a as i64 + 3) * slot_w };
    let w_elev: i64 = pv(0) + 100;
    let total_steps = 4 * a * b + 6 * a + 40;
    let wp_elev: i64 = w_elev + (total_steps as i64) * 10 + 1000;
    let mut seq = Vec::new();
    let mut r_cur = wp_elev - 10;
    let mut q_cur = wp_elev + (total_steps as i64) * 50 + 1000;
    seq.push(w_elev);
    seq.push(wp_elev);
    if unshielded_killer {
        for j in 0..b {
            seq.push(pv(j) + 1);
        }
    }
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
    if unshielded_killer {
        for j in 1..b {
            seq.push(pv(j) + 2);
        }
    }
    for j in 0..b {
        seq.push(pv(j));
    }
    to_perm(&seq)
}

// scan_mode: 0 = H_L, 1 = H_R, 2 = combined H_g
// Returns (deep_only, shal_only, tx_quad, t_shal, t_deep, x_deep, all6)
fn eval_extremal_core(perm: &[usize], sh_mode: usize, scan_mode: usize) -> [usize; 7] {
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
    let mut es = Vec::new();
    for t in 0..n {
        let xt = perm[t];
        let mut touched = vec![xt];
        let mut by = -1i64;
        for x in (0..xt).rev() {
            let y = ly[x];
            if y > by {
                by = y;
                if (scan_mode == 0 || scan_mode == 2) && perm[y as usize] < x {
                    es.push((y as usize, t, x));
                }
                touched.push(x);
            }
        }
        let mut byr = -1i64;
        for x in (xt + 1)..n {
            let y = ly[x];
            if y > byr {
                byr = y;
                if (scan_mode == 1 || scan_mode == 2) && perm[y as usize] > x {
                    es.push((y as usize, t, x));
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
    let mut vinfo: Vec<(usize, usize, usize)> = Vec::new();
    let mut edges = Vec::new();
    for &(y, t, x) in &es {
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
            let id = vinfo.len();
            vinfo.push((lyn, y, perm[y]));
            id
        });
        let v = *vmap.entry((lt, t)).or_insert_with(|| {
            let id = vinfo.len();
            vinfo.push((lt, t, perm[t]));
            id
        });
        edges.push((u, v));
    }
    let nv = vinfo.len();
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); nv];
    for &(u, v) in &edges {
        adj[u].push(v);
        adj[v].push(u);
    }
    let leaf_cap = if scan_mode == 2 { 2usize } else { 1usize };
    let mut out = [0usize; 7];
    for mode in 0..7 {
        let mut deg: Vec<usize> = adj.iter().map(|a| a.len()).collect();
        let mut alive: Vec<bool> = (0..nv).map(|u| deg[u] > 0).collect();
        let mut max_d = 0usize;
        loop {
            loop {
                let mut ch = false;
                for u in 0..nv {
                    if alive[u] && deg[u] <= leaf_cap {
                        max_d = max_d.max(deg[u]);
                        alive[u] = false;
                        ch = true;
                        for &w in &adj[u] {
                            if alive[w] {
                                deg[w] -= 1;
                            }
                        }
                    }
                }
                if !ch {
                    break;
                }
            }
            let mut vis = vec![false; nv];
            let mut found = false;
            for start in 0..nv {
                if !alive[start] || vis[start] {
                    continue;
                }
                found = true;
                let mut comp = Vec::new();
                let mut q = vec![start];
                vis[start] = true;
                while let Some(u) = q.pop() {
                    comp.push(u);
                    for &w in &adj[u] {
                        if alive[w] && !vis[w] {
                            vis[w] = true;
                            q.push(w);
                        }
                    }
                }
                let v_mint = *comp.iter().min_by_key(|&&u| (vinfo[u].1, vinfo[u].0)).unwrap();
                let v_maxt = *comp.iter().max_by_key(|&&u| (vinfo[u].1, vinfo[u].0)).unwrap();
                let v_minx = *comp.iter().min_by_key(|&&u| (vinfo[u].2, vinfo[u].0)).unwrap();
                let v_maxx = *comp.iter().max_by_key(|&&u| (vinfo[u].2, vinfo[u].0)).unwrap();
                let v_deep = *comp.iter().max_by_key(|&&u| (vinfo[u].0, vinfo[u].1)).unwrap();
                let v_shal = *comp.iter().min_by_key(|&&u| (vinfo[u].0, vinfo[u].1)).unwrap();
                let cands: Vec<usize> = match mode {
                    0 => vec![v_deep],
                    1 => vec![v_shal],
                    2 => vec![v_mint, v_maxt, v_minx, v_maxx],
                    3 => vec![v_mint, v_maxt, v_shal],
                    4 => vec![v_mint, v_maxt, v_deep],
                    5 => vec![v_minx, v_maxx, v_deep],
                    _ => vec![v_mint, v_maxt, v_minx, v_maxx, v_deep, v_shal],
                };
                let chosen = *cands.iter().min_by_key(|&&u| deg[u]).unwrap();
                max_d = max_d.max(deg[chosen]);
                alive[chosen] = false;
                for &w in &adj[chosen] {
                    if alive[w] {
                        deg[w] -= 1;
                    }
                }
            }
            if !found {
                break;
            }
        }
        out[mode] = max_d;
    }
    out
}

fn main() {
    println!("=== SUITE 1: STRUCTURED & EXHAUSTIVE 7! 2-CORE EXTREMAL-TRIPLE VERIFICATION ===");
    let structured: Vec<(&str, Vec<usize>, usize)> = vec![
        ("BitRev_512 H_L", bit_reversal(512), 0),
        ("BitRev_1024 H_L", bit_reversal(1024), 0),
        ("BitRev_2048 H_L", bit_reversal(2048), 0),
        ("K_kr_32_32 H_L", build_k_kr(32, 32), 0),
        ("K_kr_32_32 H_R", build_k_kr(32, 32), 1),
        ("B2B_DE_k64 H_L", build_b2b_de_v8(64), 0),
        ("FarLeftP_k32 H_L", build_t2a_v5_farleftp(32, 4), 0),
    ];
    for (name, p, sm) in &structured {
        let mut mx = [0usize; 7];
        for g in 0..3 {
            let r = eval_extremal_core(p, g, *sm);
            for k in 0..7 {
                mx[k] = mx[k].max(r[k]);
            }
        }
        assert!(mx[4] <= 2, "{} t+deep={} > 2", name, mx[4]);
        assert!(mx[5] <= 2, "{} x+deep={} > 2", name, mx[5]);
        assert!(mx[6] <= 2, "{} all6={} > 2", name, mx[6]);
        if *name == "K_kr_32_32 H_R" {
            assert!(mx[0] >= 13 && mx[1] >= 22, "Expected K_kr H_R deep>=13, shal>=22");
        }
        println!(
            "  {:<16} (3g max): deep={:<2} shal={:<2} txQuad={} t+shal={} | t+deep={} x+deep={} all6={}",
            name, mx[0], mx[1], mx[2], mx[3], mx[4], mx[5], mx[6]
        );
    }

    // Exhaustive 7! x 3g = 15,120 grids
    let mut p7: Vec<usize> = (0..7).collect();
    let (mut e7_td, mut e7_xd, mut e7_a6, mut grids7) = (0, 0, 0, 0);
    loop {
        for g in 0..3 {
            let r = eval_extremal_core(&p7, g, 0);
            e7_td = e7_td.max(r[4]);
            e7_xd = e7_xd.max(r[5]);
            e7_a6 = e7_a6.max(r[6]);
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
    assert!(e7_td <= 1 && e7_xd <= 1 && e7_a6 <= 1);
    println!(
        "  Exhaustive 7! x 3g ({} grids): t+deep<={}, x+deep<={}, all6<={}",
        grids7, e7_td, e7_xd, e7_a6
    );

    println!("\n=== SUITE 2: ADVERSARIAL 2-SWAP EVOLUTION ON H_0^(L) 2-CORES & COMBINED H_0 3-CORES ===");
    let mut rng: u64 = 0x3141592653589793;
    let mut nxt = || -> u64 {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };
    let mut saw_smaller_fail = false;
    for &n in &[48usize, 64, 96] {
        let mut mx_l = [0usize; 7];
        let mut mx_all = [0usize; 7];
        for restart in 0..4 {
            let mut bp: Vec<usize> = (0..n).collect();
            for i in (1..n).rev() {
                let j = (nxt() as usize) % (i + 1);
                bp.swap(i, j);
            }
            let mut br = eval_extremal_core(&bp, 0, 0);
            let steps = if n <= 64 { 1200 } else { 600 };
            for _ in 0..steps {
                let mut c = bp.clone();
                let swaps = if (nxt() & 3) == 0 { 2 } else { 1 };
                for _ in 0..swaps {
                    let i = (nxt() as usize) % n;
                    let j = (nxt() as usize) % n;
                    c.swap(i, j);
                }
                let r = eval_extremal_core(&c, 0, 0);
                assert!(r[4] <= 2 && r[5] <= 2 && r[6] <= 2, "H_0^(L) extremal triple exceeded 2!");
                if r[2] >= 3 || r[3] >= 3 {
                    saw_smaller_fail = true;
                }
                let sc_n = r[4] * 10000 + r[5] * 1000 + r[2] * 100 + r[3] * 10 + r[0];
                let sc_o = br[4] * 10000 + br[5] * 1000 + br[2] * 100 + br[3] * 10 + br[0];
                if sc_n >= sc_o || (restart == 3 && (nxt() & 31) == 0) {
                    br = r;
                    bp = c;
                }
                for k in 0..7 {
                    mx_l[k] = mx_l[k].max(r[k]);
                }
            }
            // Check combined H_0 3-core extremal triple on evolved & random perms
            let ra = eval_extremal_core(&bp, 0, 2);
            assert!(ra[4] <= 3 && ra[5] <= 3 && ra[6] <= 3, "Combined H_0 extremal triple exceeded 3!");
            for k in 0..7 {
                mx_all[k] = mx_all[k].max(ra[k]);
            }
        }
        println!(
            "  EvoExt n={:<2}: H_0^(L) 2-core(txQuad={} t+shal={} | t+deep={} x+deep={}) | H_0 3-core(t+deep={} x+deep={})",
            n, mx_l[2], mx_l[3], mx_l[4], mx_l[5], mx_all[4], mx_all[5]
        );
    }
    assert!(saw_smaller_fail, "Expected smaller subsets (txQuad / t+shal) to exceed 2!");

    println!("\n=== SUITE 3: CONSTRUCTIVE UNSHIELDED KillMR(a, 3) EDGE-STEALING COLLAPSE ===");
    for &a in &[4usize, 6, 8, 12] {
        let c = build_kab_de_sealed(a, 3, true);
        let n = c.len();
        let mut ly = vec![-1i64; n];
        let mut tp = vec![0u8; n];
        let mut in_map: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); n];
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
                            in_map[t].insert(yu);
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
        }
        // The last 3 rows are pv(0), pv(1), pv(2); unshielded pv(j)+2 steals all a edges from pv(1), pv(2)!
        let stolen_common = in_map[n - 2].intersection(&in_map[n - 3]).count();
        assert_eq!(stolen_common, 0, "Expected KillMR to collapse original (v1, v0) common_len to 0!");
        // Find surviving max_a pair (the killer rows themselves) and check w2 = 2a + 1
        let mut max_a = 0usize;
        let mut surv_w2 = 0usize;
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
                let ca = in_map[v1].intersection(&in_map[v0]).count();
                if ca > max_a {
                    max_a = ca;
                    surv_w2 = w2;
                }
            }
        }
        assert_eq!(max_a, a);
        assert_eq!(surv_w2, 2 * a + 1);
        println!(
            "  KillMR(a={:<2}, b=3): original_v1_common={} (stolen!) | surviving_max_a={}, surv_w2={} (2a+1)",
            a, stolen_common, max_a, surv_w2
        );
    }

    println!("\n=== SUITE 4: HONEST K_{{5,3}} MULTI-miss_R = 2 SEPARATION & w2(v1) >= a + 1 RESILIENCE ===");
    let mut r = 0x1234567890ABCDEFu64;
    let mut nr = || -> u64 {
        r ^= r << 13;
        r ^= r >> 7;
        r ^= r << 17;
        r
    };
    let mut p = build_kab_de_sealed(5, 3, false);
    let n = p.len();
    let mut max_mr_pair = 0usize;
    let mut tot_miss_l = 0usize;
    let mut min_w2_minus_a = 999i64;
    let mut best_mrp = 0usize;
    let mut best_mrsh = 0usize;
    for _ in 0..2500 {
        let mut c = p.clone();
        let i = (nr() as usize) % n;
        let j = (nr() as usize) % n;
        c.swap(i, j);
        let mut ly = vec![-1i64; n];
        let mut tp = vec![0u8; n];
        let mut in_map: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); n];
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
                            in_map[t].insert(yu);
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
        let mut c_max_a = 0usize;
        let mut c_mrp = 0usize;
        let mut c_mrsh = 0usize;
        let mut c_diff = 999i64;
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
                let common: Vec<usize> = in_map[v1].intersection(&in_map[v0]).cloned().collect();
                let a = common.len();
                if a < 2 {
                    continue;
                }
                c_max_a = c_max_a.max(a);
                let diff = (w2 as i64) - (a as i64);
                c_diff = c_diff.min(diff);
                min_w2_minus_a = min_w2_minus_a.min(diff);
                let mut mr = 0usize;
                let mut mrsh = 0usize;
                for idx in 1..a {
                    let (um, ui) = (common[idx - 1], common[idx]);
                    let mut max_l: Option<usize> = None;
                    let mut l_i = n;
                    for s in (ui + 1)..v1 {
                        if c[s] < pv1 {
                            max_l = Some(max_l.map_or(c[s], |q| q.max(c[s])));
                        } else {
                            l_i = l_i.min(c[s]);
                        }
                    }
                    if !((um + 1)..=ui).any(|s| c[s] < pv1 && max_l.map_or(true, |q| c[s] > q)) {
                        tot_miss_l += 1;
                    }
                    let mut m_r: Option<usize> = None;
                    for s in (um + 1)..=ui {
                        if c[s] > pv1 {
                            m_r = Some(m_r.map_or(c[s], |q| q.min(c[s])));
                        }
                    }
                    if let Some(mv) = m_r {
                        if pv1 + 1 < mv && ((pv1 + 1)..mv).any(|col| snap_ly[ui][col] >= ui as i64) {
                            mrsh += 1;
                        }
                        if mv >= l_i {
                            mr += 1;
                        }
                    } else {
                        mr += 1;
                    }
                }
                c_mrp = c_mrp.max(mr);
                c_mrsh = c_mrsh.max(mrsh);
                max_mr_pair = max_mr_pair.max(mr);
            }
        }
        if c_max_a >= 5 && (c_mrp >= best_mrp || c_mrsh >= best_mrsh || c_diff <= min_w2_minus_a || (nr() & 3) == 0) {
            best_mrp = best_mrp.max(c_mrp);
            best_mrsh = best_mrsh.max(c_mrsh);
            p = c;
        }
    }
    assert_eq!(tot_miss_l, 0, "miss_L must stay 0!");
    assert!(max_mr_pair >= 2, "Expected honest multi-miss_R = 2 witness on K(5,3)!");
    assert!(min_w2_minus_a >= 1, "w2(v1) < a violated!");
    println!(
        "  Evo K_{{5,3}} (2,500 steps): miss_L={}, honest_max_miss_R/pair={}, min(w2-a)={:+}",
        tot_miss_l, max_mr_pair, min_w2_minus_a
    );
    println!("\nALL MODULE 35 VERIFICATION ASSERTIONS PASSED (0 FAILURES).");
}
