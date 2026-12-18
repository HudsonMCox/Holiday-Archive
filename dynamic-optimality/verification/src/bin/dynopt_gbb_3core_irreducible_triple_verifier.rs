// Dynamic Optimality — G_BB Genuine 3-Core Reduction & Irreducible H_0^(L) Extremal Triple Verifier
// Zero external crates; compile with: rustc -O -D warnings bst_dynopt_r37_gbb_3core_irreducible_triple_verifier.rs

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

fn build_km_exact(m: usize) -> Vec<usize> {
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
    let mut seq = Vec::new();
    let mut far_r = pv(0) + 10_000;
    let mut off = 0i64;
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
        seq.push(pv(i));
    }
    to_perm(&seq)
}

fn build_kab_de_sealed(a: usize, b: usize) -> Vec<usize> {
    let slot_w = 10i64;
    let blk_w = (3 * a as i64 + 6) * slot_w;
    let base_blk = |j: usize| -> i64 { ((b - j) as i64) * blk_w };
    let base_lsa = |j: usize, i: usize| -> i64 { base_blk(j) + (2 * i as i64 + 1) * slot_w };
    let base_lsb = |j: usize, i: usize| -> i64 { base_blk(j) + (2 * i as i64 + 2) * slot_w };
    let base_slot = |j: usize, i: usize| -> i64 {
        base_blk(j) + (2 * a as i64 + 2 + (a - 1 - i) as i64) * slot_w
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

fn build_true_parallel_diamond(k: usize, add_chain: bool) -> Vec<usize> {
    let mut seq = Vec::new();
    let xt = 100_000i64;
    let w_elev = xt + 1;
    let step = if add_chain { 80i64 } else { 50i64 };
    let r_pos = |j: usize| -> i64 { xt + 200 + ((k - j) as i64) * step };
    let z_top = r_pos(0) + 500;
    let wp_elev = z_top + 10_000;
    let mut q_cur = wp_elev + 200_000;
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
    seq.push(w_elev);
    seq.push(wp_elev);
    for j in 0..k {
        emit_slot(&mut seq, &mut q_cur, r_pos(j) - 20);
    }
    seq.push(z_top);
    for j in 0..k {
        let sb = xt - ((j + 1) as i64) * 20;
        let (gj, d2, hj, xj, x_blk, x_buf) = (sb + 1, sb + 2, sb + 4, sb + 6, sb + 7, sb + 8);
        seq.push(x_buf);
        seq.push(x_blk);
        let rl1 = xt + 10 + ((k - j) as i64) * 3 + 2;
        let rl2 = xt + 10 + ((k - j) as i64) * 3 + 1;
        seq.push(rl1);
        seq.push(rl2);
        let sj = q_cur;
        q_cur -= 2;
        seq.push(sj);
        let sjp = q_cur;
        q_cur -= 2;
        seq.push(sjp);
        seq.push(xj);
        seq.push(hj);
        seq.push(d2);
        let qj = q_cur;
        q_cur -= 2;
        seq.push(qj);
        seq.push(gj);
        if add_chain && j + 1 < k {
            emit_slot(&mut seq, &mut q_cur, r_pos(j + 1) - 40);
        }
        seq.push(r_pos(j));
    }
    seq.push(xt + 2);
    seq.push(xt);
    to_perm(&seq)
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

fn build_gbb(c: &[usize], include_right: bool) -> (Vec<Vec<usize>>, Vec<usize>) {
    let n = c.len();
    let mut ly = vec![-1i64; n];
    let mut tp = vec![0u8; n];
    let mut edges_set: BTreeSet<(usize, usize)> = BTreeSet::new();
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
                        edges_set.insert((yu, t));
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
                let ntp = if px == x {
                    1
                } else if px > x {
                    2
                } else {
                    if include_right && tp[x] == 3 {
                        edges_set.insert((yu, t));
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
    let mut w2 = vec![0usize; n];
    for t in 0..n {
        let pt = c[t];
        let mut lo: Option<usize> = None;
        let mut hi: Option<usize> = None;
        let mut ls: Option<bool> = None;
        for s in (0..t).rev() {
            let xs = c[s];
            if xs < pt {
                if lo.map_or(true, |q| xs > q) {
                    lo = Some(xs);
                    if ls == Some(true) {
                        w2[t] += 1;
                    }
                    ls = Some(false);
                }
            } else if hi.map_or(true, |q| xs < q) {
                hi = Some(xs);
                if ls == Some(false) {
                    w2[t] += 1;
                }
                ls = Some(true);
            }
        }
    }
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    for &(u, v) in &edges_set {
        adj[u].push(v);
        adj[v].push(u);
    }
    (adj, w2)
}

// core_cap = 1 for 2-core, 2 for 3-core
// Returns (core_v_count, [minX, maxX, minT, maxT, xPair, tPair, any])
fn eval_gbb_core(c: &[usize], include_right: bool, core_cap: usize) -> (usize, [f64; 7]) {
    let n = c.len();
    let (adj, w2) = build_gbb(c, include_right);
    let mut d0: Vec<usize> = adj.iter().map(|a| a.len()).collect();
    let mut a0: Vec<bool> = (0..n).map(|u| d0[u] > 0).collect();
    loop {
        let mut ch = false;
        for u in 0..n {
            if a0[u] && d0[u] <= core_cap {
                a0[u] = false;
                ch = true;
                for &w in &adj[u] {
                    if a0[w] {
                        d0[w] -= 1;
                    }
                }
            }
        }
        if !ch {
            break;
        }
    }
    let vc = a0.iter().filter(|&&b| b).count();
    let mut out = [0.0f64; 7];
    for mode in 0..7 {
        let mut deg: Vec<usize> = adj.iter().map(|a| a.len()).collect();
        let mut alive: Vec<bool> = (0..n).map(|u| deg[u] > 0).collect();
        let mut max_r = 0.0f64;
        loop {
            loop {
                let mut ch = false;
                for u in 0..n {
                    if alive[u] && deg[u] <= core_cap {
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
            let mut vis = vec![false; n];
            let mut found = false;
            for start in 0..n {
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
                let v_minx = *comp.iter().min_by_key(|&&u| c[u]).unwrap();
                let v_maxx = *comp.iter().max_by_key(|&&u| c[u]).unwrap();
                let v_mint = *comp.iter().min().unwrap();
                let v_maxt = *comp.iter().max().unwrap();
                let cands: Vec<usize> = match mode {
                    0 => vec![v_minx],
                    1 => vec![v_maxx],
                    2 => vec![v_mint],
                    3 => vec![v_maxt],
                    4 => vec![v_minx, v_maxx],
                    5 => vec![v_mint, v_maxt],
                    _ => comp.clone(),
                };
                let chosen = *cands
                    .iter()
                    .min_by(|&&a, &&b| {
                        let ra = (deg[a] as f64) / (w2[a].max(1) as f64);
                        let rb = (deg[b] as f64) / (w2[b].max(1) as f64);
                        ra.partial_cmp(&rb).unwrap()
                    })
                    .unwrap();
                let r = (deg[chosen] as f64) / (w2[chosen].max(1) as f64);
                if r > max_r {
                    max_r = r;
                }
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
        out[mode] = max_r;
    }
    (vc, out)
}

fn eval_hl_2vert_peel(perm: &[usize], sh_mode: usize, right_scan: bool) -> [usize; 5] {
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
                if !right_scan && perm[y as usize] < x {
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
                if right_scan && perm[y as usize] > x {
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
    let mut out = [0usize; 5];
    for mode in 0..5 {
        let mut deg: Vec<usize> = adj.iter().map(|a| a.len()).collect();
        let mut alive: Vec<bool> = (0..nv).map(|u| deg[u] > 0).collect();
        let mut max_d = 0usize;
        loop {
            loop {
                let mut ch = false;
                for u in 0..nv {
                    if alive[u] && deg[u] <= 1 {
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
                let cands: Vec<usize> = match mode {
                    0 => vec![v_mint, v_deep],
                    1 => vec![v_maxt, v_deep],
                    2 => vec![v_minx, v_deep],
                    3 => vec![v_maxx, v_deep],
                    _ => vec![v_mint, v_maxt, v_deep],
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

fn eval_hl_mint_deep_arb(perm: &[usize], trials: usize, rng: &mut u64) -> (usize, usize) {
    let mut nxt = || -> u64 {
        *rng ^= *rng << 13;
        *rng ^= *rng >> 7;
        *rng ^= *rng << 17;
        *rng
    };
    let n = perm.len();
    let mut p2 = 1usize;
    while p2 < n {
        p2 <<= 1;
    }
    let tot = 4 * p2;
    let mut flip_set: BTreeSet<(usize, usize)> = BTreeSet::new();
    let mut last = vec![0u8; 2 * tot];
    for t in 0..n {
        let mut idx = tot + perm[t];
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
                if perm[y as usize] < x {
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
                touched.push(x);
            }
        }
        for &x in &touched {
            ly[x] = t as i64;
        }
    }
    let lca_of = |a_pos: usize, b_pos: usize| -> usize {
        let mut a = tot + a_pos;
        let mut b = tot + b_pos;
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
        let mut cur = (tot + perm[t]) >> 1;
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
        let mut cy = (tot + perm[y]) >> 1;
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
    let (mut m_mtd, mut m_td) = (0usize, 0usize);
    for tr in 0..trials {
        let mut alive = vec![true; nv];
        if tr > 0 {
            let kp = 55 + (tr * 5) % 40;
            for u in 0..nv {
                if ((nxt() as usize) % 100) >= kp {
                    alive[u] = false;
                }
            }
        }
        let mut deg = vec![0usize; nv];
        for u in 0..nv {
            if alive[u] {
                for &w in &adj[u] {
                    if alive[w] {
                        deg[u] += 1;
                    }
                }
            }
        }
        loop {
            let mut ch = false;
            for u in 0..nv {
                if alive[u] && deg[u] <= 1 {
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
        for start in 0..nv {
            if !alive[start] || vis[start] {
                continue;
            }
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
            let v_deep = *comp.iter().max_by_key(|&&u| (vinfo[u].0, vinfo[u].1)).unwrap();
            let mtd = deg[v_mint].min(deg[v_deep]);
            let td = mtd.min(deg[v_maxt]);
            m_mtd = m_mtd.max(mtd);
            m_td = m_td.max(td);
        }
    }
    (m_mtd, m_td)
}

fn main() {
    println!("=== SUITE 1: HONEST PAR_DIAM(k) 2-CORE REFUTATION & 3-CORE COLLAPSE (V3 = 0) ===");
    for &k in &[4usize, 8, 12, 16] {
        let p = build_true_parallel_diamond(k, false);
        let (v2, r2) = eval_gbb_core(&p, false, 1);
        let (v3, _) = eval_gbb_core(&p, false, 2);
        assert_eq!(v2, 2 * k + 2);
        assert!(r2[4] > 1.2 && r2[5] > 1.2, "Expected PAR_DIAM(k) to refute 2-core xPair & tPair!");
        assert!(r2[6] <= 0.501, "Expected PAR_DIAM(k) min_any <= 0.50!");
        assert_eq!(v3, 0, "Expected PAR_DIAM(k) to have empty 3-core (V3 = 0)!");
        println!(
            "  PAR_DIAM(k={:<2}): V2={:<2} | 2-core(minX={:.2} maxX={:.2} xPair={:.2} tPair={:.2} any={:.2}) | V3={}",
            k, v2, r2[0], r2[1], r2[4], r2[5], r2[6], v3
        );
    }
    for &k in &[6usize, 10, 16] {
        let pc = build_true_parallel_diamond(k, true);
        let (v3, _) = eval_gbb_core(&pc, false, 2);
        assert_eq!(v3, 0, "Expected PAR_DIAM_CHAIN(k) V3 = 0!");
        println!("  PAR_DIAM_CHAIN(k={:<2}): V3={}", k, v3);
    }

    println!("\n=== SUITE 2: GENUINE 3-CORE EXTREMAL PEELING ON G_BB ===");
    let cases: Vec<(&str, Vec<usize>)> = vec![
        ("K_4", build_km_exact(4)),
        ("K_6", build_km_exact(6)),
        ("K_8", build_km_exact(8)),
        ("SEALED K_{4,6}", build_kab_de_sealed(4, 6)),
        ("SEALED K_{6,10}", build_kab_de_sealed(6, 10)),
    ];
    for (name, p) in &cases {
        let (v3, r) = eval_gbb_core(p, true, 2);
        assert!(v3 >= 4);
        assert!(r[0] <= 1.0001 && r[3] <= 1.0001 && r[4] <= 1.0001 && r[5] <= 1.0001);
        println!(
            "  {:<16} V3={:<2} | minX={:.2} maxX={:.2} minT={:.2} maxT={:.2} | xPair={:.2} tPair={:.2} any={:.2}",
            name, v3, r[0], r[1], r[2], r[3], r[4], r[5], r[6]
        );
    }
    let mut rng: u64 = 0x55AA55AA12345678;
    let mut nxt = || -> u64 {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };
    let mut bp = build_kab_de_sealed(4, 4);
    let n = bp.len();
    let mut mx = [0.0f64; 7];
    let mut max_v3 = 0usize;
    let mut br = eval_gbb_core(&bp, true, 2);
    for _ in 0..1500 {
        let mut c = bp.clone();
        let i = (nxt() as usize) % n;
        let j = (nxt() as usize) % n;
        c.swap(i, j);
        let r = eval_gbb_core(&c, true, 2);
        max_v3 = max_v3.max(r.0);
        assert!(r.1[0] <= 1.0001 && r.1[3] <= 1.0001 && r.1[4] <= 1.0001 && r.1[5] <= 1.0001);
        for k in 0..7 {
            if r.1[k] > mx[k] {
                mx[k] = r.1[k];
            }
        }
        if r.0 >= 6 && (r.1[4] >= br.1[4] || r.1[0] >= br.1[0] || (nxt() & 7) == 0) {
            br = r;
            bp = c;
        }
    }
    println!(
        "  MutSEALED K_{{4,4}} (maxV3={:<2}): minX={:.2} maxX={:.2} minT={:.2} maxT={:.2} | xPair={:.2} tPair={:.2}",
        max_v3, mx[0], mx[1], mx[2], mx[3], mx[4], mx[5]
    );

    println!("\n=== SUITE 3: IRREDUCIBLE 3-VERTEX MINIMALITY ON H_0^(L) / H_0^(R) 2-CORES ===");
    let hl_cases: Vec<(&str, Vec<usize>, bool)> = vec![
        ("BitRev_2048 H_L", bit_reversal(2048), false),
        ("K_kr_32_32 H_R", build_k_kr(32, 32), true),
        ("B2B_DE_k64 H_L", build_b2b_de_v8(64), false),
        ("FarLeftP_k32 H_L", build_t2a_v5_farleftp(32, 4), false),
    ];
    for (name, p, rs) in &hl_cases {
        let mut m = [0usize; 5];
        for g in 0..3 {
            let r = eval_hl_2vert_peel(p, g, *rs);
            for k in 0..5 {
                m[k] = m[k].max(r[k]);
            }
        }
        assert!(m[4] <= 2, "{} t+deep={} > 2!", name, m[4]);
        if *name == "K_kr_32_32 H_R" {
            assert!(m[1] >= 13 && m[2] >= 7, "Expected K_kr H_R maxT+d>=13 & minX+d>=7!");
        }
        if *name == "FarLeftP_k32 H_L" {
            assert!(m[1] >= 10 && m[3] >= 10, "Expected FarLeftP maxT+d>=10 & maxX+d>=10!");
        }
        println!(
            "  {:<16} (3g max): minT+d={} maxT+d={:<2} minX+d={} maxX+d={:<2} | t+deep={}",
            name, m[0], m[1], m[2], m[3], m[4]
        );
    }

    println!("\n=== SUITE 4: HONEST minT+deep = 3 REFUTATION AT n=128 vs UNBROKEN t+deep <= 2 ===");
    let mut rng_s = 0x1122334455667788u64;
    // Match exact RNG progression from the n=48..128 discovery sweep
    let mut rng2: u64 = 0xABCDEF1234567890;
    let mut nxt2 = || -> u64 {
        rng2 ^= rng2 << 13;
        rng2 ^= rng2 >> 7;
        rng2 ^= rng2 << 17;
        rng2
    };
    let mut saw_mtd_ge_3 = false;
    let mut max_td_all = 0usize;
    for &n_sz in &[48usize, 64, 96, 128] {
        let mut m_mtd = 0usize;
        let mut m_td = 0usize;
        for restart in 0..8 {
            let mut bp2: Vec<usize> = (0..n_sz).collect();
            for i in (1..n_sz).rev() {
                let j = (nxt2() as usize) % (i + 1);
                bp2.swap(i, j);
            }
            let mut br2 = eval_hl_mint_deep_arb(&bp2, 8, &mut rng_s);
            let steps = if n_sz <= 64 { 1000 } else { 500 };
            for _ in 0..steps {
                let mut c = bp2.clone();
                let swaps = if (nxt2() & 3) == 0 { 2 } else { 1 };
                for _ in 0..swaps {
                    let i = (nxt2() as usize) % n_sz;
                    let j = (nxt2() as usize) % n_sz;
                    c.swap(i, j);
                }
                let r = eval_hl_mint_deep_arb(&c, 8, &mut rng_s);
                assert!(r.1 <= 2, "t+deep exceeded 2 on arbitrary induced 2-core!");
                if r.0 >= 3 {
                    saw_mtd_ge_3 = true;
                }
                m_mtd = m_mtd.max(r.0);
                m_td = m_td.max(r.1);
                max_td_all = max_td_all.max(r.1);
                if r.0 >= br2.0 || (restart >= 6 && (nxt2() & 31) == 0) {
                    br2 = r;
                    bp2 = c;
                }
            }
        }
        println!("  KillMinTDeep n={:<3} (8 rest x8 arb/step): max_minT+deep={}, max_t+deep={}", n_sz, m_mtd, m_td);
    }
    assert!(saw_mtd_ge_3, "Expected honest minT+deep >= 3 witness!");
    assert!(max_td_all <= 2);
    println!("\nALL MODULE 37 VERIFICATION ASSERTIONS PASSED (0 FAILURES).");
}
