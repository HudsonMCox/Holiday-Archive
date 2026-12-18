// Dynamic Optimality — Unified 2-Core Extremal Peeling Master Verifier (Full G_BB & Single-Tree H_0^(L))
// Zero external crates; compile with: rustc -O -D warnings bst_dynopt_r36_unified_extremal_2core_verifier.rs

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

fn build_double_de_2core(k: usize) -> Vec<usize> {
    let mut seq = Vec::new();
    let xt = 100_000i64;
    let w_elev = xt + 10;
    let r_pos = |j: usize| -> i64 { xt + 200 + ((k - j) as i64) * 50 };
    let z_top = r_pos(0) + 200;
    let wp_elev = z_top + 5000;
    let mut q_cur = wp_elev + 100_000;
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
        let s1 = q_cur;
        q_cur -= 2;
        seq.push(s1);
        let s2 = q_cur;
        q_cur -= 2;
        seq.push(s2);
        emit_slot(&mut seq, &mut q_cur, xt - ((j + 1) as i64) * 20);
        seq.push(r_pos(j));
    }
    seq.push(xt + 20);
    seq.push(xt);
    to_perm(&seq)
}

fn build_mirror_double_de(k: usize) -> Vec<usize> {
    let mut seq = Vec::new();
    let mid = 1_000_000i64;
    let u_pos = |j: usize| -> i64 { mid + (j as i64) * 100 };
    let z_bot = mid - 5000;
    let z_top = mid + (k as i64) * 100 + 5000;
    let mut q_right = z_top + 100_000;
    let mut q_left = z_bot - 100_000;
    let emit_left_slot = |seq: &mut Vec<i64>, q_r: &mut i64, sb: i64| {
        let (xj, hj2, hj, d2, gj) = (sb + 6, sb + 5, sb + 4, sb + 2, sb + 1);
        seq.push(xj);
        seq.push(hj);
        let ss = *q_r;
        *q_r -= 2;
        seq.push(ss);
        seq.push(hj2);
        seq.push(d2);
        let qj = *q_r;
        *q_r -= 2;
        seq.push(qj);
        seq.push(gj);
    };
    let emit_right_slot = |seq: &mut Vec<i64>, q_l: &mut i64, sb: i64| {
        let (xj, hj2, hj, d2, gj) = (sb - 6, sb - 5, sb - 4, sb - 2, sb - 1);
        seq.push(xj);
        seq.push(hj);
        let ss = *q_l;
        *q_l += 2;
        seq.push(ss);
        seq.push(hj2);
        seq.push(d2);
        let qj = *q_l;
        *q_l += 2;
        seq.push(qj);
        seq.push(gj);
    };
    for j in 0..k {
        emit_left_slot(&mut seq, &mut q_right, u_pos(j) - 20);
    }
    seq.push(z_top);
    for j in 0..k {
        emit_right_slot(&mut seq, &mut q_left, u_pos(j) + 20);
    }
    seq.push(z_bot);
    for j in 0..k {
        seq.push(u_pos(j));
    }
    to_perm(&seq)
}

fn build_gbb_graph(c: &[usize], include_right: bool) -> (Vec<Vec<usize>>, Vec<usize>) {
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

// Returns ([minX, maxX, minT, maxT, xPair, tPair, txQuad], v2_size)
fn eval_gbb_peel_all7(c: &[usize], include_right: bool) -> ([f64; 7], usize) {
    let n = c.len();
    let (adj, w2) = build_gbb_graph(c, include_right);
    let mut out = [0.0f64; 7];
    for mode in 0..7 {
        let mut deg: Vec<usize> = adj.iter().map(|a| a.len()).collect();
        let mut alive: Vec<bool> = (0..n).map(|u| deg[u] > 0).collect();
        let mut max_r = 0.0f64;
        loop {
            loop {
                let mut ch = false;
                for u in 0..n {
                    if alive[u] && deg[u] <= 1 {
                        let r = (deg[u] as f64) / (w2[u].max(1) as f64);
                        if r > max_r {
                            max_r = r;
                        }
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
                    _ => vec![v_minx, v_maxx, v_mint, v_maxt],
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
    let mut d0: Vec<usize> = adj.iter().map(|a| a.len()).collect();
    let mut a0: Vec<bool> = (0..n).map(|u| d0[u] > 0).collect();
    loop {
        let mut ch = false;
        for u in 0..n {
            if a0[u] && d0[u] <= 1 {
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
    let v2 = a0.iter().filter(|&&b| b).count();
    (out, v2)
}

fn eval_gbb_arb_2cores(c: &[usize], include_right: bool, trials: usize, rng: &mut u64) -> (f64, f64, f64) {
    let mut nxt = || -> u64 {
        *rng ^= *rng << 13;
        *rng ^= *rng >> 7;
        *rng ^= *rng << 17;
        *rng
    };
    let n = c.len();
    let (adj, w2) = build_gbb_graph(c, include_right);
    let (mut m_xp, mut m_tp, mut m_tx) = (0.0f64, 0.0f64, 0.0f64);
    for tr in 0..trials {
        let mut alive = vec![true; n];
        if tr > 0 {
            let kp = 55 + (tr * 5) % 40;
            for u in 0..n {
                if ((nxt() as usize) % 100) >= kp {
                    alive[u] = false;
                }
            }
        }
        let mut deg = vec![0usize; n];
        for u in 0..n {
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
            for u in 0..n {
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
        let mut vis = vec![false; n];
        for start in 0..n {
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
            let rat = |u: usize| -> f64 { (deg[u] as f64) / (w2[u].max(1) as f64) };
            let r_minx = rat(*comp.iter().min_by_key(|&&u| c[u]).unwrap());
            let r_maxx = rat(*comp.iter().max_by_key(|&&u| c[u]).unwrap());
            let r_mint = rat(*comp.iter().min().unwrap());
            let r_maxt = rat(*comp.iter().max().unwrap());
            m_xp = m_xp.max(r_minx.min(r_maxx));
            m_tp = m_tp.max(r_mint.min(r_maxt));
            m_tx = m_tx.max(r_minx.min(r_maxx).min(r_mint).min(r_maxt));
        }
    }
    (m_xp, m_tp, m_tx)
}

fn eval_hl_arb_2cores(perm: &[usize], trials: usize, rng: &mut u64) -> (usize, usize, usize) {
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
    let (mut max_td, mut max_xd, mut v2_init) = (0usize, 0usize, 0usize);
    for tr in 0..trials {
        let mut alive = vec![true; nv];
        if tr > 0 {
            let kp = 55 + (tr * 3) % 35;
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
        if tr == 0 {
            v2_init = alive.iter().filter(|&&b| b).count();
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
            let v_minx = *comp.iter().min_by_key(|&&u| (vinfo[u].2, vinfo[u].0)).unwrap();
            let v_maxx = *comp.iter().max_by_key(|&&u| (vinfo[u].2, vinfo[u].0)).unwrap();
            let v_deep = *comp.iter().max_by_key(|&&u| (vinfo[u].0, vinfo[u].1)).unwrap();
            max_td = max_td.max(deg[v_mint].min(deg[v_maxt]).min(deg[v_deep]));
            max_xd = max_xd.max(deg[v_minx].min(deg[v_maxx]).min(deg[v_deep]));
        }
    }
    (max_td, max_xd, v2_init)
}

fn main() {
    println!("=== SUITE 1: EXHAUSTIVE 8! = 40,320 PERMUTATIONS (EMPTY 2-CORE IN BOTH FULL G_BB & H_0^(L)) ===");
    let mut p8: Vec<usize> = (0..8).collect();
    let mut rng_d = 12345u64;
    let (mut max_v2_gbb, mut max_v2_hl, mut cnt8) = (0usize, 0usize, 0usize);
    loop {
        let (_r, v2_gbb) = eval_gbb_peel_all7(&p8, true);
        let (_td, _xd, v2_hl) = eval_hl_arb_2cores(&p8, 1, &mut rng_d);
        max_v2_gbb = max_v2_gbb.max(v2_gbb);
        max_v2_hl = max_v2_hl.max(v2_hl);
        cnt8 += 1;
        let mut i = 7usize;
        while i > 0 && p8[i - 1] >= p8[i] {
            i -= 1;
        }
        if i == 0 {
            break;
        }
        let mut j = 7usize;
        while p8[j] <= p8[i - 1] {
            j -= 1;
        }
        p8.swap(i - 1, j);
        p8[i..].reverse();
    }
    assert_eq!(cnt8, 40_320);
    assert_eq!(max_v2_gbb, 0, "Expected empty 2-core in full G_BB for all 8!");
    assert_eq!(max_v2_hl, 0, "Expected empty 2-core in H_0^(L) for all 8!");
    println!(
        "  Exhaustive 8! ({} perms): max_V2(FULL G_BB)={}, max_V2(H_0^(L))={}",
        cnt8, max_v2_gbb, max_v2_hl
    );

    println!("\n=== SUITE 2: CONSTRUCTIVE FULL G_BB 2-CORE BENCHMARKS & MIRROR EXCLUSION ===");
    let cases: Vec<(&str, Vec<usize>)> = vec![
        ("K_4", build_km_exact(4)),
        ("K_8", build_km_exact(8)),
        ("SEALED K_{4,6}", build_kab_de_sealed(4, 6)),
        ("SEALED K_{6,10}", build_kab_de_sealed(6, 10)),
        ("DOUBLE_DE_2CORE(16)", build_double_de_2core(16)),
        ("DOUBLE_DE_2CORE(24)", build_double_de_2core(24)),
    ];
    for (name, p) in &cases {
        let (r, v2) = eval_gbb_peel_all7(p, true);
        assert!(r[4] <= 1.0001 && r[5] <= 1.0001 && r[6] <= 1.0001, "{} xPair/tPair > 1!", name);
        if *name == "DOUBLE_DE_2CORE(24)" {
            assert!(r[1] > 7.5 && r[2] > 7.5, "Expected DOUBLE_DE_2CORE(24) maxX & minT > 7.5!");
        }
        println!(
            "  {:<20} V2={:<3} | minX={:.3} maxX={:.3} minT={:.3} maxT={:.3} | xPair={:.3} tPair={:.3} txQuad={:.3}",
            name, v2, r[0], r[1], r[2], r[3], r[4], r[5], r[6]
        );
    }
    for &k in &[4usize, 8, 16, 24] {
        let mp = build_mirror_double_de(k);
        let (_, v2_full) = eval_gbb_peel_all7(&mp, true);
        let (_, v2_left) = eval_gbb_peel_all7(&mp, false);
        assert_eq!(v2_full, 0, "MIRROR_DOUBLE_DE expected V2 == 0!");
        assert_eq!(v2_left, 0);
        println!("  MIRROR_DOUBLE_DE(k={:<2}): V2(FULL G_BB)={}, V2(G_BB_L)={}", k, v2_full, v2_left);
    }

    println!("\n=== SUITE 3: ARBITRARY INDUCED 2-CORES & HONEST SINGLE-SELECTOR SEPARATION ON G_BB ===");
    let mut rng_sub = 0x7766554433221100u64;
    let dde16 = build_double_de_2core(16);
    let (a, b, c) = eval_gbb_arb_2cores(&dde16, true, 100, &mut rng_sub);
    assert!(a <= 1.0001 && b <= 1.0001 && c <= 1.0001);
    println!("  DOUBLE_DE_2CORE(16) x100 arb 2-cores: xPair={:.3}, tPair={:.3}, txQuad={:.3}", a, b, c);
    let kab610 = build_kab_de_sealed(6, 10);
    let (a, b, c) = eval_gbb_arb_2cores(&kab610, true, 100, &mut rng_sub);
    assert!(a <= 1.0001 && b <= 1.0001 && c <= 1.0001);
    println!("  SEALED K_{{6,10}}      x100 arb 2-cores: xPair={:.3}, tPair={:.3}, txQuad={:.3}", a, b, c);

    let mut rng: u64 = 0x1020304050607080;
    let mut nxt = || -> u64 {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };
    let mut saw_minx_gt_1 = false;
    for &n in &[48usize, 64] {
        let mut mx = [0.0f64; 7];
        for restart in 0..6 {
            let mut bp: Vec<usize> = (0..n).collect();
            for i in (1..n).rev() {
                let j = (nxt() as usize) % (i + 1);
                bp.swap(i, j);
            }
            let (mut br, mut bv2) = eval_gbb_peel_all7(&bp, false);
            for _ in 0..2000 {
                let mut cand = bp.clone();
                let swaps = if (nxt() & 3) == 0 { 2 } else { 1 };
                for _ in 0..swaps {
                    let i = (nxt() as usize) % n;
                    let j = (nxt() as usize) % n;
                    cand.swap(i, j);
                }
                let (r, v2) = eval_gbb_peel_all7(&cand, false);
                assert!(r[4] <= 1.0001 && r[5] <= 1.0001 && r[6] <= 1.0001, "G_BB_L xPair/tPair > 1!");
                if r[0] > 1.0001 {
                    saw_minx_gt_1 = true;
                }
                for k in 0..7 {
                    if r[k] > mx[k] {
                        mx[k] = r[k];
                    }
                }
                let sn = r[0] * 10000.0 + r[4] * 1000.0 + (v2 as f64) * 0.5;
                let so = br[0] * 10000.0 + br[4] * 1000.0 + (bv2 as f64) * 0.5;
                if sn >= so || (restart >= 4 && (nxt() & 31) == 0) {
                    br = r;
                    bv2 = v2;
                    bp = cand;
                }
            }
        }
        println!(
            "  EvoGBB_L n={:<2}: minX={:.3} maxX={:.3} | xPair={:.3} tPair={:.3} txQuad={:.3}",
            n, mx[0], mx[1], mx[4], mx[5], mx[6]
        );
    }
    assert!(saw_minx_gt_1, "Expected honest minX > 1.0 (1.500) refutation!");

    println!("\n=== SUITE 4: ARBITRARY RANDOMLY-SAMPLED INDUCED 2-CORES OF SINGLE-TREE H_0^(L) ===");
    for &n in &[48usize, 64, 96] {
        let (mut m_td, mut m_xd) = (0usize, 0usize);
        for _ in 0..3 {
            let mut bp: Vec<usize> = (0..n).collect();
            for i in (1..n).rev() {
                let j = (nxt() as usize) % (i + 1);
                bp.swap(i, j);
            }
            let steps = if n <= 64 { 600 } else { 300 };
            for _ in 0..steps {
                let mut cand = bp.clone();
                let i = (nxt() as usize) % n;
                let j = (nxt() as usize) % n;
                cand.swap(i, j);
                let (td, xd, _v2) = eval_hl_arb_2cores(&cand, 10, &mut rng_sub);
                assert!(td <= 2 && xd <= 2, "H_0^(L) arbitrary induced 2-core exceeded 2!");
                m_td = m_td.max(td);
                m_xd = m_xd.max(xd);
                if (nxt() & 3) == 0 {
                    bp = cand;
                }
            }
        }
        println!("  Arb2Core H_0^(L) n={:<2} (x10 arb/step): max_t+deep={}, max_x+deep={}", n, m_td, m_xd);
    }
    println!("\nALL MODULE 36 VERIFICATION ASSERTIONS PASSED (0 FAILURES).");
}
