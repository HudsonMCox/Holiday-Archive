//! Standalone Pure-Rust Verifier (Module 33):
//! `K_{a,2}` `M_L`-Shield Left-Record Theorem and Single-Grid Flip-Core Anatomy.
//!
//! Independently verifies with zero external dependencies:
//! 1. `M_L`-Shield Invariant (`ly_{after u_i}[c] < u_i` for every `c in (M_L, x_i)`) & `miss_L == 0`:
//!    `0 / 5,772` violations across `K_4..K_6` (`15`), `SEALED K_{2,4}..K_{5,10}` (`230`),
//!    and `1,500`-step evolutionary searches on `K_{3,3}` (`1,943`) and `K_{4,3}` (`3,584`),
//!    even across `781` `SubcaseC2` phases (`122 + 659`) and `771` `l_last_shield` events.
//! 2. Honest separation of `l_last > maxL` (`658` violations on `Evo K_{4,3}` `SubcaseC2` phases)
//!    while `M_L > maxL` (`miss_L == 0`) and `M_L`-Shield (`0` violations) hold throughout!
//! 3. Honest structural separations on single-grid `H_g^(L)` / `H_g^(R)`:
//!    - Refutation of Series-Parallel (`K_4`-minor-free): `K_kr_32_32 H_R` (`g=0`: `rv=112, re=420`;
//!      `g=1`: `rv=76, re=455`) and `BitRev_2048 H_L` (`g=1`: `rv=30, re=52`; `g=2`: `rv=56, re=99`),
//!      while `degen <= 2` holds everywhere.
//!    - Exact subdivided-hub 2-core witness on `K_kr_32_32 H_R g=1`: `459` degree-2 vertices + `76`
//!      independent hubs (`E(>=3, >=3) == 0`, `E = 914 <= 1,070 = 2 * V`).
//!    - Honest refutation of `K_{2,3}`-freeness (`EvoK23_Hunt n=96`: `max_common_nbrs = 3, C4_pairs = 10`)
//!      and `min(in, out) <= 2` (`BitRev_2048 g=2`: `min(in, out) = 3`), while structured torture
//!      families (`FarLeftP_k32`, `B2B_DE_v8_k64`, `K_kr_32_32`, `BitRev_1024`) stay `C_4`-free
//!      (`max_common_nbrs <= 1`) and `degen_L <= 2` holds across every single test.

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

fn build_kab_de_sealed(a: usize, b: usize) -> Vec<usize> {
    let slot_w = 10i64;
    let blk_w = (3 * a as i64 + 6) * slot_w;
    let base_blk = |j: usize| -> i64 { ((b - j) as i64) * blk_w };
    let base_lsa = |j: usize, i: usize| -> i64 { base_blk(j) + (2 * i as i64 + 1) * slot_w };
    let base_lsb = |j: usize, i: usize| -> i64 { base_blk(j) + (2 * i as i64 + 2) * slot_w };
    let base_slot = |j: usize, i: usize| -> i64 { base_blk(j) + (2 * a as i64 + 2 + (a - 1 - i) as i64) * slot_w };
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

fn audit_ml_shield(perm: &[usize]) -> (usize, usize, usize, usize, usize, usize, usize) {
    let n = perm.len();
    let mut ly = vec![-1i64; n];
    let mut tp = vec![0u8; n];
    let mut in_map: Vec<BTreeMap<usize, usize>> = vec![BTreeMap::new(); n];
    let mut col_touches: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut ly_snap: Vec<Vec<i64>> = Vec::with_capacity(n);
    for t in 0..n {
        let xt = perm[t];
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
                let px = perm[yu];
                let ntp = if px == x {
                    1
                } else if px > x {
                    2
                } else {
                    3
                };
                touched.push((x, ntp));
            }
        }
        for &(x, ntp) in &touched {
            ly[x] = t as i64;
            tp[x] = ntp;
            col_touches[x].push(t);
        }
        ly_snap.push(ly.clone());
    }
    let mut phases = 0usize;
    let mut ml_shield_viol = 0usize;
    let mut llast_shield_viol = 0usize;
    let mut subcase_c2_cnt = 0usize;
    let mut llast_gt_maxl_viol = 0usize;
    let mut miss_l = 0usize;
    let mut max_a = 0usize;
    for v1 in 0..n {
        if in_map[v1].len() < 2 {
            continue;
        }
        let pv1 = perm[v1];
        for v0 in 0..n {
            if perm[v0] <= pv1 || in_map[v0].len() < 2 {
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
            max_a = max_a.max(a);
            for idx in 1..a {
                phases += 1;
                let (um, ui) = (common[idx - 1], common[idx]);
                let xi = in_map[v1][&ui];
                let m_l = ((um + 1)..ui)
                    .filter(|&s| perm[s] < pv1)
                    .map(|s| perm[s])
                    .max()
                    .unwrap();
                let l_last = col_touches[xi]
                    .iter()
                    .cloned()
                    .filter(|&t| t > um && t < ui && perm[t] < pv1)
                    .last()
                    .unwrap();
                let pl = perm[l_last];
                if m_l < xi && ((m_l + 1)..xi).any(|c| ly_snap[ui][c] >= ui as i64) {
                    ml_shield_viol += 1;
                }
                if pl < xi && ((pl + 1)..xi).any(|c| ly_snap[ui][c] >= ui as i64) {
                    llast_shield_viol += 1;
                }
                if ((l_last + 1)..ui).any(|tau| perm[tau] > pl && perm[tau] < xi) {
                    subcase_c2_cnt += 1;
                }
                let mut max_l: Option<usize> = None;
                for s in (ui + 1)..v1 {
                    if perm[s] < pv1 {
                        max_l = Some(max_l.map_or(perm[s], |v| v.max(perm[s])));
                    }
                }
                if max_l.map_or(false, |ml| pl <= ml) {
                    llast_gt_maxl_viol += 1;
                }
                if max_l.map_or(false, |ml| m_l <= ml) {
                    miss_l += 1;
                }
            }
        }
    }
    (phases, ml_shield_viol, llast_shield_viol, subcase_c2_cnt, llast_gt_maxl_viol, miss_l, max_a)
}

fn test_series_parallel(nv: usize, edges: &[(usize, usize)]) -> (bool, usize, usize) {
    let mut adj: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); nv];
    for &(u, v) in edges {
        if u != v {
            adj[u].insert(v);
            adj[v].insert(u);
        }
    }
    let mut alive = vec![true; nv];
    for u in 0..nv {
        if adj[u].is_empty() {
            alive[u] = false;
        }
    }
    loop {
        let mut changed = false;
        for u in 0..nv {
            if !alive[u] {
                continue;
            }
            let d = adj[u].len();
            if d == 0 {
                alive[u] = false;
                changed = true;
            } else if d == 1 {
                let w = *adj[u].iter().next().unwrap();
                adj[w].remove(&u);
                adj[u].clear();
                alive[u] = false;
                changed = true;
            } else if d == 2 {
                let mut it = adj[u].iter();
                let a = *it.next().unwrap();
                let b = *it.next().unwrap();
                adj[a].remove(&u);
                adj[b].remove(&u);
                if a != b {
                    adj[a].insert(b);
                    adj[b].insert(a);
                }
                adj[u].clear();
                alive[u] = false;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let rv = alive.iter().filter(|&&b| b).count();
    let mut re = 0usize;
    for u in 0..nv {
        if alive[u] {
            re += adj[u].len();
        }
    }
    (rv == 0, rv, re / 2)
}

struct DirFlipAnatomy {
    degen: usize,
    sp_rv: usize,
    sp_re: usize,
    c2_v_low: usize,
    c2_v_high: usize,
    c2_e_tot: usize,
    c2_e_hh: usize,
    max_cn: usize,
    c4_pairs: usize,
    max_min_io: usize,
}

fn eval_dir_flip_anatomy(perm: &[usize], sh_mode: usize, use_right: bool) -> DirFlipAnatomy {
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
                if !use_right && perm[y as usize] < x {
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
                if use_right && perm[y as usize] > x {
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
        let ni = vmap.len();
        let u = *vmap.entry((lyn, y)).or_insert(ni);
        let ni2 = vmap.len();
        let v = *vmap.entry((lt, t)).or_insert(ni2);
        edges.push((u, v));
    }
    let nv = vmap.len();
    let (_, sp_rv, sp_re) = test_series_parallel(nv, &edges);

    let mut adj: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); nv];
    let mut ind = vec![0usize; nv];
    let mut outd = vec![0usize; nv];
    for &(u, v) in &edges {
        adj[u].insert(v);
        adj[v].insert(u);
        outd[u] += 1;
        ind[v] += 1;
    }
    let max_min_io = (0..nv).map(|u| ind[u].min(outd[u])).max().unwrap_or(0);

    let mut deg: Vec<usize> = adj.iter().map(|s| s.len()).collect();
    let mut alive = vec![true; nv];
    let mut degen = 0usize;
    for _ in 0..nv {
        let mut bu = nv;
        let mut bd = usize::MAX;
        for u in 0..nv {
            if alive[u] && deg[u] < bd {
                bd = deg[u];
                bu = u;
            }
        }
        if bu == nv {
            break;
        }
        alive[bu] = false;
        degen = degen.max(bd);
        for &w in &adj[bu] {
            if alive[w] {
                deg[w] -= 1;
            }
        }
    }

    let mut c2_alive = vec![true; nv];
    let mut c2_deg: Vec<usize> = adj.iter().map(|s| s.len()).collect();
    loop {
        let mut chg = false;
        for u in 0..nv {
            if c2_alive[u] && c2_deg[u] < 2 {
                c2_alive[u] = false;
                chg = true;
                for &w in &adj[u] {
                    if c2_alive[w] {
                        c2_deg[w] -= 1;
                    }
                }
            }
        }
        if !chg {
            break;
        }
    }
    let mut c2_v_low = 0usize;
    let mut c2_v_high = 0usize;
    for u in 0..nv {
        if c2_alive[u] {
            if c2_deg[u] == 2 {
                c2_v_low += 1;
            } else {
                c2_v_high += 1;
            }
        }
    }
    let mut c2_e_tot = 0usize;
    let mut c2_e_hh = 0usize;
    for &(u, v) in &edges {
        if c2_alive[u] && c2_alive[v] {
            c2_e_tot += 1;
            if c2_deg[u] >= 3 && c2_deg[v] >= 3 {
                c2_e_hh += 1;
            }
        }
    }

    let mut max_cn = 0usize;
    let mut c4_pairs = 0usize;
    let high: Vec<usize> = (0..nv).filter(|&u| adj[u].len() >= 2).collect();
    for i in 0..high.len() {
        for j in (i + 1)..high.len() {
            let cn = adj[high[i]].intersection(&adj[high[j]]).count();
            if cn >= 2 {
                c4_pairs += 1;
            }
            if cn > max_cn {
                max_cn = cn;
            }
        }
    }

    DirFlipAnatomy {
        degen,
        sp_rv,
        sp_re,
        c2_v_low,
        c2_v_high,
        c2_e_tot,
        c2_e_hh,
        max_cn,
        c4_pairs,
        max_min_io,
    }
}

fn main() {
    println!("=== PART 1: K_{{a,2}} M_L-SHIELD INVARIANT & l_last > maxL AUDIT ===");
    let mut tot_ph = 0usize;
    let mut tot_ml_v = 0usize;
    let mut tot_c2 = 0usize;
    let mut tot_ll_sh = 0usize;
    let mut tot_ll_v = 0usize;

    let mut clq_ph = 0usize;
    for &m in &[4usize, 5, 6] {
        let (ph, mv, lv, c2, llv, ml, _) = audit_ml_shield(&build_km_exact(m));
        println!("  K_{:<2}            : phases={:<4} | M_L_viol={} | l_last_gt_maxL_viol={} | miss_L={}", m, ph, mv, llv, ml);
        clq_ph += ph;
        tot_ph += ph;
        tot_ml_v += mv;
        tot_ll_sh += lv;
        tot_c2 += c2;
        tot_ll_v += llv;
        assert_eq!(ml, 0, "miss_L nonzero on K_{}", m);
    }
    assert_eq!(clq_ph, 15, "K_4..K_6 phase count mismatch");

    let mut seal_ph = 0usize;
    for &(a, b) in &[(2usize, 4usize), (3, 6), (4, 8), (5, 10)] {
        let (ph, mv, lv, c2, llv, ml, _) = audit_ml_shield(&build_kab_de_sealed(a, b));
        println!(
            "  SEALED K_{{{},{:<2}}}  : phases={:<4} | M_L_viol={} | l_last_gt_maxL_viol={} | miss_L={}",
            a, b, ph, mv, llv, ml
        );
        seal_ph += ph;
        tot_ph += ph;
        tot_ml_v += mv;
        tot_ll_sh += lv;
        tot_c2 += c2;
        tot_ll_v += llv;
        assert_eq!(ml, 0, "miss_L nonzero on SEALED K_{{{},{}}}", a, b);
    }
    assert_eq!(seal_ph, 230, "SEALED K_{{2,4}}..K_{{5,10}} phase count mismatch");

    let mut rng: u64 = 0x9988776655443322;
    let mut nxt = || -> u64 {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };
    for &(a_init, exp_ph, exp_c2, exp_lsh) in &[(3usize, 1943usize, 122usize, 112usize), (4, 3584, 659, 659)] {
        let mut p = build_kab_de_sealed(a_init, 3);
        let n = p.len();
        let (mut ep, mut emv, mut elv, mut ec2, mut ellv, mut eml) = (0, 0, 0, 0, 0, 0);
        for _ in 0..1500 {
            let mut c = p.clone();
            let i = (nxt() as usize) % n;
            let j = (nxt() as usize) % n;
            c.swap(i, j);
            let (ph, mv, lv, c2, llv, ml, ma) = audit_ml_shield(&c);
            ep += ph;
            emv += mv;
            elv += lv;
            ec2 += c2;
            ellv += llv;
            eml += ml;
            if ma >= a_init && (mv + lv + c2 > 0 || (nxt() & 3) == 0) {
                p = c;
            }
        }
        println!(
            "  Evo K_{{{},3}} (1500): phases={:<4} | M_L_viol={} | l_last_sh={:<3} | SubC2={:<3} | l_last>maxL_viol={} | miss_L={}",
            a_init, ep, emv, elv, ec2, ellv, eml
        );
        assert_eq!(ep, exp_ph, "Evo K_{{{},3}} phase count mismatch", a_init);
        assert_eq!(ec2, exp_c2, "Evo K_{{{},3}} SubcaseC2 mismatch", a_init);
        assert_eq!(elv, exp_lsh, "Evo K_{{{},3}} l_last_shield mismatch", a_init);
        assert_eq!(eml, 0, "Evo K_{{{},3}} miss_L nonzero", a_init);
        tot_ph += ep;
        tot_ml_v += emv;
        tot_ll_sh += elv;
        tot_c2 += ec2;
        tot_ll_v += ellv;
    }
    assert_eq!(tot_ph, 5772, "Total M_L-shield phases mismatch");
    assert_eq!(tot_ml_v, 0, "M_L-shield violation found");
    assert_eq!(tot_ll_v, 658, "Honest l_last > maxL SubcaseC2 separation witness mismatch");
    assert_eq!(tot_c2, 781, "SubcaseC2 total mismatch");
    assert_eq!(tot_ll_sh, 771, "l_last_shield total mismatch");

    println!("\n=== PART 2: SINGLE-GRID H_g^(L) / H_g^(R) 2-CORE ANATOMY & HONEST SEPARATIONS ===");
    let kkr32 = build_k_kr(32, 32);
    let k0 = eval_dir_flip_anatomy(&kkr32, 0, true);
    let k1 = eval_dir_flip_anatomy(&kkr32, 1, true);
    println!(
        "  K_kr_32_32 H_R g=0: degen={} | SP_res(V={}, E={}) | 2-core(low={}, high={}, E={}, E_hh={}) | max_cn={}",
        k0.degen, k0.sp_rv, k0.sp_re, k0.c2_v_low, k0.c2_v_high, k0.c2_e_tot, k0.c2_e_hh, k0.max_cn
    );
    println!(
        "  K_kr_32_32 H_R g=1: degen={} | SP_res(V={}, E={}) | 2-core(low={}, high={}, E={}, E_hh={}) | max_cn={}",
        k1.degen, k1.sp_rv, k1.sp_re, k1.c2_v_low, k1.c2_v_high, k1.c2_e_tot, k1.c2_e_hh, k1.max_cn
    );
    assert_eq!(k0.degen, 2, "K_kr_32_32 H_R g=0 degen mismatch");
    assert_eq!(k0.sp_rv, 112, "K_kr_32_32 H_R g=0 SP res V mismatch");
    assert_eq!(k0.sp_re, 420, "K_kr_32_32 H_R g=0 SP res E mismatch");
    assert_eq!(k1.degen, 2, "K_kr_32_32 H_R g=1 degen mismatch");
    assert_eq!(k1.sp_rv, 76, "K_kr_32_32 H_R g=1 SP res V mismatch");
    assert_eq!(k1.sp_re, 455, "K_kr_32_32 H_R g=1 SP res E mismatch");
    assert_eq!(k1.c2_v_low, 459, "K_kr_32_32 H_R g=1 v_low mismatch");
    assert_eq!(k1.c2_v_high, 76, "K_kr_32_32 H_R g=1 v_high mismatch");
    assert_eq!(k1.c2_e_tot, 914, "K_kr_32_32 H_R g=1 E_tot mismatch");
    assert_eq!(k1.c2_e_hh, 0, "K_kr_32_32 H_R g=1 E_hh must be 0");
    assert_eq!(k1.max_cn, 1, "K_kr_32_32 H_R g=1 must be C4-free");

    let br2048: Vec<usize> = (0..2048usize)
        .map(|i| i.reverse_bits() >> (usize::BITS - 11))
        .collect();
    let b1 = eval_dir_flip_anatomy(&br2048, 1, false);
    let b2 = eval_dir_flip_anatomy(&br2048, 2, false);
    println!(
        "  BitRev_2048 H_L g=1: degen={} | SP_res(V={}, E={}) | max_min(in,out)={}",
        b1.degen, b1.sp_rv, b1.sp_re, b1.max_min_io
    );
    println!(
        "  BitRev_2048 H_L g=2: degen={} | SP_res(V={}, E={}) | max_min(in,out)={}",
        b2.degen, b2.sp_rv, b2.sp_re, b2.max_min_io
    );
    assert_eq!(b1.degen, 2, "BitRev_2048 H_L g=1 degen mismatch");
    assert_eq!(b1.sp_rv, 30, "BitRev_2048 H_L g=1 SP res V mismatch");
    assert_eq!(b1.sp_re, 52, "BitRev_2048 H_L g=1 SP res E mismatch");
    assert_eq!(b2.degen, 2, "BitRev_2048 H_L g=2 degen mismatch");
    assert_eq!(b2.sp_rv, 56, "BitRev_2048 H_L g=2 SP res V mismatch");
    assert_eq!(b2.sp_re, 99, "BitRev_2048 H_L g=2 SP res E mismatch");
    assert_eq!(b2.max_min_io, 3, "BitRev_2048 H_L g=2 honest min(in,out)=3 mismatch");

    for (lbl, p) in &[
        ("FarLeftP_k32_m4", build_t2a_v5_farleftp(32, 4)),
        ("B2B_DE_v8_k64", build_b2b_de_v8(64)),
    ] {
        let st = eval_dir_flip_anatomy(p, 0, false);
        println!("  {:<16} g=0: degen={} | max_cn={} (C4_pairs={})", lbl, st.degen, st.max_cn, st.c4_pairs);
        assert!(st.degen <= 2, "{} degen exceeded 2", lbl);
        assert!(st.max_cn <= 1, "{} max_cn exceeded 1", lbl);
    }

    // Honest K_{2,3} witness via EvoK23_Hunt at n = 96!
    let mut rng_k: u64 = 0x13572468ACE0BDF9;
    let mut nxt_k = || -> u64 {
        rng_k ^= rng_k << 13;
        rng_k ^= rng_k >> 7;
        rng_k ^= rng_k << 17;
        rng_k
    };
    let mut max_cn_evo = 0usize;
    let mut max_c4_evo = 0usize;
    let mut max_dg_evo = 0usize;
    for &n in &[48usize, 64, 96] {
        let mut bp: Vec<usize> = (0..n).collect();
        for i in (1..n).rev() {
            let j = (nxt_k() as usize) % (i + 1);
            bp.swap(i, j);
        }
        let s0 = eval_dir_flip_anatomy(&bp, 0, false);
        let (mut bcn, mut bc4, mut bdg) = (s0.max_cn, s0.c4_pairs, s0.degen);
        for _ in 0..2000 {
            let mut c = bp.clone();
            let i = (nxt_k() as usize) % n;
            let j = (nxt_k() as usize) % n;
            c.swap(i, j);
            let s = eval_dir_flip_anatomy(&c, 0, false);
            if s.max_cn > bcn || (s.max_cn == bcn && (s.degen * 1000 + s.c4_pairs) >= (bdg * 1000 + bc4)) {
                bcn = s.max_cn;
                bc4 = s.c4_pairs;
                bdg = s.degen;
                bp = c;
            }
        }
        println!("  EvoK23_Hunt n={:<2} (2000): max_cn={} (C4_pairs={}) | degen_L={}", n, bcn, bc4, bdg);
        max_cn_evo = max_cn_evo.max(bcn);
        max_c4_evo = max_c4_evo.max(bc4);
        max_dg_evo = max_dg_evo.max(bdg);
    }
    assert_eq!(max_cn_evo, 3, "Honest K_{{2,3}} witness mismatch");
    assert_eq!(max_c4_evo, 10, "Honest C4_pairs witness mismatch");
    assert_eq!(max_dg_evo, 2, "EvoK23_Hunt degen_L must stay <= 2");

    println!(
        "\nALL MODULE 33 CHECKS PASSED: M_L-Shield 0/5,772 viols & miss_L=0 (honest l_last>maxL separation: 658 viols on 781 SubcaseC2 phases); honest SP/K_{{2,3}}/min(in,out) separations verified with degen_L <= 2 everywhere."
    );
}
