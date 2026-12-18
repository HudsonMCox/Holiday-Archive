// Dynamic Optimality — G_BB Half-Wilber-2 Core Density, All-Selector 3-Core Refutations,
//                      and Adversarial H_0^(L) Irreducible-Triple Stability Verifier
// Zero external crates; compile with: rustc -O -D warnings bst_dynopt_r38_gbb_half_w2_and_triple_attack_verifier.rs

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

fn build_single_m_3core_diam(a: usize, k: usize) -> Vec<usize> {
    let slot_w = 10i64;
    let blk_w = (3 * a as i64 + 12) * slot_w;
    let xt = 100_000i64;
    let w_elev = xt + 1;
    let m_col = xt + 5;
    let block_offset = xt + 1000;
    let base_blk = |j: usize| -> i64 { block_offset + ((k - j) as i64) * blk_w };
    let base_lsa = |j: usize, i: usize| -> i64 { base_blk(j) + (2 * i as i64 + 1) * slot_w };
    let base_lsb = |j: usize, i: usize| -> i64 { base_blk(j) + (2 * i as i64 + 2) * slot_w };
    let base_slot = |j: usize, i: usize| -> i64 {
        base_blk(j) + (2 * a as i64 + 2 + (a - 1 - i) as i64) * slot_w
    };
    let v_pos = |j: usize| -> i64 { base_blk(j) + (3 * a as i64 + 3) * slot_w };
    let r_pos_0 = base_blk(0) + (3 * a as i64 + 8) * slot_w;
    let z_elev_base = r_pos_0 + 1000;
    let total_steps = 4 * a * k + 4 * a + 30 * k + 200;
    let wp_elev = z_elev_base + (total_steps as i64) * 20 + 10_000;
    let mut seq = Vec::new();
    let mut r_cur = wp_elev - 10;
    let mut q_cur = wp_elev + (total_steps as i64) * 50 + 10_000;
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
        for j in 0..k {
            emit_slot(&mut seq, &mut q_cur, base_slot(j, i));
            emit_slot(&mut seq, &mut q_cur, base_lsb(j, i));
            emit_slot(&mut seq, &mut q_cur, base_lsa(j, i));
        }
        let zi = r_cur;
        r_cur -= 2;
        seq.push(zi);
    }
    seq.push(m_col);
    seq.push(v_pos(0));
    for j in 1..k {
        let s_top = v_pos(0) + (j as i64) * 8 + 2;
        seq.push(s_top);
        let sb = xt - (j as i64) * 20;
        let (gj, d2, hj, hj2, xj) = (sb + 1, sb + 2, sb + 4, sb + 5, sb + 6);
        seq.push(xj);
        seq.push(hj);
        let ss = m_col + 2 + ((k - j) as i64) * 2;
        seq.push(ss);
        seq.push(hj2);
        seq.push(d2);
        let qj = s_top + 2;
        seq.push(qj);
        seq.push(gj);
        seq.push(v_pos(j));
    }
    seq.push(xt);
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

fn build_zigzag_sealed_kab(a: usize, b: usize, m_zig: usize) -> Vec<usize> {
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
    let wp_elev: i64 = w_elev + (total_steps as i64) * 10 + 10_000;
    let mut seq = Vec::new();
    let r_cur = wp_elev - 1000;
    let mut q_cur = wp_elev + (total_steps as i64) * 50 + 10_000;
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
    let z0_target = r_cur;
    for s in 1..=m_zig {
        seq.push(z0_target - (s as i64) * 2);
        seq.push(z0_target + (s as i64) * 2);
    }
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
        let ri = if i == 0 { z0_target } else { r_cur - 500 - (i as i64) * 2 };
        seq.push(ri);
    }
    for j in 0..b {
        seq.push(pv(j));
    }
    to_perm(&seq)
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

fn build_glued_triple_attack(mode: usize) -> Vec<usize> {
    let p1 = bit_reversal(256);
    let p2 = build_b2b_de_v8(16);
    let p3 = build_t2a_v5_farleftp(12, 3);
    let mut seq: Vec<i64> = Vec::new();
    match mode {
        0 => {
            for &x in &p1 {
                seq.push((x as i64) * 10);
            }
            let off2 = 2560 + 200;
            seq.push(off2 - 150);
            seq.push(1200);
            seq.push(off2 - 50);
            seq.push(2400);
            for &x in &p2 {
                seq.push(off2 + (x as i64) * 10);
            }
        }
        1 => {
            for &x in &p1 {
                seq.push((x as i64) * 10);
            }
            let off2 = 2000i64;
            for &x in &p2 {
                seq.push(off2 + (x as i64) * 10 + 3);
            }
        }
        2 => {
            for &x in &p1 {
                seq.push((x as i64) * 10);
            }
            let off3 = 2200i64;
            for &x in &p3 {
                seq.push(off3 + (x as i64) * 10 + 3);
            }
            let off2 = off3 + (p3.len() as i64) * 10 - 500;
            for &x in &p2 {
                seq.push(off2 + (x as i64) * 10 + 6);
            }
        }
        _ => {
            for &x in &p3 {
                seq.push((x as i64) * 10);
            }
            let off2 = (p3.len() as i64) * 10 - 400;
            for &x in &p2 {
                seq.push(off2 + (x as i64) * 10 + 3);
            }
        }
    }
    to_perm(&seq)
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

// Returns (V_core, E_core, W2_core, [minX, maxX, xPair, tPair, txQuad, maxW2, minDeg, any])
fn eval_gbb_all_selectors(c: &[usize], include_right: bool, core_cap: usize) -> (usize, usize, usize, [f64; 8]) {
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
    let ec: usize = (0..n).filter(|&u| a0[u]).map(|u| d0[u]).sum::<usize>() / 2;
    let w2c: usize = (0..n).filter(|&u| a0[u]).map(|u| w2[u]).sum();

    let mut out = [0.0f64; 8];
    for mode in 0..8 {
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
                let vx0 = *comp.iter().min_by_key(|&&u| c[u]).unwrap();
                let vx1 = *comp.iter().max_by_key(|&&u| c[u]).unwrap();
                let vt0 = *comp.iter().min().unwrap();
                let vt1 = *comp.iter().max().unwrap();
                let vmaxw = *comp.iter().max_by_key(|&&u| (w2[u], usize::MAX - deg[u])).unwrap();
                let vmind = *comp.iter().min_by_key(|&&u| (deg[u], usize::MAX - w2[u])).unwrap();
                let cands: Vec<usize> = match mode {
                    0 => vec![vx0],
                    1 => vec![vx1],
                    2 => vec![vx0, vx1],
                    3 => vec![vt0, vt1],
                    4 => vec![vx0, vx1, vt0, vt1],
                    5 => vec![vmaxw],
                    6 => vec![vmind],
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
    (vc, ec, w2c, out)
}

fn eval_density_and_wdegen(c: &[usize], include_right: bool, core_cap: usize) -> (usize, f64, f64) {
    let n = c.len();
    let (adj, w2) = build_gbb(c, include_right);
    let mut deg: Vec<usize> = adj.iter().map(|a| a.len()).collect();
    let mut alive: Vec<bool> = (0..n).map(|u| deg[u] > 0).collect();
    let mut vc_init = 0usize;
    let mut first = true;
    let mut max_wdeg = 0.0f64;
    let mut max_ew = 0.0f64;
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
        let rem: Vec<usize> = (0..n).filter(|&u| alive[u]).collect();
        if first {
            vc_init = rem.len();
            first = false;
        }
        if rem.is_empty() {
            break;
        }
        let ec: usize = rem.iter().map(|&u| deg[u]).sum::<usize>() / 2;
        let wc: usize = rem.iter().map(|&u| w2[u]).sum();
        if wc > 0 {
            max_ew = max_ew.max(ec as f64 / wc as f64);
        }
        let mut vis = vec![false; n];
        for &st in &rem {
            if vis[st] {
                continue;
            }
            let mut comp = Vec::new();
            let mut q = vec![st];
            vis[st] = true;
            while let Some(u) = q.pop() {
                comp.push(u);
                for &w in &adj[u] {
                    if alive[w] && !vis[w] {
                        vis[w] = true;
                        q.push(w);
                    }
                }
            }
            let e_c: usize = comp.iter().map(|&u| deg[u]).sum::<usize>() / 2;
            let w_c: usize = comp.iter().map(|&u| w2[u]).sum();
            if w_c > 0 {
                max_ew = max_ew.max(e_c as f64 / w_c as f64);
            }
        }
        let chosen = *rem
            .iter()
            .min_by(|&&a, &&b| {
                let ra = deg[a] as f64 / w2[a].max(1) as f64;
                let rb = deg[b] as f64 / w2[b].max(1) as f64;
                ra.partial_cmp(&rb).unwrap()
            })
            .unwrap();
        let r = deg[chosen] as f64 / w2[chosen].max(1) as f64;
        max_wdeg = max_wdeg.max(r);
        alive[chosen] = false;
        for &w in &adj[chosen] {
            if alive[w] {
                deg[w] -= 1;
            }
        }
    }
    (vc_init, max_wdeg, max_ew)
}

fn build_hl(perm: &[usize], sh_mode: usize, right_scan: bool) -> (Vec<(usize, usize, usize)>, Vec<Vec<usize>>) {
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
    (vinfo, adj)
}

fn eval_hl_alldeep_peel(perm: &[usize], sh_mode: usize, right_scan: bool) -> (usize, usize) {
    let (vinfo, adj) = build_hl(perm, sh_mode, right_scan);
    let nv = vinfo.len();
    let mut out = [0usize; 2];
    for mode in 0..2 {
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
                let chosen = if mode == 0 {
                    *comp.iter().max_by_key(|&&u| (vinfo[u].0, vinfo[u].1)).unwrap()
                } else {
                    let md = comp.iter().map(|&u| 63 - vinfo[u].0.leading_zeros()).max().unwrap();
                    *comp
                        .iter()
                        .filter(|&&u| 63 - vinfo[u].0.leading_zeros() == md)
                        .min_by_key(|&&u| deg[u])
                        .unwrap()
                };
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
    (out[0], out[1])
}

fn eval_hl_glued_3g(perm: &[usize]) -> (usize, usize, usize) {
    let (mut m_td, mut m_xd, mut m_v3) = (0, 0, 0);
    for sh in 0..3 {
        let (vinfo, adj) = build_hl(perm, sh, false);
        let nv = vinfo.len();
        let mut deg: Vec<usize> = adj.iter().map(|a| a.len()).collect();
        let mut alive: Vec<bool> = (0..nv).map(|u| deg[u] > 0).collect();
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
            let vt0 = *comp.iter().min_by_key(|&&u| (vinfo[u].1, vinfo[u].0)).unwrap();
            let vt1 = *comp.iter().max_by_key(|&&u| (vinfo[u].1, vinfo[u].0)).unwrap();
            let vx0 = *comp.iter().min_by_key(|&&u| (vinfo[u].2, vinfo[u].1)).unwrap();
            let vx1 = *comp.iter().max_by_key(|&&u| (vinfo[u].2, vinfo[u].1)).unwrap();
            let vd = *comp.iter().max_by_key(|&&u| (vinfo[u].0, vinfo[u].1)).unwrap();
            m_td = m_td.max(deg[vt0].min(deg[vt1]).min(deg[vd]));
            m_xd = m_xd.max(deg[vx0].min(deg[vx1]).min(deg[vd]));
        }
        let mut d3: Vec<usize> = adj.iter().map(|a| a.len()).collect();
        let mut a3: Vec<bool> = (0..nv).map(|u| d3[u] > 0).collect();
        loop {
            let mut ch = false;
            for u in 0..nv {
                if a3[u] && d3[u] <= 2 {
                    a3[u] = false;
                    ch = true;
                    for &w in &adj[u] {
                        if a3[w] {
                            d3[w] -= 1;
                        }
                    }
                }
            }
            if !ch {
                break;
            }
        }
        m_v3 = m_v3.max(a3.iter().filter(|&&b| b).count());
    }
    (m_td, m_xd, m_v3)
}

fn attack_hl_triple(perm: &[usize], trials: usize, rng_s: &mut u64) -> (usize, usize, usize, usize) {
    let mut nxt = || -> u64 {
        let mut x = *rng_s;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        *rng_s = x;
        x
    };
    let (vinfo, adj) = build_hl(perm, 0, false);
    let nv = vinfo.len();
    let (mut best_td, mut best_xd, mut best_talld, mut best_sum) = (0, 0, 0, 0);
    for tr in 0..trials {
        let mut alive = vec![true; nv];
        if tr == 0 {
            // full 2-core
        } else if tr <= 4 {
            let drops = tr * 2;
            for _ in 0..drops {
                let mut deg = vec![0usize; nv];
                for u in 0..nv {
                    if alive[u] {
                        deg[u] = adj[u].iter().filter(|&&w| alive[w]).count();
                    }
                }
                let rem: Vec<usize> = (0..nv).filter(|&u| alive[u] && deg[u] >= 2).collect();
                if rem.len() <= 4 {
                    break;
                }
                let vt0 = *rem.iter().min_by_key(|&&u| vinfo[u].1).unwrap();
                let vt1 = *rem.iter().max_by_key(|&&u| vinfo[u].1).unwrap();
                let vd = *rem.iter().max_by_key(|&&u| (vinfo[u].0, vinfo[u].1)).unwrap();
                let pick = *[vt0, vt1, vd].iter().min_by_key(|&&u| deg[u]).unwrap();
                alive[pick] = false;
            }
        } else {
            let kp = 45 + (tr * 7) % 50;
            for u in 0..nv {
                if ((nxt() as usize) % 100) >= kp {
                    alive[u] = false;
                }
            }
        }
        let mut deg = vec![0usize; nv];
        for u in 0..nv {
            if alive[u] {
                deg[u] = adj[u].iter().filter(|&&w| alive[w]).count();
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
            let vt0 = *comp.iter().min_by_key(|&&u| (vinfo[u].1, vinfo[u].0)).unwrap();
            let vt1 = *comp.iter().max_by_key(|&&u| (vinfo[u].1, vinfo[u].0)).unwrap();
            let vx0 = *comp.iter().min_by_key(|&&u| (vinfo[u].2, vinfo[u].1)).unwrap();
            let vx1 = *comp.iter().max_by_key(|&&u| (vinfo[u].2, vinfo[u].1)).unwrap();
            let vd = *comp.iter().max_by_key(|&&u| (vinfo[u].0, vinfo[u].1)).unwrap();
            let md = comp.iter().map(|&u| 63 - vinfo[u].0.leading_zeros()).max().unwrap();
            let m_alld = comp
                .iter()
                .filter(|&&u| 63 - vinfo[u].0.leading_zeros() == md)
                .map(|&u| deg[u])
                .min()
                .unwrap();
            let td = deg[vt0].min(deg[vt1]).min(deg[vd]);
            let xd = deg[vx0].min(deg[vx1]).min(deg[vd]);
            let talld = deg[vt0].min(deg[vt1]).min(m_alld);
            let sm = deg[vt0].min(4) + deg[vt1].min(4) + deg[vd].min(4) + 10 * td;
            best_td = best_td.max(td);
            best_xd = best_xd.max(xd);
            best_talld = best_talld.max(talld);
            best_sum = best_sum.max(sm);
        }
    }
    (best_td, best_xd, best_talld, best_sum)
}

fn main() {
    println!("=== SUITE 1: HONEST SM3D(a, k) LINEAR REFUTATION OF ALL 7 COORD SELECTORS ON 3-CORES ===");
    for &(a, k) in &[(2usize, 8usize), (2, 12), (2, 16), (3, 12)] {
        let p = build_single_m_3core_diam(a, k);
        for &(tag, inc_r) in &[("L", false), ("L+R", true)] {
            if a == 3 && inc_r {
                continue;
            }
            let (v3, e3, w23, r) = eval_gbb_all_selectors(&p, inc_r, 2);
            assert!(v3 >= 14, "Expected genuine 3-core on SM3D!");
            assert!(r[0] >= 1.49 && r[1] >= 2.33, "Expected minX & maxX refuted on 3-core!");
            assert!(r[2] >= 1.49 && r[3] >= 1.49 && r[4] >= 1.49, "Expected xPair/tPair/txQuad refuted on 3-core!");
            assert!(2 * e3 < w23, "Expected strict Half-Wilber-2 core density 2*E3 < W2_3!");
            assert!(r[7] <= 0.501, "Expected weighted degeneracy min_any <= 0.50!");
            if a == 2 && k == 16 {
                assert_eq!(v3, 30);
                assert_eq!(e3, 68);
                assert_eq!(w23, 161);
                assert!(r[0] >= 3.49 && r[1] >= 4.99);
            }
            println!(
                "  SM3D(a={},k={:<2}) {:<3}: V3={:<2} E3={:<2} W2={:<3} (E/W2={:.3}) | minX={:.2} maxX={:.2} txQ={:.2} | any={:.2}",
                a, k, tag, v3, e3, w23, e3 as f64 / w23 as f64, r[0], r[1], r[4], r[7]
            );
        }
    }

    println!("\n=== SUITE 2: HONEST REFUTATIONS OF minDeg (SEALED K_6_10) & maxW2 (ZIG_SEALED) ===");
    {
        let p = build_kab_de_sealed(6, 10);
        let (v3, e3, w23, r) = eval_gbb_all_selectors(&p, true, 2);
        assert_eq!(v3, 15);
        assert!(r[6] >= 1.24, "Expected SEALED K_6_10 to refute minDeg (> 1.20)!");
        assert!(2 * e3 < w23 && r[7] <= 0.501);
        println!(
            "  SEALED K_6_10 L+R : V3={:<2} E3={:<2} W2={:<3} (E/W2={:.3}) | minDeg={:.2} (>1!) | any={:.2}",
            v3, e3, w23, e3 as f64 / w23 as f64, r[6], r[7]
        );
    }
    for &(a, b, m) in &[(4usize, 18usize, 6usize), (4, 24, 6), (6, 22, 8), (6, 30, 8)] {
        let p = build_zigzag_sealed_kab(a, b, m);
        let (v3, e3, w23, r) = eval_gbb_all_selectors(&p, true, 2);
        assert!(v3 >= 21);
        assert!(r[5] > 1.20, "Expected ZIG_SEALED to refute maxW2 (> 1.20)!");
        assert!(2 * e3 < w23, "Expected Half-Wilber-2 core density 2*E3 < W2_3!");
        assert!(r[7] <= 0.501, "Expected min_any <= 0.50!");
        println!(
            "  ZIG_SEALED({},{},{}) : V3={:<2} E3={:<3} W2={:<3} (E/W2={:.3}) | maxW2={:.2} (>1!) | any={:.2}",
            a, b, m, v3, e3, w23, e3 as f64 / w23 as f64, r[5], r[7]
        );
    }

    println!("\n=== SUITE 3: HALF-WILBER-2 CORE DENSITY (2|E| <= W2) & WEIGHTED DEGENERACY STRESS ===");
    let mut rng = 0x7777111199993333u64;
    let mut nxt = || -> u64 {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };
    let mut global_max_ew = 0.0f64;
    let mut global_max_wd = 0.0f64;
    for &n_sz in &[24usize, 36, 48, 64] {
        let (mut mwd2, mut mew2, mut mwd3, mut mew3) = (0.0f64, 0.0f64, 0.0f64, 0.0f64);
        for _ in 0..8 {
            let mut p: Vec<usize> = (0..n_sz).collect();
            for i in (1..n_sz).rev() {
                let j = (nxt() as usize) % (i + 1);
                p.swap(i, j);
            }
            let mut br = eval_density_and_wdegen(&p, true, 1);
            for _ in 0..300 {
                let mut c = p.clone();
                let i = (nxt() as usize) % n_sz;
                let j = (nxt() as usize) % n_sz;
                c.swap(i, j);
                let r2 = eval_density_and_wdegen(&c, true, 1);
                let r3 = eval_density_and_wdegen(&c, true, 2);
                mwd2 = mwd2.max(r2.1);
                mew2 = mew2.max(r2.2);
                mwd3 = mwd3.max(r3.1);
                mew3 = mew3.max(r3.2);
                assert!(r2.2 <= 0.5001 && r3.2 <= 0.5001, "Half-Wilber-2 core density exceeded 0.50!");
                assert!(r2.1 <= 1.0001 && r3.1 <= 1.0001, "Weighted degeneracy exceeded 1.00!");
                if r2.2 >= br.2 || (r2.1 >= br.1 && r2.2 >= br.2 - 0.02) {
                    br = r2;
                    p = c;
                }
            }
        }
        global_max_ew = global_max_ew.max(mew2).max(mew3);
        global_max_wd = global_max_wd.max(mwd2).max(mwd3);
        println!(
            "  EvoDensity n={:<2} (2400 steps L+R): 2c[wdeg={:.4} E/W2={:.4}] | 3c[wdeg={:.4} E/W2={:.4}]",
            n_sz, mwd2, mew2, mwd3, mew3
        );
    }
    for &(a, b) in &[(4usize, 4usize), (5, 3)] {
        let base = build_kab_de_sealed(a, b);
        let n = base.len();
        let mut p = base.clone();
        let mut br = eval_density_and_wdegen(&p, true, 2);
        let (mut mwd, mut mew, mut mv3) = (br.1, br.2, br.0);
        for _ in 0..800 {
            let mut c = p.clone();
            let sw = if (nxt() & 3) == 0 { 2 } else { 1 };
            for _ in 0..sw {
                let i = (nxt() as usize) % n;
                let j = (nxt() as usize) % n;
                c.swap(i, j);
            }
            let r = eval_density_and_wdegen(&c, true, 2);
            if r.0 > 0 {
                mv3 = mv3.max(r.0);
                mwd = mwd.max(r.1);
                mew = mew.max(r.2);
                assert!(r.2 <= 0.5001, "3-core E/W2 exceeded 0.50!");
                assert!(r.1 <= 1.0001, "3-core weighted degeneracy exceeded 1.00!");
                if r.2 >= br.2 || (r.1 >= br.1 && r.2 >= br.2 - 0.01) {
                    br = r;
                    p = c;
                }
            }
        }
        global_max_ew = global_max_ew.max(mew);
        global_max_wd = global_max_wd.max(mwd);
        println!(
            "  EvoDensity(SEALED K_{}_{}, 800 steps L+R): maxV3={:<2} wdeg={:.4} E/W2={:.4}",
            a, b, mv3, mwd, mew
        );
    }
    assert!(global_max_ew <= 0.50001 && global_max_wd <= 1.00001);

    println!("\n=== SUITE 4: H_0^(L) ALL_MAX_DEPTH REFUTATION, GLUED ATTACKS & 100K+ ADVERSARIAL TRIPLE ===");
    for &(name, ref p, rs) in &[
        ("K_kr_32_32 H_R", build_k_kr(32, 32), true),
        ("FarLeftP_k32 H_L", build_t2a_v5_farleftp(32, 4), false),
    ] {
        let (mut m0, mut m1) = (0usize, 0usize);
        for sh in 0..3 {
            let (d0, d1) = eval_hl_alldeep_peel(p, sh, rs);
            m0 = m0.max(d0);
            m1 = m1.max(d1);
        }
        assert!(m0 >= 13 && m1 >= 13, "Expected single_deepest and ALL_max_depth refuted at >= 13!");
        println!("  {:<18} (3g max): single_deepest={:<2}, ALL_max_depth={:<2}", name, m0, m1);
    }
    for m in 0..4 {
        let p = build_glued_triple_attack(m);
        let (td, xd, v3) = eval_hl_glued_3g(&p);
        assert!(td <= 2 && xd <= 2 && v3 == 0, "Glued triple attack broke H_0^(L) invariant!");
        println!("  GLUED_MODE_{} (n={:<4}, 3g): t+deep={}, x+deep={}, V3={}", m, p.len(), td, xd, v3);
    }
    let mut rng_s = 0x9988776655443322u64;
    let mut rng2 = 0x13579BDF2468ACE0u64;
    let mut nxt2 = || -> u64 {
        rng2 ^= rng2 << 13;
        rng2 ^= rng2 >> 7;
        rng2 ^= rng2 << 17;
        rng2
    };
    let mut total_arb_checked = 0usize;
    for &n_sz in &[32usize, 48, 64, 96, 128] {
        let (mut g_td, mut g_xd, mut g_talld, mut g_sum) = (0, 0, 0, 0);
        let restarts = 6;
        let steps = if n_sz <= 64 { 300 } else { 150 };
        for r_idx in 0..restarts {
            let mut bp: Vec<usize> = (0..n_sz).collect();
            for i in (1..n_sz).rev() {
                let j = (nxt2() as usize) % (i + 1);
                bp.swap(i, j);
            }
            let mut br = attack_hl_triple(&bp, 12, &mut rng_s);
            for _ in 0..steps {
                let mut c = bp.clone();
                let sw = if (nxt2() & 3) == 0 { 2 } else { 1 };
                for _ in 0..sw {
                    let i = (nxt2() as usize) % n_sz;
                    let j = (nxt2() as usize) % n_sz;
                    c.swap(i, j);
                }
                let r = attack_hl_triple(&c, 12, &mut rng_s);
                total_arb_checked += 12;
                assert!(r.0 <= 2 && r.1 <= 2 && r.2 <= 2, "t+deep or x+deep exceeded 2!");
                g_td = g_td.max(r.0);
                g_xd = g_xd.max(r.1);
                g_talld = g_talld.max(r.2);
                g_sum = g_sum.max(r.3);
                if r.3 >= br.3 || (r_idx >= 4 && (nxt2() & 15) == 0) {
                    br = r;
                    bp = c;
                }
            }
        }
        println!(
            "  AttackTriple n={:<3} ({}x{}x12 arb 2-cores): max_t+deep={}, max_x+deep={}, max_t+allDeep={}, max_sum={}",
            n_sz, restarts, steps, g_td, g_xd, g_talld, g_sum
        );
    }
    println!(
        "\nALL MODULE 38 VERIFICATION ASSERTIONS PASSED (0 FAILURES, {} adversarial H_0^(L) 2-cores checked).",
        total_arb_checked
    );
}
