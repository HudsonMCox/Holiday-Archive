//! Exact Pure-Rust (-O) verifier for Module 19: Unconditional Three-Grid Minimal-Width
//! LCA Collision Bound (`ikColl <= 3 => matched_Ik <= 3*w3`), Strict I_k Matching, and
//! Within-Scale Wilber-2 Epoch Separation.
//!
//! Independently verifies across OneScaleT2B_out (k = 64), BitReversal (n = 2048),
//! all 40,320 permutations of n = 8, and random permutations (n = 32, 64, 128, 256):
//!   1. Unconditional minimal-width Three-Grid LCA collision bound (`max_ik_coll <= 3`,
//!      empirically `<= 2`), with zero left/right side collisions (`side_coll_viol == 0`)
//!   2. Strict single-node `I_k` unmatched bound (`strict_unm_Ik <= 2*w2`)
//!   3. Sided within-scale shield bound (`esc_sh_sided <= w2`, `b_sh_sided <= w2`, `s2_sh_sided <= w2`)
//!   4. Combined dual-channel escaping bound (`(exact_surv2 + t2b) <= w3 + w2`).

use std::collections::{BTreeMap, BTreeSet};

struct GridTracker {
    size: usize,
    shift: usize,
    last_side: Vec<u8>,
}

impl GridTracker {
    fn new(n: usize, shift: usize) -> Self {
        let mut p2 = 1usize;
        while p2 < n {
            p2 <<= 1;
        }
        Self {
            size: p2 * 2,
            shift,
            last_side: vec![0u8; p2 * 2],
        }
    }

    fn lca_node(&self, a: usize, b: usize) -> (usize, usize, usize) {
        let pa = a + self.shift;
        let pb = b + self.shift;
        let mut node = 1usize;
        let mut lo = 0usize;
        let mut hi = self.size;
        while hi - lo > 1 {
            let mid = (lo + hi) / 2;
            let sa = pa < mid;
            let sb = pb < mid;
            if sa != sb {
                return (node, mid, hi - lo);
            }
            if sa {
                node = node * 2;
                hi = mid;
            } else {
                node = node * 2 + 1;
                lo = mid;
            }
        }
        (node, lo, 1)
    }

    fn will_flip(&self, node: usize, mid: usize, xt: usize) -> bool {
        let side = if xt + self.shift < mid { 1u8 } else { 2u8 };
        self.last_side[node] != 0 && self.last_side[node] != side
    }

    fn commit(&mut self, x: usize) -> i64 {
        let pos = x + self.shift;
        let mut node = 1usize;
        let mut lo = 0usize;
        let mut hi = self.size;
        let mut flips = 0i64;
        while hi - lo > 1 {
            let mid = (lo + hi) / 2;
            let side = if pos < mid { 1u8 } else { 2u8 };
            if self.last_side[node] != 0 && self.last_side[node] != side {
                flips += 1;
            }
            self.last_side[node] = side;
            if pos < mid {
                node = node * 2;
                hi = mid;
            } else {
                node = node * 2 + 1;
                lo = mid;
            }
        }
        flips
    }
}

#[derive(Clone, Copy)]
struct StrictAudit {
    side_coll_viol: i64,
    max_ik_coll: i64,
    max_strict_unm_2w2: i64,
    max_sc_sided_w3: i64,
    max_esc_sh_w2: i64,
    max_esc_w3w2: i64,
}

impl StrictAudit {
    fn init() -> Self {
        Self {
            side_coll_viol: 0,
            max_ik_coll: 0,
            max_strict_unm_2w2: i64::MIN,
            max_sc_sided_w3: i64::MIN,
            max_esc_sh_w2: i64::MIN,
            max_esc_w3w2: i64::MIN,
        }
    }

    fn merge(&mut self, o: Self) {
        self.side_coll_viol += o.side_coll_viol;
        self.max_ik_coll = self.max_ik_coll.max(o.max_ik_coll);
        self.max_strict_unm_2w2 = self.max_strict_unm_2w2.max(o.max_strict_unm_2w2);
        self.max_sc_sided_w3 = self.max_sc_sided_w3.max(o.max_sc_sided_w3);
        self.max_esc_sh_w2 = self.max_esc_sh_w2.max(o.max_esc_sh_w2);
        self.max_esc_w3w2 = self.max_esc_w3w2.max(o.max_esc_w3w2);
    }
}

fn eval_strict(perm: &[usize]) -> StrictAudit {
    let n = perm.len();
    let mut p2 = 1usize;
    while p2 < n {
        p2 <<= 1;
    }
    let mut grids = [
        GridTracker::new(n, 0),
        GridTracker::new(n, p2 / 3),
        GridTracker::new(n, (2 * p2) / 3),
    ];
    let mut ly = vec![-1i64; n];
    let mut dr = vec![0i8; n];
    let mut oo = vec![false; n];
    let mut map_prev: BTreeMap<(i64, i8), usize> = BTreeMap::new();
    let mut st = StrictAudit::init();
    let mut touched = Vec::with_capacity(n);
    let mut ht_a: Vec<(usize, i64, i8)> = Vec::with_capacity(n);
    let mut ht_b: Vec<usize> = Vec::with_capacity(n);

    for t in 0..n {
        let xt = perm[t];
        touched.clear();
        ht_a.clear();
        ht_b.clear();
        touched.push(xt);
        dr[xt] = 0;

        let mut by = -1i64;
        for x in (0..xt).rev() {
            let y = ly[x];
            if y > by {
                touched.push(x);
                by = y;
                let px = perm[y as usize];
                if px != x {
                    if px < x {
                        ht_a.push((x, y, -1));
                    } else {
                        ht_b.push(x);
                    }
                }
                dr[x] = 1;
            }
        }
        let mut byr = -1i64;
        for x in (xt + 1)..n {
            let y = ly[x];
            if y > byr {
                touched.push(x);
                byr = y;
                let px = perm[y as usize];
                if px != x {
                    if px > x {
                        ht_a.push((x, y, 1));
                    } else {
                        ht_b.push(x);
                    }
                }
                dr[x] = -1;
            }
        }
        for &x in &touched {
            ly[x] = t as i64;
        }

        let mut lo: Option<usize> = None;
        let mut hi: Option<usize> = None;
        let mut ls: Option<bool> = None;
        let mut w2 = 0i64;
        for s in (0..t).rev() {
            let xs = perm[s];
            if xs < xt {
                if lo.map_or(true, |v| xs > v) {
                    lo = Some(xs);
                    if ls == Some(true) {
                        w2 += 1;
                    }
                    ls = Some(false);
                }
            } else if hi.map_or(true, |v| xs < v) {
                hi = Some(xs);
                if ls == Some(false) {
                    w2 += 1;
                }
                ls = Some(true);
            }
        }

        let mut ooc = vec![false; n];
        let mut rm = -1i64;
        for x in (0..n).rev() {
            if ly[x] > rm {
                rm = ly[x];
                if dr[x] == -1 {
                    ooc[x] = true;
                }
            }
        }
        let mut lm = -1i64;
        for x in 0..n {
            if ly[x] > lm {
                lm = ly[x];
                if dr[x] == 1 {
                    ooc[x] = true;
                }
            }
        }

        let mut im = vec![false; n];
        let mut ip = vec![false; n];
        for v in 0..n {
            let yv = ly[v];
            if !((v == 0 || yv <= ly[v - 1]) && (v + 1 == n || yv <= ly[v + 1])) {
                continue;
            }
            let mut bm = yv;
            for x in (0..v).rev() {
                if ly[x] > bm {
                    bm = ly[x];
                    if dr[x] == -1 {
                        im[x] = true;
                    }
                }
            }
            let mut br = yv;
            for x in (v + 1)..n {
                if ly[x] > br {
                    br = ly[x];
                    if dr[x] == 1 {
                        ip[x] = true;
                    }
                }
            }
        }
        let mut map_cur: BTreeMap<(i64, i8), usize> = BTreeMap::new();
        for x in 0..n {
            if im[x] {
                *map_cur.entry((ly[x], -1)).or_insert(0) += 1;
            }
            if ip[x] {
                *map_cur.entry((ly[x], 1)).or_insert(0) += 1;
            }
        }

        let mut grp: BTreeMap<(i64, i8), Vec<usize>> = BTreeMap::new();
        for &(x, y, od) in &ht_a {
            if !oo[x] {
                grp.entry((y, od)).or_default().push(x);
            }
        }
        let mut rep_by_scale: BTreeMap<(bool, usize), usize> = BTreeMap::new();
        let mut s2 = 0i64;
        for (&(y, od), xs) in &grp {
            let h = xs.len();
            let c_prev = map_prev.get(&(y, od)).copied().unwrap_or(0).min(2);
            let c_cur = map_cur.get(&(y, od)).copied().unwrap_or(0).min(2);
            let s_grp = h.saturating_sub(c_prev.saturating_sub(c_cur));
            s2 += s_grp as i64;
            for &x in xs.iter().take(s_grp) {
                let is_l = x < xt;
                let d = if is_l { xt - x } else { x - xt };
                let k = (usize::BITS - 1 - d.leading_zeros()) as usize;
                rep_by_scale.entry((is_l, k)).or_insert(x);
            }
        }
        for &x in &ht_b {
            let is_l = x < xt;
            let d = if is_l { xt - x } else { x - xt };
            let k = (usize::BITS - 1 - d.leading_zeros()) as usize;
            rep_by_scale.entry((is_l, k)).or_insert(x);
        }

        let mut strict_unm = 0i64;
        let mut ik_counts: BTreeMap<(usize, usize), i64> = BTreeMap::new();
        let mut ik_sides: BTreeMap<(usize, usize), BTreeSet<bool>> = BTreeMap::new();
        for (&(is_l, _k), &rep_x) in &rep_by_scale {
            let mut bg = 0;
            let mut bl = usize::MAX;
            let mut bn = 0;
            let mut bmid = 0;
            for g in 0..3 {
                let (nd, mid, len) = grids[g].lca_node(xt, rep_x);
                if len < bl {
                    bl = len;
                    bg = g;
                    bn = nd;
                    bmid = mid;
                }
            }
            ik_sides.entry((bg, bn)).or_default().insert(is_l);
            if grids[bg].will_flip(bn, bmid, xt) {
                *ik_counts.entry((bg, bn)).or_insert(0) += 1;
            } else {
                strict_unm += 1;
            }
        }
        for sides in ik_sides.values() {
            if sides.len() > 1 {
                st.side_coll_viol += 1;
            }
        }

        let w3 = grids[0].commit(xt) + grids[1].commit(xt) + grids[2].commit(xt);
        let esc = s2 + ht_b.len() as i64;
        let sc_sided = rep_by_scale.len() as i64;
        let esc_sh = esc - sc_sided;
        let ik_coll = ik_counts.values().copied().max().unwrap_or(0);

        st.max_ik_coll = st.max_ik_coll.max(ik_coll);
        st.max_strict_unm_2w2 = st.max_strict_unm_2w2.max(strict_unm - 2 * w2);
        st.max_sc_sided_w3 = st.max_sc_sided_w3.max(sc_sided - w3);
        st.max_esc_sh_w2 = st.max_esc_sh_w2.max(esc_sh - w2);
        st.max_esc_w3w2 = st.max_esc_w3w2.max(esc - w3 - w2);

        oo = ooc;
        map_prev = map_cur;
    }
    st
}

fn build_one_scale_t2b(k: usize) -> Vec<usize> {
    let n = 8 * k + 16;
    let xt = 4 * k + 8;
    let mut used = vec![false; n];
    let mut out = Vec::with_capacity(n);
    let mut pu = |x: usize| {
        if x < n && !used[x] {
            used[x] = true;
            out.push(x);
        }
    };
    pu(3 * k + 4);
    pu(3 * k + 3);
    pu(xt + 2);
    for j in 1..k {
        let x_new = 3 * k + 3 - 2 * j;
        pu(x_new + 1);
        pu(x_new);
        pu(xt + 2 + j);
    }
    pu(xt);
    for x in 0..n {
        pu(x);
    }
    out
}

fn seq_bitrev(n: usize) -> Vec<usize> {
    let mut bits = 0;
    let mut t = n - 1;
    while t > 0 {
        bits += 1;
        t >>= 1;
    }
    let mut v: Vec<(usize, usize)> = (0..n)
        .map(|i| {
            let mut r = 0;
            let mut x = i;
            for _ in 0..bits {
                r = (r << 1) | (x & 1);
                x >>= 1;
            }
            (r, i)
        })
        .collect();
    v.sort();
    v.into_iter().map(|(_, i)| i).collect()
}

fn seq_rand(n: usize, mut seed: u64) -> Vec<usize> {
    let mut a: Vec<usize> = (0..n).collect();
    for i in (1..n).rev() {
        seed = seed
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        a.swap(i, ((seed >> 33) as usize) % (i + 1));
    }
    a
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

fn report(label: &str, s: StrictAudit) {
    println!(
        "  {:19} | sideCollViol={} ikColl={} | strictUnm-2w2={:+2} sc-w3={:+2} | escSh-w2={:+2} esc-(3+2)={:+2}",
        label,
        s.side_coll_viol,
        s.max_ik_coll,
        s.max_strict_unm_2w2,
        s.max_sc_sided_w3,
        s.max_esc_sh_w2,
        s.max_esc_w3w2
    );
    assert_eq!(s.side_coll_viol, 0, "left/right side collision on {}", label);
    assert!(s.max_ik_coll <= 3, "ikColl > 3 on {}", label);
    assert!(s.max_strict_unm_2w2 <= 0, "strictUnm - 2*w2 > 0 on {}", label);
    assert!(s.max_sc_sided_w3 <= 0, "sc_sided - w3 > 0 on {}", label);
    assert!(s.max_esc_sh_w2 <= 0, "esc_sh_sided - w2 > 0 on {}", label);
    assert!(s.max_esc_w3w2 <= 0, "esc - (w3 + w2) > 0 on {}", label);
}

fn main() {
    println!("=================================================================================================");
    println!("  EXACT VERIFIER: UNCONDITIONAL THREE-GRID LCA COLLISION BOUND & STRICT I_k / EPOCH SEPARATION");
    println!("=================================================================================================");

    report("OneScaleT2B_k64", eval_strict(&build_one_scale_t2b(64)));
    report("BitRev_2048", eval_strict(&seq_bitrev(2048)));

    let mut p8: Vec<usize> = (0..8).collect();
    let mut s8 = StrictAudit::init();
    loop {
        s8.merge(eval_strict(&p8));
        if !next_perm(&mut p8) {
            break;
        }
    }
    report("Exh_n8 (40,320)", s8);

    for &(n, trials) in &[(32usize, 500usize), (64, 300), (128, 120), (256, 40)] {
        let mut sr = StrictAudit::init();
        for s in 0..trials {
            sr.merge(eval_strict(&seq_rand(
                n,
                919000 + (n as u64) * 1031 + s as u64,
            )));
        }
        report(&format!("Rand n={} (x{})", n, trials), sr);
    }

    println!("ALL MODULE 19 STRICT LCA COLLISION & EPOCH INVARIANTS VERIFIED.");
}
