//! Exact Pure-Rust (-O) verifier for Module 15: Nested Multi-Hit Scale Decomposition,
//! Type-2B Opposite-Side Source Theorem, Pure-W3 Split Dominance, and Half-W2 Tightening.
//!
//! Independently verifies across BitReversal (n = 2048), Staircase (n = 1024), InterTwin (k = 320),
//! all 40,320 permutations of n = 8, and random permutations (n = 32, 64, 128, 256):
//!   1. Exact Type-2B opposite-side source law (`t2b_same_side_src_viol == 0`):
//!        left t2b hit (x < x_t) => perm[y] > x_t; right t2b hit (x > x_t) => perm[y] < x_t
//!   2. Split Pure-W3 dominance: `exact_surv2 <= w3` and `t2b <= w3`
//!   3. Funnel-chain ceiling: `t2b <= l_funnel + r_funnel`
//!   4. Half-W2 dual-channel ceiling: `2*(exact_surv2 + t2b) <= 2*w3 + w2`
//!   5. Pure-W3 + Phi_2 row bound: `(t2a + t2b) - 2*w3 + Delta_Phi2 <= 6`

use std::collections::{BTreeMap, BTreeSet};

struct DyadicTracker {
    size: usize,
    shift: usize,
    last_side: Vec<u8>,
}

impl DyadicTracker {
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

    fn step(&mut self, x: usize) -> i64 {
        let pos = x + self.shift;
        let mut node = 1usize;
        let mut lo = 0usize;
        let mut hi = self.size;
        let mut alts = 0i64;
        while hi - lo > 1 {
            let mid = (lo + hi) / 2;
            let side = if pos < mid { 1u8 } else { 2u8 };
            if self.last_side[node] != 0 && self.last_side[node] != side {
                alts += 1;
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
        alts
    }
}

#[derive(Clone, Copy)]
struct NestedStats {
    t2b_src_viol: i64,
    max_s2_minus_w3: i64,
    max_b_minus_w3: i64,
    max_b_minus_funnel: i64,
    max_2esc_minus_2w3_w2: i64,
    max_pure_2w3_p2: i64,
}

impl NestedStats {
    fn init() -> Self {
        Self {
            t2b_src_viol: 0,
            max_s2_minus_w3: i64::MIN,
            max_b_minus_w3: i64::MIN,
            max_b_minus_funnel: i64::MIN,
            max_2esc_minus_2w3_w2: i64::MIN,
            max_pure_2w3_p2: i64::MIN,
        }
    }

    fn merge(&mut self, o: Self) {
        self.t2b_src_viol += o.t2b_src_viol;
        self.max_s2_minus_w3 = self.max_s2_minus_w3.max(o.max_s2_minus_w3);
        self.max_b_minus_w3 = self.max_b_minus_w3.max(o.max_b_minus_w3);
        self.max_b_minus_funnel = self.max_b_minus_funnel.max(o.max_b_minus_funnel);
        self.max_2esc_minus_2w3_w2 = self.max_2esc_minus_2w3_w2.max(o.max_2esc_minus_2w3_w2);
        self.max_pure_2w3_p2 = self.max_pure_2w3_p2.max(o.max_pure_2w3_p2);
    }
}

fn eval_nested(perm: &[usize]) -> NestedStats {
    let n = perm.len();
    let mut p2 = 1usize;
    while p2 < n {
        p2 <<= 1;
    }
    let mut d0 = DyadicTracker::new(n, 0);
    let mut d1 = DyadicTracker::new(n, p2 / 3);
    let mut d2 = DyadicTracker::new(n, (2 * p2) / 3);

    let mut ly = vec![-1i64; n];
    let mut dr = vec![0i8; n];
    let mut pe = 0i64;
    let mut pd2 = 0i64;
    let mut oo = vec![false; n];
    let mut map_prev: BTreeMap<(i64, i8), usize> = BTreeMap::new();
    let mut st = NestedStats::init();
    let mut touched = Vec::with_capacity(n);
    let mut ht_a: Vec<(usize, i64, i8)> = Vec::with_capacity(n);

    for t in 0..n {
        let xt = perm[t];
        let w3 = d0.step(xt) + d1.step(xt) + d2.step(xt);

        touched.clear();
        ht_a.clear();
        touched.push(xt);
        dr[xt] = 0;
        let mut t2a = 0i64;
        let mut t2b = 0i64;

        let mut by = -1i64;
        for x in (0..xt).rev() {
            let y = ly[x];
            if y > by {
                touched.push(x);
                by = y;
                let px = perm[y as usize];
                if px != x {
                    if px < x {
                        t2a += 1;
                        ht_a.push((x, y, -1));
                    } else {
                        t2b += 1;
                        if px <= xt {
                            st.t2b_src_viol += 1;
                        }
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
                        t2a += 1;
                        ht_a.push((x, y, 1));
                    } else {
                        t2b += 1;
                        if px >= xt {
                            st.t2b_src_viol += 1;
                        }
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
        let mut l_fun: BTreeSet<usize> = BTreeSet::new();
        let mut r_fun: BTreeSet<usize> = BTreeSet::new();
        for s in (0..t).rev() {
            let xs = perm[s];
            if xs < xt {
                if lo.map_or(true, |v| xs > v) {
                    lo = Some(xs);
                    l_fun.insert(s);
                    if ls == Some(true) {
                        w2 += 1;
                    }
                    ls = Some(false);
                }
            } else if hi.map_or(true, |v| xs < v) {
                hi = Some(xs);
                r_fun.insert(s);
                if ls == Some(false) {
                    w2 += 1;
                }
                ls = Some(true);
            }
        }

        let mut ooc = vec![false; n];
        let mut rc = 0i64;
        let mut rm = -1i64;
        for x in (0..n).rev() {
            if ly[x] > rm {
                rm = ly[x];
                if dr[x] == -1 {
                    rc += 1;
                    ooc[x] = true;
                }
            }
        }
        let mut lc = 0i64;
        let mut lm = -1i64;
        for x in 0..n {
            if ly[x] > lm {
                lm = ly[x];
                if dr[x] == 1 {
                    lc += 1;
                    ooc[x] = true;
                }
            }
        }
        let ce = lc + rc;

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
        let mut cd2 = 0i64;
        for &cnt in map_cur.values() {
            cd2 += cnt.min(2) as i64;
        }
        let dp2 = (ce - pe) + (cd2 - pd2);

        let mut grp: BTreeMap<(i64, i8), usize> = BTreeMap::new();
        for &(x, y, od) in &ht_a {
            if !oo[x] {
                *grp.entry((y, od)).or_insert(0) += 1;
            }
        }
        let mut exact_surv2 = 0i64;
        for (&(y, od), &h) in &grp {
            let c_prev = map_prev.get(&(y, od)).copied().unwrap_or(0).min(2);
            let c_cur = map_cur.get(&(y, od)).copied().unwrap_or(0).min(2);
            exact_surv2 += h.saturating_sub(c_prev.saturating_sub(c_cur)) as i64;
        }

        let esc = exact_surv2 + t2b;
        let funnel_pts = (l_fun.len() + r_fun.len()) as i64;
        st.max_s2_minus_w3 = st.max_s2_minus_w3.max(exact_surv2 - w3);
        st.max_b_minus_w3 = st.max_b_minus_w3.max(t2b - w3);
        st.max_b_minus_funnel = st.max_b_minus_funnel.max(t2b - funnel_pts);
        st.max_2esc_minus_2w3_w2 = st.max_2esc_minus_2w3_w2.max(2 * esc - 2 * w3 - w2);
        st.max_pure_2w3_p2 = st.max_pure_2w3_p2.max(t2a + t2b - 2 * w3 + dp2);

        pe = ce;
        pd2 = cd2;
        oo = ooc;
        map_prev = map_cur;
    }
    st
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

fn seq_stair(n: usize) -> Vec<usize> {
    let mut v: Vec<usize> = (1..n).collect();
    v.push(0);
    v
}

fn build_intertwin(k: usize) -> Vec<usize> {
    let n = 4 * k + 5;
    let mut used = vec![false; n];
    let mut out = Vec::with_capacity(n);
    let mut pu = |x: usize| {
        if x < n && !used[x] {
            used[x] = true;
            out.push(x);
        }
    };
    let xt = 2 * k;
    let blocker = 2 * k + 1;
    pu(blocker);
    for j in 0..k {
        pu(2 * (k - 1 - j));
        pu(2 * k + 2 + ((3 * j + 2) % (2 * k + 2)));
    }
    pu(blocker + 1);
    pu(n - 2);
    pu(n - 3);
    pu(xt);
    for x in 0..n {
        pu(x);
    }
    out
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

fn report(label: &str, s: NestedStats) {
    println!(
        "  {:18} | srcV={} | s2-w3={:+2} b-w3={:+2} | b-F={:+2} | 2e-(2w3+w2)={:+2} | 2W3+P2={:+2}",
        label,
        s.t2b_src_viol,
        s.max_s2_minus_w3,
        s.max_b_minus_w3,
        s.max_b_minus_funnel,
        s.max_2esc_minus_2w3_w2,
        s.max_pure_2w3_p2
    );
    assert_eq!(s.t2b_src_viol, 0, "Type-2B opposite-side source violated on {}", label);
    assert!(s.max_s2_minus_w3 <= 0, "exact_surv2 - w3 > 0 on {}", label);
    assert!(s.max_b_minus_w3 <= 0, "t2b - w3 > 0 on {}", label);
    assert!(s.max_b_minus_funnel <= 0, "t2b - funnel > 0 on {}", label);
    assert!(s.max_2esc_minus_2w3_w2 <= 0, "2*esc - (2*w3 + w2) > 0 on {}", label);
    assert!(s.max_pure_2w3_p2 <= 6, "2*W3 + Phi2 > 6 on {}", label);
}

fn main() {
    println!("=================================================================================================");
    println!("  EXACT VERIFIER: NESTED MULTI-HIT SCALE DECOMPOSITION & PURE-W3 / HALF-W2 INVARIANTS");
    println!("=================================================================================================");

    report("BitRev_2048", eval_nested(&seq_bitrev(2048)));
    report("Stair_1024", eval_nested(&seq_stair(1024)));
    report("InterTwin_k320", eval_nested(&build_intertwin(320)));

    let mut p8: Vec<usize> = (0..8).collect();
    let mut s8 = NestedStats::init();
    loop {
        s8.merge(eval_nested(&p8));
        if !next_perm(&mut p8) {
            break;
        }
    }
    report("Exh_n8 (40,320)", s8);

    for &(n, trials) in &[(32usize, 500usize), (64, 300), (128, 120), (256, 40)] {
        let mut sr = NestedStats::init();
        for s in 0..trials {
            sr.merge(eval_nested(&seq_rand(
                n,
                915000 + (n as u64) * 1009 + s as u64,
            )));
        }
        report(&format!("Rand n={} (x{})", n, trials), sr);
    }

    println!("ALL MODULE 15 NESTED-SCALE & PURE-W3 INVARIANTS VERIFIED WITH ZERO VIOLATIONS.");
}
