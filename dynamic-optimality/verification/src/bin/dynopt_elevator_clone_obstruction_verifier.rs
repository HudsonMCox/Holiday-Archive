// Independent Pure-Rust Verifier for Module 20:
// Unified Phi2-Credit Accounting, Same-Direction Descendant-Link Potential (Phi_same),
// and the Three-Tier Inward-Elevator / SameDir-Valley Height-Cap Clone Obstruction Hierarchy.
// Zero external dependencies. Compile with: rustc -O dynopt_elevator_clone_obstruction_verifier.rs

use std::collections::{BTreeMap, BTreeSet};

struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Self { Self(seed) }
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13; x ^= x >> 7; x ^= x << 17;
        self.0 = x; x
    }
    fn usize(&mut self, m: usize) -> usize { (self.next() as usize) % m }
    fn shuffle(&mut self, a: &mut [usize]) {
        for i in (1..a.len()).rev() { let j = self.usize(i + 1); a.swap(i, j); }
    }
}

struct DyadicTracker { size: usize, shift: usize, last_side: Vec<u8> }
impl DyadicTracker {
    fn new(n: usize, shift: usize) -> Self {
        let mut p2 = 1usize; while p2 < n { p2 <<= 1; }
        Self { size: p2 * 2, shift, last_side: vec![0u8; p2 * 2] }
    }
    fn step(&mut self, x: usize) -> i64 {
        let pos = x + self.shift;
        let mut node = 1usize; let mut lo = 0usize; let mut hi = self.size;
        let mut alts = 0i64;
        while hi - lo > 1 {
            let mid = (lo + hi) / 2;
            let side = if pos < mid { 1u8 } else { 2u8 };
            if self.last_side[node] != 0 && self.last_side[node] != side { alts += 1; }
            self.last_side[node] = side;
            if pos < mid { node = node * 2; hi = mid; } else { node = node * 2 + 1; lo = mid; }
        }
        alts
    }
}

fn phi_same(ly: &[i64], dr: &[i8]) -> i64 {
    let n = ly.len();
    let mut lge = vec![-1isize; n];
    let mut rge = vec![n as isize; n];
    let mut st: Vec<usize> = Vec::with_capacity(n);
    for i in 0..n {
        if ly[i] < 0 { continue; }
        while let Some(&top) = st.last() { if ly[top] < ly[i] { st.pop(); } else { break; } }
        lge[i] = st.last().map_or(-1, |&idx| idx as isize);
        st.push(i);
    }
    st.clear();
    for i in (0..n).rev() {
        if ly[i] < 0 { continue; }
        while let Some(&top) = st.last() { if ly[top] < ly[i] { st.pop(); } else { break; } }
        rge[i] = st.last().map_or(n as isize, |&idx| idx as isize);
        st.push(i);
    }
    let mut pref_pos = vec![0usize; n + 1];
    let mut pref_neg = vec![0usize; n + 1];
    for i in 0..n {
        pref_pos[i + 1] = pref_pos[i] + if ly[i] >= 0 && dr[i] == 1 { 1 } else { 0 };
        pref_neg[i + 1] = pref_neg[i] + if ly[i] >= 0 && dr[i] == -1 { 1 } else { 0 };
    }
    let mut s_same: BTreeSet<(i64, i8)> = BTreeSet::new();
    for i in 0..n {
        if ly[i] < 0 { continue; }
        if dr[i] == 1 {
            let hi = rge[i].min(n as isize) as usize;
            if hi > i + 1 && pref_pos[hi] > pref_pos[i + 1] { s_same.insert((ly[i], 1)); }
        } else if dr[i] == -1 {
            let lo = (lge[i] + 1).max(0) as usize;
            if i > lo && pref_neg[i] > pref_neg[lo] { s_same.insert((ly[i], -1)); }
        }
    }
    s_same.len() as i64
}

#[derive(Clone, Default)]
struct TargetObs {
    t2a: i64, t2b: i64, out_all: i64, kill2_all: i64, surv2_all: i64, s2_a: i64,
    w3: i64, w2: i64, dp2: i64, dpu: i64, ds: i64,
}

#[derive(Clone)]
struct Summary {
    max_out_denv: i64,
    max_kill2_ddvy2: i64,
    max_dsame: i64,
    part_viol: usize,
    sum_tot: i64, sum_a: i64, sum_b: i64, sum_w3: i64, sum_w2: i64,
    target: Option<TargetObs>,
}
impl Summary {
    fn init() -> Self {
        Self {
            max_out_denv: i64::MIN, max_kill2_ddvy2: i64::MIN, max_dsame: i64::MIN,
            part_viol: 0, sum_tot: 0, sum_a: 0, sum_b: 0, sum_w3: 0, sum_w2: 0, target: None,
        }
    }
    fn merge(&mut self, o: &Self) {
        self.max_out_denv = self.max_out_denv.max(o.max_out_denv);
        self.max_kill2_ddvy2 = self.max_kill2_ddvy2.max(o.max_kill2_ddvy2);
        self.max_dsame = self.max_dsame.max(o.max_dsame);
        self.part_viol += o.part_viol;
    }
}

fn eval_perm(perm: &[usize], target_xt: Option<usize>) -> Summary {
    let n = perm.len();
    let mut p2 = 1usize; while p2 < n { p2 <<= 1; }
    let mut d0 = DyadicTracker::new(n, 0);
    let mut d1 = DyadicTracker::new(n, p2 / 3);
    let mut d2 = DyadicTracker::new(n, (2 * p2) / 3);
    let mut ly = vec![-1i64; n]; let mut dr = vec![0i8; n];
    let mut pe = 0i64; let mut pd2 = 0i64; let mut pdu = 0i64; let mut ps = 0i64;
    let mut oo = vec![false; n];
    let mut map_prev: BTreeMap<(i64, i8), usize> = BTreeMap::new();
    let mut s = Summary::init();

    for t in 0..n {
        let xt = perm[t];
        let w3 = d0.step(xt) + d1.step(xt) + d2.step(xt);
        let mut touched = vec![xt]; dr[xt] = 0;
        let mut ht_a: Vec<(usize, i64, i8)> = Vec::new();
        let mut ht_all: Vec<(usize, i64, i8)> = Vec::new();
        let mut t2a = 0i64; let mut t2b = 0i64;
        let mut by = -1i64;
        for x in (0..xt).rev() {
            let y = ly[x];
            if y > by {
                touched.push(x); by = y;
                let px = perm[y as usize];
                if px != x {
                    let od = dr[x];
                    if px < x { t2a += 1; ht_a.push((x, y, od)); ht_all.push((x, y, od)); }
                    else { t2b += 1; ht_all.push((x, y, od)); }
                }
                dr[x] = 1;
            }
        }
        let mut byr = -1i64;
        for x in (xt + 1)..n {
            let y = ly[x];
            if y > byr {
                touched.push(x); byr = y;
                let px = perm[y as usize];
                if px != x {
                    let od = dr[x];
                    if px > x { t2a += 1; ht_a.push((x, y, od)); ht_all.push((x, y, od)); }
                    else { t2b += 1; ht_all.push((x, y, od)); }
                }
                dr[x] = -1;
            }
        }
        for &x in &touched { ly[x] = t as i64; }

        let mut lo: Option<usize> = None; let mut hi: Option<usize> = None;
        let mut ls: Option<bool> = None; let mut w2 = 0i64;
        for step in (0..t).rev() {
            let xs = perm[step];
            if xs < xt { if lo.map_or(true, |v| xs > v) { lo = Some(xs); if ls == Some(true) { w2 += 1; } ls = Some(false); } }
            else if hi.map_or(true, |v| xs < v) { hi = Some(xs); if ls == Some(false) { w2 += 1; } ls = Some(true); }
        }

        let mut ooc = vec![false; n];
        let mut rc = 0i64; let mut rm = -1i64;
        for x in (0..n).rev() { if ly[x] > rm { rm = ly[x]; if dr[x] == -1 { rc += 1; ooc[x] = true; } } }
        let mut lc = 0i64; let mut lm = -1i64;
        for x in 0..n { if ly[x] > lm { lm = ly[x]; if dr[x] == 1 { lc += 1; ooc[x] = true; } } }
        let ce = lc + rc;

        let mut im = vec![false; n]; let mut ip = vec![false; n];
        for v in 0..n {
            let yv = ly[v];
            if !((v == 0 || yv <= ly[v - 1]) && (v + 1 == n || yv <= ly[v + 1])) { continue; }
            let mut bm = yv; for x in (0..v).rev() { if ly[x] > bm { bm = ly[x]; if dr[x] == -1 { im[x] = true; } } }
            let mut br = yv; for x in (v + 1)..n { if ly[x] > br { br = ly[x]; if dr[x] == 1 { ip[x] = true; } } }
        }
        let mut map_cur: BTreeMap<(i64, i8), usize> = BTreeMap::new();
        for x in 0..n {
            if im[x] { *map_cur.entry((ly[x], -1)).or_insert(0) += 1; }
            if ip[x] { *map_cur.entry((ly[x], 1)).or_insert(0) += 1; }
        }
        let mut cd2 = 0i64; let mut cdu = 0i64;
        for &cnt in map_cur.values() { cd2 += cnt.min(2) as i64; cdu += cnt as i64; }
        let cs = phi_same(&ly, &dr);

        let denv = ce - pe; let ddvy2 = cd2 - pd2; let ddvyu = cdu - pdu;
        let dp2 = denv + ddvy2; let dpu = denv + ddvyu; let ds = cs - ps;

        let mut grp_a: BTreeMap<(i64, i8), usize> = BTreeMap::new();
        for &(x, y, od) in &ht_a { if !oo[x] { *grp_a.entry((y, od)).or_insert(0) += 1; } }
        let mut s2_a = 0i64;
        for (&(y, od), &h) in &grp_a {
            let cp = map_prev.get(&(y, od)).copied().unwrap_or(0).min(2);
            let cc = map_cur.get(&(y, od)).copied().unwrap_or(0).min(2);
            s2_a += h.saturating_sub(cp.saturating_sub(cc)) as i64;
        }
        let mut out_all = 0i64;
        let mut grp_all: BTreeMap<(i64, i8), usize> = BTreeMap::new();
        for &(x, y, od) in &ht_all { if oo[x] { out_all += 1; } else { *grp_all.entry((y, od)).or_insert(0) += 1; } }
        let mut kill2_all = 0i64; let mut surv2_all = 0i64;
        for (&(y, od), &h) in &grp_all {
            let cp = map_prev.get(&(y, od)).copied().unwrap_or(0).min(2);
            let cc = map_cur.get(&(y, od)).copied().unwrap_or(0).min(2);
            let k2 = h.min(cp.saturating_sub(cc));
            kill2_all += k2 as i64; surv2_all += (h - k2) as i64;
        }

        let tot = t2a + t2b;
        if tot != out_all + kill2_all + surv2_all { s.part_viol += 1; }
        s.max_out_denv = s.max_out_denv.max(out_all + denv);
        s.max_kill2_ddvy2 = s.max_kill2_ddvy2.max(kill2_all + ddvy2);
        s.max_dsame = s.max_dsame.max(ds);
        s.sum_tot += tot; s.sum_a += t2a; s.sum_b += t2b; s.sum_w3 += w3; s.sum_w2 += w2;

        if target_xt == Some(xt) {
            s.target = Some(TargetObs {
                t2a, t2b, out_all, kill2_all, surv2_all, s2_a, w3, w2, dp2, dpu, ds,
            });
        }
        pe = ce; pd2 = cd2; pdu = cdu; ps = cs; oo = ooc; map_prev = map_cur;
    }
    s
}

fn build_inw(k: usize, m: usize) -> (Vec<usize>, usize) {
    let stride = 2 * m + 4; let left_total = (k + 2) * stride; let xt = left_total + 4; let n = xt + k + 16;
    let mut used = vec![false; n]; let mut out = Vec::with_capacity(n);
    let mut pu = |x: usize| { if x < n && !used[x] { used[x] = true; out.push(x); } };
    pu(xt + 1);
    for j in 0..k {
        let base = left_total - (j + 1) * stride;
        for r in (0..m).rev() { pu(base + 3 + 2 * r); }
        pu(base + 1); pu(xt + 4 + k - j);
    }
    pu(xt + 2); pu(xt);
    for x in 0..n { pu(x); } (out, xt)
}

fn build_acc(k: usize, m: usize) -> (Vec<usize>, usize) {
    let stride = 2 * m + 4; let left_total = (k + 2) * stride; let xt = left_total + 4; let n = xt + k + 16;
    let mut used = vec![false; n]; let mut out = Vec::with_capacity(n);
    let mut pu = |x: usize| { if x < n && !used[x] { used[x] = true; out.push(x); } };
    for j in 0..k { let base = left_total - (j + 1) * stride; for r in 0..m { pu(base + 2 + 2 * r); } }
    pu(xt + 1);
    for j in 0..k {
        let base = left_total - (j + 1) * stride;
        for r in (0..m).rev() { pu(base + 3 + 2 * r); }
        pu(base + 1); pu(xt + 4 + k - j);
    }
    pu(xt + 2); pu(xt);
    for x in 0..n { pu(x); } (out, xt)
}

fn build_samedir(k: usize, m: usize) -> (Vec<usize>, usize) {
    let stride = 6 * m + 8; let left_total = (k + 2) * stride; let xt = left_total + 4; let n = xt + 2 * k + 32;
    let mut used = vec![false; n]; let mut out = Vec::with_capacity(n);
    let mut pu = |x: usize| { if x < n && !used[x] { used[x] = true; out.push(x); } };
    for j in 0..k {
        let base = left_total - (j + 1) * stride;
        for r in (0..m - 1).rev() { pu(base + 8 + 6 * r); pu(base + 7 + 6 * r); pu(base + 6 + 6 * r); }
        pu(xt + k + 10 + j);
    }
    pu(xt + 1);
    for j in 0..k {
        let base = left_total - (j + 1) * stride;
        for r in (0..m).rev() { pu(base + 4 + 6 * r); }
        pu(base + 1); pu(xt + 4 + k - j);
    }
    pu(xt + 2); pu(xt);
    for x in 0..n { pu(x); } (out, xt)
}

fn bitrev(n: usize) -> Vec<usize> {
    let bits = n.trailing_zeros();
    (0..n).map(|i| i.reverse_bits() >> (usize::BITS - bits)).collect()
}

fn main() {
    println!("================================================================================");
    println!("  MODULE 20 VERIFIER: UNIFIED PHI2 CREDIT & HEIGHT-CAP CLONE OBSTRUCTION");
    println!("================================================================================");

    // 1. Exhaustive 8! = 40,320 monotonicity check
    let mut p8: Vec<usize> = (0..8).collect();
    let mut s8 = Summary::init();
    let mut count8 = 0usize;
    loop {
        s8.merge(&eval_perm(&p8, None));
        count8 += 1;
        let mut i = p8.len() - 1; while i > 0 && p8[i - 1] >= p8[i] { i -= 1; }
        if i == 0 { break; }
        let mut j = p8.len() - 1; while p8[j] <= p8[i - 1] { j -= 1; }
        p8.swap(i - 1, j); p8[i..].reverse();
    }
    assert_eq!(count8, 40320);
    assert_eq!(s8.part_viol, 0);
    assert!(s8.max_out_denv <= 2);
    assert!(s8.max_kill2_ddvy2 <= 4);
    assert!(s8.max_dsame <= 2);
    println!("[PASS] Exhaustive 8! (40,320 perms): out+dEnv<={} k2+dDVY2<={} dPhiSame<={}",
        s8.max_out_denv, s8.max_kill2_ddvy2, s8.max_dsame);

    // 2. BitRev_1024 + Random n=64, 128, 256 monotonicity check
    let sb = eval_perm(&bitrev(1024), None);
    assert_eq!(sb.part_viol, 0);
    assert!(sb.max_out_denv <= 2 && sb.max_kill2_ddvy2 <= 4 && sb.max_dsame <= 2);
    let mut rng = Rng::new(20260020);
    let mut sr = Summary::init();
    for &(n, reps) in &[(64usize, 150usize), (128, 60), (256, 20)] {
        for _ in 0..reps {
            let mut p: Vec<usize> = (0..n).collect(); rng.shuffle(&mut p);
            sr.merge(&eval_perm(&p, None));
        }
    }
    assert_eq!(sr.part_viol, 0);
    assert!(sr.max_out_denv <= 2 && sr.max_kill2_ddvy2 <= 4 && sr.max_dsame <= 2);
    println!("[PASS] BitRev_1024 + Random n=64..256: out+dEnv<={} k2+dDVY2<={} dPhiSame<={}",
        sr.max_out_denv, sr.max_kill2_ddvy2, sr.max_dsame);

    // 3. Tier 1: InwElev_m1_k64 refutes uncredited t2B (+56), absorbed by unified Phi2 (dp2 = -60)
    let (p_m1, xt_m1) = build_inw(64, 1);
    let s_m1 = eval_perm(&p_m1, Some(xt_m1));
    let o_m1 = s_m1.target.as_ref().unwrap();
    assert_eq!((o_m1.t2a, o_m1.t2b, o_m1.out_all, o_m1.kill2_all, o_m1.s2_a, o_m1.surv2_all, o_m1.w3, o_m1.w2, o_m1.dp2), (1, 63, 1, 63, 0, 0, 5, 2, -60));
    assert_eq!((o_m1.s2_a + o_m1.t2b) - (o_m1.w3 + o_m1.w2), 56);
    assert_eq!((o_m1.t2a + o_m1.t2b) - o_m1.w3 - o_m1.w2 + o_m1.dp2, -3);
    assert_eq!((o_m1.t2a + o_m1.t2b) - 2 * o_m1.w3 - o_m1.w2 + o_m1.dp2, -8);
    println!("[PASS] Tier-1 InwElev_m1_k64: old_esc_gap=+56, unified dp2=-60 -> (1,1)=-3, (2,1)=-8");

    // 4. Tier 2: InwElev_m3/m4_k64 linearly refutes Phi2 & uncapped DVY; Phi_same absorbs InwElev_m4 & AccVal_m4
    let (p_m4, xt_m4) = build_inw(64, 4);
    let s_m4 = eval_perm(&p_m4, Some(xt_m4));
    let o_m4 = s_m4.target.as_ref().unwrap();
    assert_eq!((o_m4.t2a, o_m4.t2b, o_m4.w3, o_m4.w2, o_m4.dp2, o_m4.dpu, o_m4.ds), (1, 64, 5, 2, 3, 1, -62));
    assert_eq!((o_m4.t2a + o_m4.t2b) - o_m4.w3 - o_m4.w2 + o_m4.dp2, 61);
    assert_eq!((o_m4.t2a + o_m4.t2b) - 2 * o_m4.w3 - o_m4.w2 + o_m4.dp2 + o_m4.ds, -6);

    let (p_ac, xt_ac) = build_acc(64, 4);
    let s_ac = eval_perm(&p_ac, Some(xt_ac));
    let o_ac = s_ac.target.as_ref().unwrap();
    assert_eq!((o_ac.t2a, o_ac.t2b, o_ac.w3, o_ac.w2, o_ac.dp2, o_ac.ds), (1, 64, 5, 2, 3, -62));
    assert_eq!((o_ac.t2a + o_ac.t2b) - 2 * o_ac.w3 - o_ac.w2 + o_ac.dp2 + o_ac.ds, -6);
    println!("[PASS] Tier-2 InwElev_m4_k64 & AccVal_m4_k64: Phi2 (1,1)=+61, Phi_same ds=-62 -> p3s(2,1)=-6");

    // 5. Tier 3: SameDir_m4_k64 linearly refutes Phi2 + Phi_same while preserving global amortized ratio 0.3161
    for &k in &[8usize, 16, 32, 64] {
        let (p_sd, xt_sd) = build_samedir(k, 4);
        let s_sd = eval_perm(&p_sd, Some(xt_sd));
        let o_sd = s_sd.target.as_ref().unwrap();
        assert_eq!((o_sd.t2a, o_sd.t2b, o_sd.w3, o_sd.w2, o_sd.dp2, o_sd.ds), (1, k as i64, 6, 2, 3, 1));
        assert!(s_sd.max_out_denv <= 2 && s_sd.max_kill2_ddvy2 <= 4 && s_sd.max_dsame <= 2);
        if k == 64 {
            assert_eq!((o_sd.t2a + o_sd.t2b) - 2 * o_sd.w3 - o_sd.w2 + o_sd.dp2 + o_sd.ds, 55);
            assert_eq!((s_sd.sum_tot, s_sd.sum_a, s_sd.sum_b, s_sd.sum_w3, s_sd.sum_w2), (4484, 2243, 2241, 11362, 2823));
            assert!(3 * s_sd.sum_tot <= s_sd.sum_w3 + s_sd.sum_w2);
        }
    }
    println!("[PASS] Tier-3 SameDir_m4 (k=8,16,32,64): p3s(2,1)=+55 at k=64; global sum_tot=4484 <= (11362+2823)/3");
    println!("ALL MODULE 20 CHECKS PASSED (0 VIOLATIONS).");
}
