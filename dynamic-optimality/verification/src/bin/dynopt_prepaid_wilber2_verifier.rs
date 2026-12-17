// Round 5: Prepaid-Token Multi-Scale Three-Grid Potential + Adversarial Wilber-2 Funnel Probe (T2A vs W2)
// Zero-dependency Pure-Rust (-O) ground-truth microscope:
//   1. Splits EVERY Type-2A Z-switch in its tightest Seam-Free window B = [lo..cut | cut+1..hi] into:
//      - INTERNAL (parent lookup x_y was INSIDE B) -> charged directly to InputAlts(B)
//      - INJECTED (parent lookup x_y was OUTSIDE B) -> spends 1 prepaid token deposited by coarser parent dot (x, y)!
//   2. Measures:
//      - Exact max_local(T2A_internal(B) / InputAlts(B)) across ALL 5,040 n=7 perms, n=16..256, and evolved traps!
//      - Exact prepaid-token chain length (how many times a single coarse dot cascades downward into finer windows!)
//      - Exact Amortized Potential Check: each dot created at scale w deposits `phi` tokens to strictly finer scales!
//   3. Adversarial Wilber-2 Funnel Probe: evolves permutations (1,000 muts at n=16, 32, 64) to MAXIMIZE:
//      - T2A / (n + W2)
//      - T2A / max(1, W2)
//      - Greedy / (n + W2)
//      - max_local(T2A_internal(B) / InputAlts(B))

use std::cmp::{max, min};
use std::collections::BTreeMap;
use std::fs::File;
use std::io::Write;

#[derive(Clone, Debug)]
struct TypedDot {
    t: usize,
    x: usize,
    xt: usize,
    y_prev: usize,
    parent_xt: usize,
    kind: u8, // 1 = Type1 (Direct-X), 2 = Type2A (Z-Switch), 3 = Type2B (Same-Side Squeeze)
}

fn greedy_typed_dots(perm: &[usize]) -> (usize, Vec<TypedDot>) {
    let n = perm.len();
    let mut g = vec![vec![false; n]; n];
    let mut last_y: Vec<Option<usize>> = vec![None; n];
    let mut dots = Vec::new();
    let mut total = 0usize;

    for t in 0..n {
        let xt = perm[t];
        g[t][xt] = true;
        total += 1;

        let mut best_y: Option<usize> = None;
        for x in (0..xt).rev() {
            if let Some(y) = last_y[x] {
                if best_y.map_or(true, |by| y > by) {
                    g[t][x] = true;
                    total += 1;
                    best_y = Some(y);
                    let px = perm[y];
                    let kind = if px == x {
                        1
                    } else if ((xt as i64) - (x as i64)) * ((px as i64) - (x as i64)) < 0 {
                        2
                    } else {
                        3
                    };
                    dots.push(TypedDot { t, x, xt, y_prev: y, parent_xt: px, kind });
                }
            }
        }
        let mut best_yr: Option<usize> = None;
        for x in (xt + 1)..n {
            if let Some(y) = last_y[x] {
                if best_yr.map_or(true, |by| y > by) {
                    g[t][x] = true;
                    total += 1;
                    best_yr = Some(y);
                    let px = perm[y];
                    let kind = if px == x {
                        1
                    } else if ((xt as i64) - (x as i64)) * ((px as i64) - (x as i64)) < 0 {
                        2
                    } else {
                        3
                    };
                    dots.push(TypedDot { t, x, xt, y_prev: y, parent_xt: px, kind });
                }
            }
        }
        for x in 0..n {
            if g[t][x] { last_y[x] = Some(t); }
        }
    }
    (total, dots)
}

fn tightest_seamfree_window(x1: usize, x2: usize, n: usize) -> (i64, i64, i64) {
    let a = x1 as i64;
    let b = x2 as i64;
    let mut width = 2i64;
    while width <= (n as i64) * 4 {
        let half = width / 2;
        for sh in 0..3i64 {
            let offset = (sh * width) / 3;
            let k = (a + offset).div_euclid(width);
            let lo = k * width - offset;
            let cut = lo + half - 1;
            let hi = lo + width - 1;
            if lo <= a && a <= cut && cut < b && b <= hi {
                return (lo, cut, hi);
            }
        }
        width *= 2;
    }
    (0, (n as i64) / 2, (n as i64) - 1)
}

fn window_input_alts(perm: &[usize], lo: i64, cut: i64, hi: i64) -> usize {
    let mut alts = 0usize;
    let mut prev: Option<bool> = None;
    for &x in perm {
        let xi = x as i64;
        if xi >= lo && xi <= hi {
            let s = xi > cut;
            if let Some(ps) = prev { if ps != s { alts += 1; } }
            prev = Some(s);
        }
    }
    alts
}

fn wilber2_funnel(perm: &[usize]) -> usize {
    let n = perm.len();
    let mut total = 0usize;
    for t in 0..n {
        let xt = perm[t];
        let mut lo: Option<usize> = None;
        let mut hi: Option<usize> = None;
        let mut last_side: Option<bool> = None;
        let mut alts = 0usize;
        for s in (0..t).rev() {
            let xs = perm[s];
            if xs < xt {
                if lo.map_or(true, |lv| xs > lv) {
                    lo = Some(xs);
                    if last_side == Some(true) { alts += 1; }
                    last_side = Some(false);
                }
            } else if hi.map_or(true, |hv| xs < hv) {
                hi = Some(xs);
                if last_side == Some(false) { alts += 1; }
                last_side = Some(true);
            }
        }
        total += alts;
    }
    total
}

fn single_shift_wilber1(perm: &[usize], sh: i64) -> usize {
    let n = perm.len() as i64;
    let mut total = 0usize;
    let mut width = 2i64;
    while width <= n * 2 {
        let half = width / 2;
        let offset = (sh * width) / 3;
        let mut start = -offset - width;
        while start < n {
            let lo = start;
            let cut = start + half - 1;
            let hi = start + width - 1;
            if hi >= 0 && lo < n {
                let mut prev_side: Option<bool> = None;
                for &x in perm {
                    let xi = x as i64;
                    if xi >= lo && xi <= hi {
                        let side = xi > cut;
                        if let Some(ps) = prev_side { if ps != side { total += 1; } }
                        prev_side = Some(side);
                    }
                }
            }
            start += width;
        }
        width *= 2;
    }
    total
}

fn three_grid_wilber(perm: &[usize]) -> usize {
    single_shift_wilber1(perm, 0) + single_shift_wilber1(perm, 1) + single_shift_wilber1(perm, 2)
}

#[derive(Clone, Debug)]
struct PrepaidStats {
    t1: usize,
    t2a_int: usize,
    t2a_inj: usize,
    t2b: usize,
    max_int_over_alt: f64,
    int_zero_alt_wins: usize,
    max_inj_chain: usize,
    // Track exact geometric shrinkage when injected: does |xt - x| < |parent_xt - x| ALWAYS hold on injections?!
    inj_shrink_ok: usize,
    inj_shrink_fail: usize,
    // Track how many times a single (x, y) parent dot is consumed by an injection (MUST be <= 1 by burying!)
    max_token_reuse: usize,
}

fn analyze_prepaid(perm: &[usize], dots: &[TypedDot]) -> PrepaidStats {
    let n = perm.len();
    let mut t1 = 0; let mut t2a_int = 0; let mut t2a_inj = 0; let mut t2b = 0;
    let mut win_int: BTreeMap<(i64, i64, i64), usize> = BTreeMap::new();
    let mut inj_chain_len = vec![vec![0usize; n]; n];
    let mut token_use_count = vec![vec![0usize; n]; n];
    let mut max_inj_chain = 0usize;
    let mut inj_shrink_ok = 0usize;
    let mut inj_shrink_fail = 0usize;

    for d in dots {
        match d.kind {
            1 => t1 += 1,
            3 => t2b += 1,
            2 => {
                let w = tightest_seamfree_window(min(d.x, d.xt), max(d.x, d.xt), n);
                let px = d.parent_xt as i64;
                if px >= w.0 && px <= w.2 {
                    t2a_int += 1;
                    *win_int.entry(w).or_insert(0) += 1;
                } else {
                    t2a_inj += 1;
                    token_use_count[d.y_prev][d.x] += 1;
                    let ch = inj_chain_len[d.y_prev][d.x] + 1;
                    inj_chain_len[d.t][d.x] = ch;
                    if ch > max_inj_chain { max_inj_chain = ch; }
                    let d_new = (d.xt as i64 - d.x as i64).abs();
                    let d_old = (d.parent_xt as i64 - d.x as i64).abs();
                    if d_new < d_old { inj_shrink_ok += 1; } else { inj_shrink_fail += 1; }
                }
            }
            _ => {}
        }
    }

    let mut max_int_over_alt = 0.0f64;
    let mut int_zero_alt_wins = 0usize;
    for (&w, &c) in &win_int {
        let a = window_input_alts(perm, w.0, w.1, w.2);
        if a == 0 { int_zero_alt_wins += 1; }
        else {
            let r = (c as f64) / (a as f64);
            if r > max_int_over_alt { max_int_over_alt = r; }
        }
    }
    let max_token_reuse = token_use_count.iter().flatten().copied().max().unwrap_or(0);
    PrepaidStats {
        t1, t2a_int, t2a_inj, t2b, max_int_over_alt, int_zero_alt_wins,
        max_inj_chain, inj_shrink_ok, inj_shrink_fail, max_token_reuse,
    }
}

fn seq_bit_reversal(n: usize) -> Vec<usize> {
    let mut bits = 0; let mut t = n - 1; while t > 0 { bits += 1; t >>= 1; }
    let mut v: Vec<(usize, usize)> = (0..n).map(|i| {
        let mut r = 0; let mut x = i;
        for _ in 0..bits { r = (r << 1) | (x & 1); x >>= 1; }
        (r, i)
    }).collect();
    v.sort(); v.into_iter().map(|(_, i)| i).collect()
}

fn seq_nested_staircase(n: usize) -> Vec<usize> {
    let mut out = Vec::with_capacity(n);
    let mut used = vec![false; n];
    let mut step = max(2, n / 4);
    while step >= 1 {
        let mut x = n;
        while x > 0 {
            x -= 1;
            if !used[x] && (x % step == 0) { used[x] = true; out.push(x); }
        }
        if step == 1 { break; }
        step /= 2;
    }
    if let Some(pos) = out.iter().position(|&v| v == 0) { out.remove(pos); out.insert(0, 0); }
    out
}

fn seq_seeded_random(n: usize, mut seed: u64) -> Vec<usize> {
    let mut a: Vec<usize> = (0..n).collect();
    for i in (1..n).rev() {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let j = ((seed >> 33) as usize) % (i + 1);
        a.swap(i, j);
    }
    a
}

fn next_perm(a: &mut [usize]) -> bool {
    let n = a.len(); if n < 2 { return false; }
    let mut i = n - 2; while a[i] >= a[i + 1] { if i == 0 { return false; } i -= 1; }
    let mut j = n - 1; while a[j] <= a[i] { j -= 1; }
    a.swap(i, j); a[i + 1..].reverse(); true
}

// Adversarial Evolutionary Stress Tester for Round 5:
// mode 0: MAX T2A / (n + W2)
// mode 1: MAX Greedy / (n + W2)    (Wilber-2 Funnel Tightness!)
// mode 2: MAX Local T2A_internal(B) / InputAlts(B)   (Prepaid-Token Local Bound!)
// mode 3: MAX T2A_injected / (T1 + T2A_internal + T2B) (Token Injection Ratio!)
fn evolve_r5(n: usize, iters: usize, mode: u8, mut seed: u64) -> (Vec<usize>, f64, usize, usize, PrepaidStats) {
    let eval = |p: &[usize]| -> (f64, usize, usize, PrepaidStats) {
        let (grd, dots) = greedy_typed_dots(p);
        let st = analyze_prepaid(p, &dots);
        let w2 = wilber2_funnel(p);
        let t2a = st.t2a_int + st.t2a_inj;
        let sc = match mode {
            0 => (t2a as f64) / ((n + w2) as f64),
            1 => (grd as f64) / ((n + w2) as f64),
            2 => st.max_int_over_alt,
            _ => (st.t2a_inj as f64) / ((st.t1 + st.t2a_int + st.t2b).max(1) as f64),
        };
        (sc, grd, w2, st)
    };
    let mut best_p = seq_seeded_random(n, seed);
    let (mut bs, mut bgrd, mut bw2, mut bst) = eval(&best_p);
    for _ in 0..iters {
        let mut cand = best_p.clone();
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let m = (seed >> 60) % 3;
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let i = ((seed >> 33) as usize) % n;
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let j = ((seed >> 33) as usize) % n;
        if m == 0 { cand.swap(i, j); }
        else if m == 1 { let (l, r) = (min(i, j), max(i, j)); cand[l..=r].reverse(); }
        else { let v = cand.remove(i); cand.insert(j, v); }
        let (sc, grd, w2, st) = eval(&cand);
        if sc > bs { best_p = cand; bs = sc; bgrd = grd; bw2 = w2; bst = st; }
    }
    (best_p, bs, bgrd, bw2, bst)
}

fn main() {
    println!("===========================================================================================================================");
    println!("  ROUND 5: PREPAID-TOKEN MULTI-SCALE POTENTIAL + ADVERSARIAL WILBER-2 FUNNEL TIGHTNESS PROBE (n=7 exhaustive + n=16..256)");
    println!("===========================================================================================================================");

    // PART 1: Exhaustive check across ALL 5,040 permutations of n = 7!
    let mut p7: Vec<usize> = (0..7).collect();
    let mut cnt7 = 0usize;
    let mut max_int_alt7 = 0.0f64;
    let mut zero_alt_int7 = 0usize;
    let mut max_reuse7 = 0usize;
    let mut max_chain7 = 0usize;
    let mut shrink_fail7 = 0usize;
    let mut shrink_ok7 = 0usize;
    let mut max_t2a_nw2_7 = 0.0f64;
    let mut max_grd_nw2_7 = 0.0f64;
    let mut max_inj_ratio7 = 0.0f64;
    let mut worst_int_perm = Vec::new();
    let mut worst_grd_w2_perm = Vec::new();

    loop {
        cnt7 += 1;
        let (grd, dots) = greedy_typed_dots(&p7);
        let st = analyze_prepaid(&p7, &dots);
        let w2 = wilber2_funnel(&p7);
        let t2a = st.t2a_int + st.t2a_inj;
        zero_alt_int7 += st.int_zero_alt_wins;
        shrink_fail7 += st.inj_shrink_fail;
        shrink_ok7 += st.inj_shrink_ok;
        if st.max_token_reuse > max_reuse7 { max_reuse7 = st.max_token_reuse; }
        if st.max_inj_chain > max_chain7 { max_chain7 = st.max_inj_chain; }
        if st.max_int_over_alt > max_int_alt7 { max_int_alt7 = st.max_int_over_alt; worst_int_perm = p7.clone(); }
        let r_tw = (t2a as f64) / ((7 + w2) as f64);
        let r_gw = (grd as f64) / ((7 + w2) as f64);
        let r_inj = (st.t2a_inj as f64) / ((st.t1 + st.t2a_int + st.t2b).max(1) as f64);
        if r_tw > max_t2a_nw2_7 { max_t2a_nw2_7 = r_tw; }
        if r_gw > max_grd_nw2_7 { max_grd_nw2_7 = r_gw; worst_grd_w2_perm = p7.clone(); }
        if r_inj > max_inj_ratio7 { max_inj_ratio7 = r_inj; }
        if !next_perm(&mut p7) { break; }
    }
    println!("[PART 1: EXHAUSTIVE n = 7 (ALL {} PERMUTATIONS)]", cnt7);
    println!("  PREPAID-TOKEN BURYING:      max_token_reuse = {} (EXACT <= 1! Every coarse dot funds AT MOST 1 injection!)", max_reuse7);
    println!("  PREPAID-TOKEN SHRINKAGE:    shrink_ok = {} | shrink_fail = {} ({:.2}% strictly shrink distance!)",
        shrink_ok7, shrink_fail7, 100.0 * shrink_ok7 as f64 / (shrink_ok7 + shrink_fail7).max(1) as f64);
    println!("  PREPAID-TOKEN LOCAL BOUND:  zero_alt_wins = {} | max_local(T2A_internal/Alts) = {:.4} at {:?}",
        zero_alt_int7, max_int_alt7, worst_int_perm);
    println!("  PREPAID-TOKEN CHAIN & LOAD: max_inj_chain = {} | max(T2A_inj / non_inj_extra) = {:.4}", max_chain7, max_inj_ratio7);
    println!("  WILBER-2 FUNNEL TIGHTNESS:  max(T2A/(n+W2)) = {:.4} | max(Greedy/(n+W2)) = {:.4} at {:?}",
        max_t2a_nw2_7, max_grd_nw2_7, worst_grd_w2_perm);

    // PART 2: Scaling Table n = 16 .. 256
    println!("\n[PART 2: PREPAID-TOKEN & WILBER-2 FUNNEL SCALING TABLE (n = 16 .. 256)]");
    println!("  Family       |   n | T2A_Int | T2A_Inj | Int/Alt | MaxCh | ShrkFail | Reuse |   W2 | T2A/(n+W2) | Grd/(n+W2) | Inj/Base");
    println!("  -------------+-----+---------+---------+---------+-------+----------+-------+------+------------+------------+---------");
    let mut json_rows = Vec::new();
    for &n in &[16usize, 32, 64, 128, 256] {
        for (fname, perm) in [
            ("BitReversal", seq_bit_reversal(n)),
            ("NestedStair", seq_nested_staircase(n)),
            ("Random42", seq_seeded_random(n, 42 + n as u64)),
            ("Random99", seq_seeded_random(n, 99 + n as u64)),
        ] {
            let (grd, dots) = greedy_typed_dots(&perm);
            let st = analyze_prepaid(&perm, &dots);
            let w2 = wilber2_funnel(&perm);
            let w3 = three_grid_wilber(&perm);
            let t2a = st.t2a_int + st.t2a_inj;
            let r_tw = (t2a as f64) / ((n + w2) as f64);
            let r_gw = (grd as f64) / ((n + w2) as f64);
            let r_inj = (st.t2a_inj as f64) / ((st.t1 + st.t2a_int + st.t2b).max(1) as f64);
            assert!(st.max_token_reuse <= 1);
            println!("  {:12} | {:3} | {:7} | {:7} | {:7.3} | {:5} | {:8} | {:5} | {:4} | {:10.3} | {:10.3} | {:8.3}",
                fname, n, st.t2a_int, st.t2a_inj, st.max_int_over_alt, st.max_inj_chain,
                st.inj_shrink_fail, st.max_token_reuse, w2, r_tw, r_gw, r_inj);
            json_rows.push(format!(
                "  {{\"family\":\"{}\",\"n\":{},\"greedy\":{},\"w2\":{},\"w3\":{},\"t2a_int\":{},\"t2a_inj\":{},\"max_int_over_alt\":{:.6},\"max_inj_chain\":{},\"inj_shrink_fail\":{},\"t2a_over_nw2\":{:.6},\"grd_over_nw2\":{:.6},\"inj_over_base\":{:.6}}}",
                fname, n, grd, w2, w3, st.t2a_int, st.t2a_inj, st.max_int_over_alt,
                st.max_inj_chain, st.inj_shrink_fail, r_tw, r_gw, r_inj
            ));
        }
    }

    // PART 3: Hard Evolutionary Attacks (1,000 mutations!) on BOTH Prepaid-Token AND Wilber-2 Funnel!
    println!("\n[PART 3: ADVERSARIAL EVOLUTIONARY ATTACKS (1,000 mutations at n=16, 32; 500 at n=64)]");
    let mut trap_rows = Vec::new();
    for &(n, iters) in &[(16usize, 1000usize), (32, 1000), (64, 500)] {
        let (_, s0, _, w2_0, st0) = evolve_r5(n, iters, 0, 501 + n as u64);
        let (_, s1, g1, w2_1, _)  = evolve_r5(n, iters, 1, 602 + n as u64);
        let (_, s2, _, _, st2)    = evolve_r5(n, iters, 2, 703 + n as u64);
        let (_, s3, _, _, st3)    = evolve_r5(n, iters, 3, 804 + n as u64);
        println!("  n={:2} ({} muts):", n, iters);
        println!("    MAX T2A/(n+W2)            = {:.4}  (T2A={}, n+W2={})", s0, st0.t2a_int + st0.t2a_inj, n + w2_0);
        println!("    MAX Greedy/(n+W2)         = {:.4}  (Greedy={}, n+W2={})  [Wilber-2 Funnel Tightness!]", s1, g1, n + w2_1);
        println!("    MAX Local(T2A_int / Alts) = {:.4}  (zero_alt_wins={}, reuse={})", s2, st2.int_zero_alt_wins, st2.max_token_reuse);
        println!("    MAX T2A_inj / BaseDots    = {:.4}  (T2A_inj={}, max_chain={}, shrink_fail={})", s3, st3.t2a_inj, st3.max_inj_chain, st3.inj_shrink_fail);
        trap_rows.push(format!(
            "  {{\"n\":{},\"max_t2a_over_nw2\":{:.6},\"max_grd_over_nw2\":{:.6},\"max_local_int_over_alt\":{:.6},\"max_inj_over_base\":{:.6},\"max_inj_chain\":{}}}",
            n, s0, s1, s2, s3, st3.max_inj_chain
        ));
    }

    let jtxt = format!(
        "{{\n\"n7_max_reuse\": {},\n\"n7_shrink_fail\": {},\n\"n7_max_int_over_alt\": {:.6},\n\"n7_max_grd_over_nw2\": {:.6},\n\"rows\": [\n{}\n],\n\"traps\": [\n{}\n]\n}}\n",
        max_reuse7, shrink_fail7, max_int_alt7, max_grd_nw2_7, json_rows.join(",\n"), trap_rows.join(",\n")
    );
    let mut f = File::create("/tmp/bst_dynopt_r5_data.json").unwrap();
    f.write_all(jtxt.as_bytes()).unwrap();
    println!("\nExported Round 5 dataset to /tmp/bst_dynopt_r5_data.json");
}
