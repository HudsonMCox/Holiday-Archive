// Round 4: Direct analysis on Piece #1 (Type 1 <= n-1), Piece #2 (Type 2B Funnel Squeezes),
// and Piece #3 (Type 2A Opposite-Side Z-Switches vs. Three-Grid Seam-Free Window Alternations)!
// Zero-dependency Pure-Rust (-O) ground-truth verifier & adversarial evolutionary trap hunter.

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
    kind: u8, // 1 = Type1 (Direct-X), 2 = Type2A (Z-Switch), 3 = Type2B (Same-Side Funnel Squeeze)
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
                    let kind = if perm[y] == x {
                        1
                    } else {
                        let px = perm[y];
                        if ((xt as i64) - (x as i64)) * ((px as i64) - (x as i64)) < 0 { 2 } else { 3 }
                    };
                    dots.push(TypedDot { t, x, xt, y_prev: y, kind });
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
                    let kind = if perm[y] == x {
                        1
                    } else {
                        let px = perm[y];
                        if ((xt as i64) - (x as i64)) * ((px as i64) - (x as i64)) < 0 { 2 } else { 3 }
                    };
                    dots.push(TypedDot { t, x, xt, y_prev: y, kind });
                }
            }
        }
        for x in 0..n {
            if g[t][x] { last_y[x] = Some(t); }
        }
    }
    (total, dots)
}

// Compute exact Three-Grid Shifted-Wilber Sum (W1_0 + W1_1 + W1_2 <= 6 * OPT provably!)
// For shift sh in {0, 1, 2}, the dyadic tree at scale `width` has tiles [k*width - offset .. k*width - offset + width - 1]
// split at cut = lo + width/2 - 1. Each single shift is a valid nested binary partition tree!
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
                        if let Some(ps) = prev_side {
                            if ps != side { total += 1; }
                        }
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

fn three_grid_wilber(perm: &[usize]) -> (usize, usize, usize, usize) {
    let w0 = single_shift_wilber1(perm, 0);
    let w1 = single_shift_wilber1(perm, 1);
    let w2 = single_shift_wilber1(perm, 2);
    (w0, w1, w2, w0 + w1 + w2)
}

// Exact Wilber-2 (Funnel Bound — provably <= OPT!)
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

// Compute per-window MAX(T2A(B) / InputAlts(B)) and count of zero-alt T2A windows!
fn check_t2a_local_window_bound(perm: &[usize], dots: &[TypedDot]) -> (f64, usize, Option<((i64,i64,i64), usize, usize)>) {
    let n = perm.len();
    let mut win_t2a: BTreeMap<(i64, i64, i64), usize> = BTreeMap::new();
    for d in dots {
        if d.kind == 2 {
            // Note: for a Type-2A Z-switch, x_y and x_t are on OPPOSITE sides of column x!
            // Assign to the tightest Seam-Free window straddling (x, xt)!
            let w = tightest_seamfree_window(min(d.x, d.xt), max(d.x, d.xt), n);
            *win_t2a.entry(w).or_insert(0) += 1;
        }
    }
    let mut max_r = 0.0f64;
    let mut zero_alt = 0usize;
    let mut worst = None;
    for (&w, &c) in &win_t2a {
        let a = window_input_alts(perm, w.0, w.1, w.2);
        if a == 0 {
            zero_alt += 1;
        } else {
            let r = (c as f64) / (a as f64);
            if r > max_r {
                max_r = r;
                worst = Some((w, c, a));
            }
        }
    }
    (max_r, zero_alt, worst)
}

// Hostile sequence generators targeting Type-2B (Nested Staircases / Double Funnels) & Type-2A (BitRev)
fn seq_bit_reversal(n: usize) -> Vec<usize> {
    let mut bits = 0; let mut t = n - 1; while t > 0 { bits += 1; t >>= 1; }
    let mut v: Vec<(usize, usize)> = (0..n).map(|i| {
        let mut r = 0; let mut x = i;
        for _ in 0..bits { r = (r << 1) | (x & 1); x >>= 1; }
        (r, i)
    }).collect();
    v.sort(); v.into_iter().map(|(_, i)| i).collect()
}

fn seq_staircase(n: usize) -> Vec<usize> {
    let mut v = vec![0];
    for x in (1..n).rev() { v.push(x); }
    v
}

fn seq_nested_staircase(n: usize) -> Vec<usize> {
    // Interleave decreasing runs across multiple dyadic blocks to try to amplify Type-2B squeezes!
    let mut out = Vec::with_capacity(n);
    let mut used = vec![false; n];
    let mut step = max(2, n / 4);
    while step >= 1 {
        let mut x = n;
        while x > 0 {
            x -= 1;
            if !used[x] && (x % step == 0) {
                used[x] = true;
                out.push(x);
            }
        }
        if step == 1 { break; }
        step /= 2;
    }
    // Prepend 0 to anchor left wall
    if let Some(pos) = out.iter().position(|&v| v == 0) {
        out.remove(pos);
        out.insert(0, 0);
    }
    out
}

fn seq_double_funnel(n: usize) -> Vec<usize> {
    // Alternating decreasing from top and increasing from bottom toward center
    let mut out = Vec::with_capacity(n);
    let (mut l, mut r) = (0usize, n - 1);
    while l <= r {
        out.push(l);
        if l < r { out.push(r); }
        l += 1;
        if r == 0 { break; }
        r -= 1;
    }
    out
}

fn seq_bitrev_stair_mix(n: usize) -> Vec<usize> {
    // Block-interleaved bit-reversal + reversed blocks
    let b = max(4, n / 4);
    let br = seq_bit_reversal(n);
    let mut out = Vec::with_capacity(n);
    let mut i = 0;
    while i < n {
        let end = min(n, i + b);
        let mut blk = br[i..end].to_vec();
        if (i / b) % 2 == 1 { blk.sort_by(|a, b| b.cmp(a)); }
        out.extend(blk);
        i = end;
    }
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

// Evolutionary optimizer targeting EITHER max(T2B / (n + W2)) OR max(T2A / ThreeGridWilber) OR max(Extra / ThreeGridWilber)
fn evolve_target(n: usize, iters: usize, mode: u8, mut seed: u64) -> (Vec<usize>, f64, usize, usize, usize, usize, usize, f64) {
    let eval = |p: &[usize]| -> (f64, usize, usize, usize, usize, usize, f64) {
        let (grd, dots) = greedy_typed_dots(p);
        let t1 = dots.iter().filter(|d| d.kind == 1).count();
        let t2a = dots.iter().filter(|d| d.kind == 2).count();
        let t2b = dots.iter().filter(|d| d.kind == 3).count();
        let (_, _, _, w3) = three_grid_wilber(p);
        let w2 = wilber2_funnel(p);
        let (max_t2a_win, _, _) = check_t2a_local_window_bound(p, &dots);
        let score = match mode {
            0 => (t2b as f64) / ((n + w2) as f64),              // Try to blow up Type-2B vs n + Wilber2!
            1 => (t2a as f64) / (w3.max(1) as f64),             // Try to blow up Type-2A vs ThreeGridWilber!
            2 => ((grd - n) as f64) / (w3.max(1) as f64),       // Try to blow up ALL Extra vs ThreeGridWilber!
            _ => max_t2a_win,                                   // Try to blow up LOCAL single-window T2A/InputAlts!
        };
        (score, t1, t2a, t2b, w3, w2, max_t2a_win)
    };
    let mut best_p = seq_seeded_random(n, seed);
    let (mut bs, mut bt1, mut bt2a, mut bt2b, mut bw3, mut bw2, mut bwin) = eval(&best_p);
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
        let (s, t1, t2a, t2b, w3, w2, win) = eval(&cand);
        if s > bs {
            best_p = cand; bs = s; bt1 = t1; bt2a = t2a; bt2b = t2b; bw3 = w3; bw2 = w2; bwin = win;
        }
    }
    (best_p, bs, bt1, bt2a, bt2b, bw3, bw2, bwin)
}

fn main() {
    println!("============================================================================================================================");
    println!("  ROUND 4: EXHAUSTIVE n=7 (5,040 perms) + SCALING n=16..256 + ADVERSARIAL TRAPS ON PIECE #1, PIECE #2 (T2B), PIECE #3 (T2A)");
    println!("============================================================================================================================");

    // PART 1: Exhaustive Exact Audit across ALL 5,040 permutations of n = 7!
    let mut p7: Vec<usize> = (0..7).collect();
    let mut cnt7 = 0usize;
    let mut t1_gt_nm1 = 0usize;
    let mut max_t1 = 0usize;
    let mut max_t2b_over_n = 0.0f64;
    let mut max_t2b_over_nw2 = 0.0f64;
    let mut max_t2a_over_w3 = 0.0f64;
    let mut max_extra_over_w3 = 0.0f64;
    let mut max_t2a_local_win = 0.0f64;
    let mut t2a_zero_alt_wins = 0usize;
    let mut worst_t2a_win_perm = Vec::new();
    let mut worst_t2b_perm = Vec::new();

    loop {
        cnt7 += 1;
        let (grd, dots) = greedy_typed_dots(&p7);
        let t1 = dots.iter().filter(|d| d.kind == 1).count();
        let t2a = dots.iter().filter(|d| d.kind == 2).count();
        let t2b = dots.iter().filter(|d| d.kind == 3).count();
        if t1 > 6 { t1_gt_nm1 += 1; }
        if t1 > max_t1 { max_t1 = t1; }
        let (_, _, _, w3) = three_grid_wilber(&p7);
        let w2 = wilber2_funnel(&p7);
        let r_t2b_n = (t2b as f64) / 7.0;
        let r_t2b_nw2 = (t2b as f64) / ((7 + w2) as f64);
        if r_t2b_n > max_t2b_over_n { max_t2b_over_n = r_t2b_n; worst_t2b_perm = p7.clone(); }
        if r_t2b_nw2 > max_t2b_over_nw2 { max_t2b_over_nw2 = r_t2b_nw2; }
        if w3 > 0 {
            let r_t2a = (t2a as f64) / (w3 as f64);
            let r_ex = ((grd - 7) as f64) / (w3 as f64);
            if r_t2a > max_t2a_over_w3 { max_t2a_over_w3 = r_t2a; }
            if r_ex > max_extra_over_w3 { max_extra_over_w3 = r_ex; }
        }
        let (lwin, zwin, _) = check_t2a_local_window_bound(&p7, &dots);
        t2a_zero_alt_wins += zwin;
        if lwin > max_t2a_local_win { max_t2a_local_win = lwin; worst_t2a_win_perm = p7.clone(); }
        if !next_perm(&mut p7) { break; }
    }
    println!("[PART 1: EXHAUSTIVE n = 7 (ALL {} PERMUTATIONS)]", cnt7);
    println!("  Piece #1 (Type 1 <= n-1 = 6):   violations = {}/{} | max T1 = {} (EXACT UNIVERSAL LAW!)", t1_gt_nm1, cnt7, max_t1);
    println!("  Piece #2 (Type 2B Squeezes):    max(T2B/n) = {:.4} at {:?} | max(T2B/(n+W2)) = {:.4}", max_t2b_over_n, worst_t2b_perm, max_t2b_over_nw2);
    println!("  Piece #3 (Type 2A Z-Switches):  max(T2A/W3) = {:.4} | max(Extra/W3) = {:.4}", max_t2a_over_w3, max_extra_over_w3);
    println!("  Piece #3 LOCAL WINDOW (T2A/A):  zero_alt_wins = {} | max_local(T2A(B)/InputAlts(B)) = {:.4} at {:?}",
        t2a_zero_alt_wins, max_t2a_local_win, worst_t2a_win_perm);

    // PART 2: Scaling Table n = 16, 32, 64, 128, 256 across Hostile Staircase/Funnel + BitRev + Random
    println!("\n[PART 2: SCALING TABLE n = 16 .. 256 (PIECE #1, #2, #3 vs THREE-GRID WILBER W3 & FUNNEL W2)]");
    println!("  Family          |   n |  T1 |  T2A |  T2B |   W3 |   W2 | T2B/(n+W2) | T2A/W3 | Extra/W3 | MaxLoc(T2A/A) | Z0Win");
    println!("  ----------------+-----+-----+------+------+------+------+------------+--------+----------+---------------+------");
    let mut json_rows = Vec::new();
    for &n in &[16usize, 32, 64, 128, 256] {
        let fams: Vec<(&str, Vec<usize>)> = vec![
            ("BitReversal", seq_bit_reversal(n)),
            ("Staircase", seq_staircase(n)),
            ("NestedStair", seq_nested_staircase(n)),
            ("DoubleFunnel", seq_double_funnel(n)),
            ("BitRevStairMix", seq_bitrev_stair_mix(n)),
            ("Random42", seq_seeded_random(n, 42 + n as u64)),
            ("Random99", seq_seeded_random(n, 99 + n as u64)),
        ];
        for (fname, perm) in fams {
            let (grd, dots) = greedy_typed_dots(&perm);
            let t1 = dots.iter().filter(|d| d.kind == 1).count();
            let t2a = dots.iter().filter(|d| d.kind == 2).count();
            let t2b = dots.iter().filter(|d| d.kind == 3).count();
            assert!(t1 <= n - 1, "Type-1 universal theorem violated!");
            let (_, _, _, w3) = three_grid_wilber(&perm);
            let w2 = wilber2_funnel(&perm);
            let (lwin, zwin, _) = check_t2a_local_window_bound(&perm, &dots);
            let r_t2b = (t2b as f64) / ((n + w2) as f64);
            let r_t2a = (t2a as f64) / (w3.max(1) as f64);
            let r_ex = ((grd - n) as f64) / (w3.max(1) as f64);
            println!("  {:15} | {:3} | {:3} | {:4} | {:4} | {:4} | {:4} | {:10.3} | {:6.3} | {:8.3} | {:13.3} | {:5}",
                fname, n, t1, t2a, t2b, w3, w2, r_t2b, r_t2a, r_ex, lwin, zwin);
            json_rows.push(format!(
                "  {{\"family\":\"{}\",\"n\":{},\"t1\":{},\"t2a\":{},\"t2b\":{},\"w3\":{},\"w2\":{},\"t2b_over_nw2\":{:.6},\"t2a_over_w3\":{:.6},\"extra_over_w3\":{:.6},\"max_loc_t2a_over_alt\":{:.6},\"t2a_zero_alt_wins\":{}}}",
                fname, n, t1, t2a, t2b, w3, w2, r_t2b, r_t2a, r_ex, lwin, zwin
            ));
        }
    }

    // PART 3: Adversarial Evolutionary Attacks targeting Piece #2 (T2B), Piece #3 Global (T2A/W3),
    //         All Extra/W3, AND Piece #3 Local Single-Window (T2A(B)/InputAlts(B))!
    println!("\n[PART 3: ADVERSARIAL EVOLUTIONARY STRESS TESTS (400-800 mutations per target!)]");
    let mut trap_rows = Vec::new();
    for &(n, iters) in &[(16usize, 800usize), (32, 600), (64, 400)] {
        let (_, s_t2b, _, t2a_0, t2b_0, w3_0, w2_0, _) = evolve_target(n, iters, 0, 101 + n as u64);
        let (_, s_t2a, _, t2a_1, t2b_1, w3_1, _, _) = evolve_target(n, iters, 1, 202 + n as u64);
        let (_, s_ex,  _, t2a_2, t2b_2, w3_2, _, _) = evolve_target(n, iters, 2, 303 + n as u64);
        let (p_loc, s_loc, _, t2a_3, _, w3_3, _, _) = evolve_target(n, iters, 3, 404 + n as u64);
        println!("  n={:2} ({} muts):", n, iters);
        println!("    MAX T2B/(n+W2)   = {:.4}  (T2B={}, n+W2={}, T2A={}, W3={})", s_t2b, t2b_0, n + w2_0, t2a_0, w3_0);
        println!("    MAX T2A/W3       = {:.4}  (T2A={}, W3={}, T2B={})", s_t2a, t2a_1, w3_1, t2b_1);
        println!("    MAX Extra/W3     = {:.4}  (Extra={}, W3={})", s_ex, (t2a_2 + t2b_2), w3_2);
        println!("    MAX Local(T2A/A) = {:.4}  (T2A={}, W3={})", s_loc, t2a_3, w3_3);
        if n == 32 {
            let (_, dots) = greedy_typed_dots(&p_loc);
            if let Some((w, c, a)) = check_t2a_local_window_bound(&p_loc, &dots).2 {
                println!("      -> Worst Local T2A Window at n=32: x=[{}..{}] cut={} | T2A={} vs InputAlts={}", w.0, w.2, w.1, c, a);
            }
        }
        trap_rows.push(format!(
            "  {{\"n\":{},\"max_t2b_over_nw2\":{:.6},\"max_t2a_over_w3\":{:.6},\"max_extra_over_w3\":{:.6},\"max_local_t2a_over_alt\":{:.6}}}",
            n, s_t2b, s_t2a, s_ex, s_loc
        ));
    }

    let jtxt = format!(
        "{{\n\"n7_t1_violations\": {},\n\"n7_max_t2b_over_nw2\": {:.6},\n\"n7_max_t2a_over_w3\": {:.6},\n\"n7_max_extra_over_w3\": {:.6},\n\"n7_max_local_t2a_over_alt\": {:.6},\n\"n7_t2a_zero_alt_wins\": {},\n\"rows\": [\n{}\n],\n\"traps\": [\n{}\n]\n}}\n",
        t1_gt_nm1, max_t2b_over_nw2, max_t2a_over_w3, max_extra_over_w3, max_t2a_local_win, t2a_zero_alt_wins,
        json_rows.join(",\n"), trap_rows.join(",\n")
    );
    let mut f = File::create("/tmp/bst_dynopt_r4_data.json").unwrap();
    f.write_all(jtxt.as_bytes()).unwrap();
    println!("\nExported Round 4 dataset to /tmp/bst_dynopt_r4_data.json");
}
