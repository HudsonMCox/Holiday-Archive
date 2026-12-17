// Round 3 (Angle A): Direct 1D Seam-Free Radon Charging of Greedy BST's `o` Dots!
// Zero-dependency Pure-Rust (-O) ground-truth microscope:
//   1. Exact Case-1 (direct X-corner) vs Case-2 (cascaded o-corner) decomposition of EVERY Greedy `o` dot
//   2. Exact Tightest-Window Assignment: maps every Greedy step (x, t) <-> (x_t, t) to its tightest
//      Seam-Free 3-Shift 1D Vertical Radon Window B = [lo..cut | cut+1..hi] (width W in [2w, 6w))
//   3. Compares GreedyCross(B) vs InputAlts(B) (1D input alternations in B) vs PeelRects(B)
//      both globally (sum over all windows) AND worst-case window-by-window!
//   4. Tests Exact Greedy-to-Input Ancestor Projection: tracing each Case-2 `o` dot to its nearest
//      empty input rectangle & measuring maximum multiplicity (load per IRB rectangle!)
//   5. Prints zoomed ASCII view of the SINGLE HARDEST charging window so we can see why Greedy
//      exceeds (or obeys!) local 1D window charging.

use std::cmp::{max, min};
use std::collections::BTreeMap;
use std::fs::File;
use std::io::Write;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Rect {
    t1: usize,
    t2: usize,
    x1: usize,
    x2: usize,
}

#[derive(Clone, Debug)]
struct GreedyDot {
    t: usize,
    x: usize,
    xt: usize,
    y_prev: usize,
    is_case1_input: bool, // true if (x, y_prev) was an original input dot X; false if it was an earlier `o`!
    cascade_depth: usize, // 0 if Case 1; 1 + depth(x, y_prev) if Case 2!
}

fn greedy_bst_trace(perm: &[usize]) -> (usize, Vec<Vec<bool>>, Vec<GreedyDot>) {
    let n = perm.len();
    let mut g = vec![vec![false; n]; n];
    let mut depth_grid = vec![vec![0usize; n]; n];
    let mut last_y: Vec<Option<usize>> = vec![None; n];
    let mut dots = Vec::new();
    let mut total = 0usize;

    for t in 0..n {
        let xt = perm[t];
        g[t][xt] = true;
        depth_grid[t][xt] = 0;
        total += 1;

        let mut best_y: Option<usize> = None;
        for x in (0..xt).rev() {
            if let Some(y) = last_y[x] {
                if best_y.map_or(true, |by| y > by) {
                    g[t][x] = true;
                    total += 1;
                    best_y = Some(y);
                    let is_c1 = perm[y] == x;
                    let cd = if is_c1 { 0 } else { depth_grid[y][x] + 1 };
                    depth_grid[t][x] = cd;
                    dots.push(GreedyDot { t, x, xt, y_prev: y, is_case1_input: is_c1, cascade_depth: cd });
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
                    let is_c1 = perm[y] == x;
                    let cd = if is_c1 { 0 } else { depth_grid[y][x] + 1 };
                    depth_grid[t][x] = cd;
                    dots.push(GreedyDot { t, x, xt, y_prev: y, is_case1_input: is_c1, cascade_depth: cd });
                }
            }
        }
        for x in 0..n {
            if g[t][x] { last_y[x] = Some(t); }
        }
    }
    (total, g, dots)
}

fn all_unsat_fast(perm: &[usize]) -> Vec<Rect> {
    let n = perm.len();
    let mut out = Vec::new();
    for t1 in 0..n {
        let x1 = perm[t1];
        let mut left_max: Option<usize> = None;
        let mut right_min: Option<usize> = None;
        for t2 in (t1 + 1)..n {
            let x2 = perm[t2];
            if x2 < x1 {
                if left_max.map_or(true, |lm| x2 > lm) {
                    out.push(Rect { t1, t2, x1: x2, x2: x1 });
                    left_max = Some(x2);
                }
            } else if right_min.map_or(true, |rm| x2 < rm) {
                out.push(Rect { t1, t2, x1, x2 });
                right_min = Some(x2);
            }
        }
    }
    out.sort(); out.dedup(); out
}

fn indep(a: &Rect, b: &Rect) -> bool {
    if a == b { return false; }
    let pin = |t: usize, x: usize, r: &Rect| t > r.t1 && t < r.t2 && x > r.x1 && x < r.x2;
    for &(t, x) in &[(a.t1, a.x1), (a.t1, a.x2), (a.t2, a.x1), (a.t2, a.x2)] {
        if pin(t, x, b) { return false; }
    }
    for &(t, x) in &[(b.t1, b.x1), (b.t1, b.x2), (b.t2, b.x1), (b.t2, b.x2)] {
        if pin(t, x, a) { return false; }
    }
    true
}

fn pack_irb_rects(cands: &[Rect]) -> Vec<Rect> {
    let m = cands.len();
    if m == 0 { return Vec::new(); }
    let mut conflict = vec![Vec::new(); m];
    for i in 0..m {
        for j in (i + 1)..m {
            if !indep(&cands[i], &cands[j]) {
                conflict[i].push(j);
                conflict[j].push(i);
            }
        }
    }
    let mut alive = vec![true; m];
    let mut deg: Vec<usize> = conflict.iter().map(|v| v.len()).collect();
    let mut chosen = Vec::new();
    loop {
        let mut best: Option<(usize, usize)> = None;
        for i in 0..m {
            if alive[i] && best.map_or(true, |(bd, _)| deg[i] < bd) {
                best = Some((deg[i], i));
            }
        }
        let Some((_, u)) = best else { break; };
        chosen.push(cands[u].clone());
        alive[u] = false;
        let nbrs = conflict[u].clone();
        for &v in &nbrs {
            if alive[v] {
                alive[v] = false;
                for &w in &conflict[v] {
                    if alive[w] && deg[w] > 0 { deg[w] -= 1; }
                }
            }
        }
    }
    chosen
}

// Compute 1D Input Alternations across cut in vertical window [lo..hi]
fn window_input_alts(perm: &[usize], lo: i64, cut: i64, hi: i64) -> (usize, usize) {
    let mut pts_in = 0usize;
    let mut alts = 0usize;
    let mut prev_side: Option<bool> = None;
    for &x in perm {
        let xi = x as i64;
        if xi >= lo && xi <= hi {
            pts_in += 1;
            let side = xi > cut;
            if let Some(ps) = prev_side {
                if ps != side { alts += 1; }
            }
            prev_side = Some(side);
        }
    }
    (pts_in, alts)
}

// Assign each Greedy `o` dot (x, xt) with x1 = min(x,xt), x2 = max(x,xt) to its TIGHTEST
// Seam-Free 3-Shift Vertical Window (lo, cut, hi) such that lo <= x1 <= cut < x2 <= hi!
fn tightest_seamfree_window(x1: usize, x2: usize, n: usize) -> (i64, i64, i64) {
    let a = x1 as i64;
    let b = x2 as i64;
    let mut width = 2i64;
    while width <= (n as i64) * 4 {
        let half = width / 2;
        for sh in 0..3i64 {
            let offset = (sh * width) / 3;
            // Find tile index containing `a`
            let rel = a + offset;
            let k = rel.div_euclid(width);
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

// Sequence generators
fn seq_bit_reversal(n: usize) -> Vec<usize> {
    let mut bits = 0; let mut t = n - 1; while t > 0 { bits += 1; t >>= 1; }
    let mut v: Vec<(usize, usize)> = (0..n).map(|i| {
        let mut r = 0; let mut x = i;
        for _ in 0..bits { r = (r << 1) | (x & 1); x >>= 1; }
        (r, i)
    }).collect();
    v.sort(); v.into_iter().map(|(_, i)| i).collect()
}

fn seq_sheared_bitrev(n: usize) -> Vec<usize> {
    let b = max(4, n / 4);
    let mut out = Vec::with_capacity(n);
    let mut start = 0;
    while start < n {
        let len = min(b, n - start);
        for v in seq_bit_reversal(len) { out.push(start + v); }
        start += len;
    }
    out
}

fn seq_diagonal_wave(n: usize) -> Vec<usize> {
    let mut res = Vec::with_capacity(n);
    let mut i = 0;
    while i < n {
        if i + 2 < n { res.push(i + 2); res.push(i); res.push(i + 1); i += 3; }
        else if i + 1 < n { res.push(i + 1); res.push(i); i += 2; }
        else { res.push(i); i += 1; }
    }
    res
}

fn seq_deque_zip(n: usize) -> Vec<usize> {
    let mut res = Vec::with_capacity(n);
    let (mut l, mut r) = (0, n - 1);
    while l <= r {
        res.push(l); if l < r { res.push(r); }
        l += 1; if r == 0 { break; } r -= 1;
    }
    res
}

fn seq_preorder_balanced(l: usize, r: usize, out: &mut Vec<usize>) {
    if l > r { return; }
    let mid = (l + r) / 2; out.push(mid);
    if mid > l { seq_preorder_balanced(l, mid - 1, out); }
    if mid < r { seq_preorder_balanced(mid + 1, r, out); }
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

fn main() {
    println!("========================================================================================================================");
    println!("  ROUND 3 (ANGLE A): DIRECT 1D SEAM-FREE RADON CHARGING OF GREEDY'S `o` DOTS (Case-1 vs Case-2 + Window Charging)");
    println!("========================================================================================================================");
    println!("  Family         |   n | Extra | Case1(X) | Case2(o) | %Case2 | MaxDep | GrdEmptyIRB | WinGrdSum | WinAltSum | MaxWin(G/A) | ZeroAltWins");
    println!("  ---------------+-----+-------+----------+----------+--------+--------+-------------+-----------+-----------+-------------+------------");

    let mut json_rows = Vec::new();
    let mut worst_global: Option<(f64, String, usize, (i64, i64, i64), usize, usize, usize, Vec<usize>)> = None;

    for &n in &[16usize, 32, 64, 128] {
        let mut pre = Vec::new();
        seq_preorder_balanced(0, n - 1, &mut pre);
        let fams: Vec<(&str, Vec<usize>)> = vec![
            ("BitReversal", seq_bit_reversal(n)),
            ("ShearedBitRev", seq_sheared_bitrev(n)),
            ("DiagonalWave", seq_diagonal_wave(n)),
            ("DequeZip", seq_deque_zip(n)),
            ("PreorderBal", pre),
            ("Random42", seq_seeded_random(n, 42 + n as u64)),
            ("Random99", seq_seeded_random(n, 99 + n as u64)),
        ];
        for (fname, perm) in fams {
            let (grd, _g, dots) = greedy_bst_trace(&perm);
            let extra = grd - n;
            let c1 = dots.iter().filter(|d| d.is_case1_input).count();
            let c2 = extra - c1;
            let max_dep = dots.iter().map(|d| d.cascade_depth).max().unwrap_or(0);

            // Check how many of Greedy's OWN empty rectangles [x, xt] x [y_prev, t] are pairwise independent!
            let grd_rects: Vec<Rect> = dots.iter().map(|d| Rect {
                t1: d.y_prev, t2: d.t, x1: min(d.x, d.xt), x2: max(d.x, d.xt),
            }).collect();
            let grd_irb = pack_irb_rects(&grd_rects).len();

            // Window-by-window Seam-Free 3-Shift Vertical Radon Charging!
            let mut win_grd: BTreeMap<(i64, i64, i64), usize> = BTreeMap::new();
            for d in &dots {
                let w = tightest_seamfree_window(min(d.x, d.xt), max(d.x, d.xt), n);
                *win_grd.entry(w).or_insert(0) += 1;
            }
            let mut sum_alts = 0usize;
            let mut max_ratio = 0.0f64;
            let mut zero_alt_wins = 0usize;
            for (&w, &gc) in &win_grd {
                let (pts_in, alts) = window_input_alts(&perm, w.0, w.1, w.2);
                if alts == 0 {
                    zero_alt_wins += 1;
                } else {
                    sum_alts += alts;
                    let r = (gc as f64) / (alts as f64);
                    if r > max_ratio {
                        max_ratio = r;
                        if n == 64 && worst_global.as_ref().map_or(true, |wg| r > wg.0) {
                            worst_global = Some((r, fname.to_string(), n, w, gc, alts, pts_in, perm.clone()));
                        }
                    }
                }
            }
            let true_irb = pack_irb_rects(&all_unsat_fast(&perm)).len();
            println!("  {:14} | {:3} | {:5} | {:8} | {:8} | {:5.1}% | {:6} | {:5}/{:5} | {:9} | {:9} | {:11.2} | {:11}",
                fname, n, extra, c1, c2, 100.0 * c2 as f64 / extra.max(1) as f64,
                max_dep, grd_irb, true_irb, extra, sum_alts, max_ratio, zero_alt_wins);

            json_rows.push(format!(
                "  {{\"family\":\"{}\",\"n\":{},\"greedy\":{},\"extra\":{},\"case1\":{},\"case2\":{},\"case2_frac\":{:.6},\"max_cascade_depth\":{},\"grd_own_irb\":{},\"true_irb\":{},\"win_alt_sum\":{},\"max_win_grd_over_alt\":{:.6},\"zero_alt_wins\":{}}}",
                fname, n, grd, extra, c1, c2, c2 as f64 / extra.max(1) as f64,
                max_dep, grd_irb, true_irb, sum_alts, max_ratio, zero_alt_wins
            ));
        }
    }

    // ALSO TEST THE DIRECT LOCAL-CHARGING IDENTITY ON GREEDY'S OWN RECTANGLES:
    // How many Greedy `o` dots share the EXACT SAME (x_t, t) vs (x, y_prev) vs conflict degree?
    // And inspect the SINGLE WORST local window at n = 64!
    if let Some((r, fname, n, (lo, cut, hi), gc, alts, pts_in, perm)) = worst_global {
        println!("\n[HARDEST SINGLE 1D SEAM-FREE WINDOW AT n = {}]", n);
        println!("  Family = {} | Window x=[{}..{}] split at cut={} | pts_in={} | GreedyCross={} | InputAlts={} | Ratio = {:.2}x",
            fname, lo, hi, cut, pts_in, gc, alts, r);
        let (_, _, dots) = greedy_bst_trace(&perm);
        let mut wdots: Vec<&GreedyDot> = dots.iter()
            .filter(|d| tightest_seamfree_window(min(d.x, d.xt), max(d.x, d.xt), n) == (lo, cut, hi))
            .collect();
        wdots.sort_by_key(|d| d.t);
        println!("  Exact Greedy `o` dots charged to this window ({} dots):", wdots.len());
        for d in wdots.iter().take(12) {
            println!("    t={:2}: lookup xt={:2} -> dropped o at x={:2} (from prev y={:2}, {})",
                d.t, d.xt, d.x, d.y_prev,
                if d.is_case1_input { "Case1-Input X".to_string() } else { format!("Case2-Cascade(depth={})", d.cascade_depth) });
        }
    }

    // PART 2: CHECK THE EXACT "GREEDY-OWN-IRB vs INPUT-IRB" & "NON-CHAINING CASE-1 vs CASE-2" LAW!
    // Wait: Every time Greedy places a Case-2 dot at (x, t) from (x, y), WHY did (x, y) exist?
    // Because at row y, Greedy looked up some x_y on the OTHER side of x (or same side!)!
    // Check whether EVERY Case-2 dot (x, t) forms a "L-shaped / Z-shaped" chain with a nearby Input Alternation!
    println!("\n[PART 2] TESTING THE 'VERTICAL-COLUMN CASCADE' CHARGING LAW (HOW LONG ARE GREEDY CHAINS?)");
    for &n in &[16usize, 32, 64, 128] {
        for (fname, perm) in [
            ("BitReversal", seq_bit_reversal(n)),
            ("DequeZip", seq_deque_zip(n)),
            ("Random99", seq_seeded_random(n, 99 + n as u64)),
        ] {
            let (grd, _, dots) = greedy_bst_trace(&perm);
            // Count Case-2 dots where (x_t - x) has SAME sign vs OPPOSITE sign as parent step (x_y - x)!
            let mut same_side = 0usize;
            let mut opp_side = 0usize;
            let mut row_x = vec![0usize; n];
            for (t, &x) in perm.iter().enumerate() { row_x[t] = x; }
            for d in &dots {
                if !d.is_case1_input {
                    let parent_xt = row_x[d.y_prev];
                    let s1 = (d.xt as i64) - (d.x as i64);
                    let s2 = (parent_xt as i64) - (d.x as i64);
                    if s1 * s2 > 0 { same_side += 1; } else { opp_side += 1; }
                }
            }
            let c1 = dots.iter().filter(|d| d.is_case1_input).count();
            let c2 = dots.len() - c1;
            println!("  {:12} (n={:3}): Extra={:4} | Case1={:4} ({:4.1}%) | Case2={:4} -> SameSide={:4} ({:4.1}%), OppSide(Z-switch)={:4} ({:4.1}%) | Extra/(Case1+OppSide)={:.3}",
                fname, n, grd - n, c1, 100.0*c1 as f64/(grd-n) as f64, c2,
                same_side, 100.0*same_side as f64/c2.max(1) as f64,
                opp_side, 100.0*opp_side as f64/c2.max(1) as f64,
                (grd - n) as f64 / ((c1 + opp_side).max(1) as f64));
        }
    }

    let jtxt = format!("{{\n\"rows\": [\n{}\n]\n}}\n", json_rows.join(",\n"));
    let mut f = File::create("/tmp/bst_dynopt_r3_charging_data.json").unwrap();
    f.write_all(jtxt.as_bytes()).unwrap();
    println!("\nExported Round 3 charging dataset to /tmp/bst_dynopt_r3_charging_data.json");
}
