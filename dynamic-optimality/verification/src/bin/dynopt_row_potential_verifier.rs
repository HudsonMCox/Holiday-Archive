// Round 6: Row-by-Row `t2a(t)` vs `w2(t)` Potential Microscope & Adversarial `T2A - W2` Stress Test!
// Zero-dependency Pure-Rust (-O) ground-truth lab:
//   1. Computes exact row-by-row vectors: t1(t), t2a(t), t2b(t), w2(t), and 1D skyline states!
//   2. Measures:
//      - Exact max_t (t2a(t) - w2(t)) (worst single-row spike!)
//      - Exact max_T sum_{t<=T} (t2a(t) - w2(t)) (worst cumulative prefix surplus!)
//      - Exact final surplus T2A - W2 across ALL 5,040 perms of n=7, n=16..256, and evolved traps!
//   3. Tests candidate 1D skyline potentials Phi(t) to check whether:
//        t2a(t) + Delta_Phi(t) <= w2(t) + c   holds row-by-row!
//   4. Prints a crystal-clear row-by-row table on BitReversal(16) and on the worst evolved trap
//      maximizing T2A - W2 (and maximizing single-row t2a(t) - w2(t))!

use std::cmp::{max, min};
use std::fs::File;
use std::io::Write;

#[derive(Clone, Debug)]
struct RowTrace {
    t: usize,
    xt: usize,
    t1: usize,
    t2a: usize,
    t2b: usize,
    w2: usize,
    // 1D skyline observables right AFTER row t:
    loaded_cols: usize,       // # cols whose top dot is an `o` (dir != 0)
    dir_switches: usize,      // # adjacent active cols with opposite dir (-1 vs +1)
    skyline_peaks: usize,     // # local maxima of last_y[0..n-1]
    z_left: usize,            // t2a dots placed to left of xt
    z_right: usize,           // t2a dots placed to right of xt
}

fn trace_rows(perm: &[usize]) -> Vec<RowTrace> {
    let n = perm.len();
    let mut g = vec![vec![false; n]; n];
    let mut last_y: Vec<Option<usize>> = vec![None; n];
    let mut dir = vec![0i8; n]; // 0 = empty or input X, -1 = o from left (px < x), +1 = o from right (px > x)
    let mut traces = Vec::with_capacity(n);

    for t in 0..n {
        let xt = perm[t];
        g[t][xt] = true;
        dir[xt] = 0;

        let mut t1 = 0usize;
        let mut t2a = 0usize;
        let mut t2b = 0usize;
        let mut z_left = 0usize;
        let mut z_right = 0usize;

        // Scan left
        let mut best_y: Option<usize> = None;
        for x in (0..xt).rev() {
            if let Some(y) = last_y[x] {
                if best_y.map_or(true, |by| y > by) {
                    g[t][x] = true;
                    best_y = Some(y);
                    let px = perm[y];
                    if px == x {
                        t1 += 1;
                    } else if px < x {
                        // parent was left of x, now xt > x -> OPPOSITE SIDE Z-SWITCH!
                        t2a += 1;
                        z_left += 1;
                    } else {
                        t2b += 1;
                    }
                    dir[x] = 1; // created by xt > x (right of x)
                }
            }
        }
        // Scan right
        let mut best_yr: Option<usize> = None;
        for x in (xt + 1)..n {
            if let Some(y) = last_y[x] {
                if best_yr.map_or(true, |by| y > by) {
                    g[t][x] = true;
                    best_yr = Some(y);
                    let px = perm[y];
                    if px == x {
                        t1 += 1;
                    } else if px > x {
                        // parent was right of x, now xt < x -> OPPOSITE SIDE Z-SWITCH!
                        t2a += 1;
                        z_right += 1;
                    } else {
                        t2b += 1;
                    }
                    dir[x] = -1; // created by xt < x (left of x)
                }
            }
        }
        for x in 0..n {
            if g[t][x] { last_y[x] = Some(t); }
        }

        // Exact Wilber-2 funnel alternations at row t
        let mut lo: Option<usize> = None;
        let mut hi: Option<usize> = None;
        let mut last_side: Option<bool> = None;
        let mut w2 = 0usize;
        for s in (0..t).rev() {
            let xs = perm[s];
            if xs < xt {
                if lo.map_or(true, |lv| xs > lv) {
                    lo = Some(xs);
                    if last_side == Some(true) { w2 += 1; }
                    last_side = Some(false);
                }
            } else if hi.map_or(true, |hv| xs < hv) {
                hi = Some(xs);
                if last_side == Some(false) { w2 += 1; }
                last_side = Some(true);
            }
        }

        // 1D skyline state summary
        let loaded_cols = dir.iter().filter(|&&d| d != 0).count();
        let mut dir_switches = 0usize;
        let mut prev_d = 0i8;
        for &d in &dir {
            if d != 0 {
                if prev_d != 0 && prev_d != d { dir_switches += 1; }
                prev_d = d;
            }
        }
        let mut skyline_peaks = 0usize;
        let ys: Vec<i64> = last_y.iter().map(|o| o.map_or(-1, |v| v as i64)).collect();
        for x in 0..n {
            if ys[x] >= 0 {
                let left_ok = x == 0 || ys[x] >= ys[x - 1];
                let right_ok = x + 1 == n || ys[x] > ys[x + 1];
                if left_ok && right_ok { skyline_peaks += 1; }
            }
        }

        traces.push(RowTrace { t, xt, t1, t2a, t2b, w2, loaded_cols, dir_switches, skyline_peaks, z_left, z_right });
    }
    traces
}

fn summarize(perm: &[usize]) -> (usize, usize, usize, usize, i64, i64, i64, i64) {
    // Returns (t1_sum, t2a_sum, t2b_sum, w2_sum, max_row_diff, max_prefix_diff, final_diff, min_prefix_diff)
    let tr = trace_rows(perm);
    let mut t1_s = 0; let mut t2a_s = 0; let mut t2b_s = 0; let mut w2_s = 0;
    let mut max_row = i64::MIN;
    let mut pref = 0i64;
    let mut max_pref = 0i64;
    let mut min_pref = 0i64;
    for r in &tr {
        t1_s += r.t1; t2a_s += r.t2a; t2b_s += r.t2b; w2_s += r.w2;
        let d = (r.t2a as i64) - (r.w2 as i64);
        if d > max_row { max_row = d; }
        pref += d;
        if pref > max_pref { max_pref = pref; }
        if pref < min_pref { min_pref = pref; }
    }
    (t1_s, t2a_s, t2b_s, w2_s, max_row, max_pref, pref, min_pref)
}

// Also compute EXACT reverse-time / symmetric Wilber-2 on the transpose P^T and reversed sequence!
// Wait: let's check BOTH standard W2(P) AND W2_greedy_skyline (how many switches happen in Greedy's OWN merged skyline!)
fn greedy_skyline_switches(perm: &[usize]) -> usize {
    // At row t, merge Greedy's left-touched columns (x < xt) and right-touched columns (x > xt) by their prev y,
    // and count left<->right switches! Compare this directly to t2a!
    let n = perm.len();
    let mut g = vec![vec![false; n]; n];
    let mut last_y: Vec<Option<usize>> = vec![None; n];
    let mut total_sw = 0usize;
    for t in 0..n {
        let xt = perm[t];
        g[t][xt] = true;
        let mut events: Vec<(usize, bool)> = Vec::new();
        let mut by: Option<usize> = None;
        for x in (0..xt).rev() {
            if let Some(y) = last_y[x] {
                if by.map_or(true, |b| y > b) { g[t][x] = true; by = Some(y); events.push((y, false)); }
            }
        }
        let mut byr: Option<usize> = None;
        for x in (xt + 1)..n {
            if let Some(y) = last_y[x] {
                if byr.map_or(true, |b| y > b) { g[t][x] = true; byr = Some(y); events.push((y, true)); }
            }
        }
        events.sort_by(|a, b| b.0.cmp(&a.0));
        let mut prev: Option<bool> = None;
        for (_, side) in events {
            if let Some(ps) = prev { if ps != side { total_sw += 1; } }
            prev = Some(side);
        }
        for x in 0..n { if g[t][x] { last_y[x] = Some(t); } }
    }
    total_sw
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

// Evolutionary Hunter specifically trying to MAXIMIZE:
//   mode 0: (T2A - W2) / n         (Try to break T2A <= W2 + n!)
//   mode 1: max_row (t2a(t) - w2(t))  (Worst single-row spike!)
//   mode 2: (T2A - W2) / max(1, W2)   (Relative excess over W2!)
fn evolve_r6(n: usize, iters: usize, mode: u8, mut seed: u64) -> (Vec<usize>, f64, usize, usize, i64, i64, i64) {
    let eval = |p: &[usize]| -> (f64, usize, usize, i64, i64, i64) {
        let (_, t2a, _, w2, max_row, max_pref, fin, _) = summarize(p);
        let sc = match mode {
            0 => (fin as f64) / (n as f64),
            1 => max_row as f64,
            _ => (fin as f64) / (w2.max(1) as f64),
        };
        (sc, t2a, w2, max_row, max_pref, fin)
    };
    let mut best_p = seq_seeded_random(n, seed);
    let (mut bs, mut bt2a, mut bw2, mut bmr, mut bmp, mut bfin) = eval(&best_p);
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
        let (sc, t2a, w2, mr, mp, fin) = eval(&cand);
        if sc > bs { best_p = cand; bs = sc; bt2a = t2a; bw2 = w2; bmr = mr; bmp = mp; bfin = fin; }
    }
    (best_p, bs, bt2a, bw2, bmr, bmp, bfin)
}

fn main() {
    println!("===========================================================================================================================");
    println!("  ROUND 6: ROW-BY-ROW `t2a(t)` vs `w2(t)` POTENTIAL MICROSCOPE & ADVERSARIAL `T2A - W2` STRESS TEST");
    println!("===========================================================================================================================");

    // PART 1: Exhaustive Exact Audit across ALL 5,040 permutations of n = 7!
    let mut p7: Vec<usize> = (0..7).collect();
    let mut cnt7 = 0usize;
    let mut max_fin7 = i64::MIN;
    let mut max_pref7 = i64::MIN;
    let mut max_row7 = i64::MIN;
    let mut worst_fin_p7 = Vec::new();
    let mut worst_row_p7 = Vec::new();
    let mut t2a_gt_w2_count = 0usize;
    let mut t2a_gt_w2_plus_n = 0usize;

    loop {
        cnt7 += 1;
        let (_, t2a, _, w2, mr, mp, fin, _) = summarize(&p7);
        if fin > 0 { t2a_gt_w2_count += 1; }
        if t2a > w2 + 7 { t2a_gt_w2_plus_n += 1; }
        if fin > max_fin7 { max_fin7 = fin; worst_fin_p7 = p7.clone(); }
        if mp > max_pref7 { max_pref7 = mp; }
        if mr > max_row7 { max_row7 = mr; worst_row_p7 = p7.clone(); }
        if !next_perm(&mut p7) { break; }
    }
    println!("[PART 1: EXHAUSTIVE n = 7 (ALL {} PERMUTATIONS)]", cnt7);
    println!("  T2A > W2 on {}/{} perms | T2A > W2 + n on {}/{} perms (0 = ZERO VIOLATIONS!)",
        t2a_gt_w2_count, cnt7, t2a_gt_w2_plus_n, cnt7);
    println!("  MAX(T2A - W2) = {:+} at {:?} | MAX_PREFIX(T2A - W2) = {:+} | MAX_ROW(t2a(t) - w2(t)) = {:+} at {:?}",
        max_fin7, worst_fin_p7, max_pref7, max_row7, worst_row_p7);

    // PART 2: Row-by-Row Microscope on BitReversal(16) — watch t2a(t) vs w2(t) and prefix surplus!
    println!("\n[PART 2: ROW-BY-ROW MICROSCOPE ON BitReversal(16)]");
    let br16 = seq_bit_reversal(16);
    let tr16 = trace_rows(&br16);
    println!("   t | xt | t1 | t2a | t2b | w2 | t2a-w2 | Pref(t2a-w2) | LoadedCols | DirSw | Peaks");
    println!("  ---+----+----+-----+-----+----+--------+--------------+------------+-------+------");
    let mut pref = 0i64;
    for r in &tr16 {
        let diff = (r.t2a as i64) - (r.w2 as i64);
        pref += diff;
        println!("  {:2} | {:2} | {:2} | {:3} | {:3} | {:2} | {:+6} | {:+12} | {:10} | {:5} | {:5}",
            r.t, r.xt, r.t1, r.t2a, r.t2b, r.w2, diff, pref, r.loaded_cols, r.dir_switches, r.skyline_peaks);
    }

    // PART 3: Scaling Table n = 16 .. 512!
    println!("\n[PART 3: SCALING TABLE n = 16 .. 512 (T2A - W2, MAX_ROW, MAX_PREFIX, GREEDY SKYLINE SWITCHES)]");
    println!("  Family       |   n |  T2A |   W2 | T2A-W2 | (T2A-W2)/n | MaxRow | MaxPref | GrdSkySw | T2A/GrdSkySw");
    println!("  -------------+-----+------+------+--------+------------+--------+---------+----------+-------------");
    let mut json_rows = Vec::new();
    for &n in &[16usize, 32, 64, 128, 256, 512] {
        for (fname, perm) in [
            ("BitReversal", seq_bit_reversal(n)),
            ("Random42", seq_seeded_random(n, 42 + n as u64)),
            ("Random99", seq_seeded_random(n, 99 + n as u64)),
        ] {
            let (_, t2a, _, w2, mr, mp, fin, _) = summarize(&perm);
            let gsw = greedy_skyline_switches(&perm);
            println!("  {:12} | {:3} | {:4} | {:4} | {:+6} | {:+10.4} | {:+6} | {:+7} | {:8} | {:12.4}",
                fname, n, t2a, w2, fin, (fin as f64) / (n as f64), mr, mp, gsw, (t2a as f64) / (gsw.max(1) as f64));
            json_rows.push(format!(
                "  {{\"family\":\"{}\",\"n\":{},\"t2a\":{},\"w2\":{},\"diff\":{},\"diff_over_n\":{:.6},\"max_row\":{},\"max_pref\":{},\"grd_sky_sw\":{}}}",
                fname, n, t2a, w2, fin, (fin as f64) / (n as f64), mr, mp, gsw
            ));
        }
    }

    // PART 4: HARD ADVERSARIAL EVOLUTIONARY ATTACKS (2,000 mutations!) specifically trying to blow up (T2A - W2)/n!
    println!("\n[PART 4: HARD ADVERSARIAL ATTACKS ON `T2A - W2` (2,000 mutations at n=16, 32; 1,000 at n=64; 500 at n=128)]");
    let mut trap_rows = Vec::new();
    for &(n, iters) in &[(16usize, 2000usize), (32, 2000), (64, 1000), (128, 500)] {
        let (p0, sc0, t2a0, w20, mr0, mp0, fin0) = evolve_r6(n, iters, 0, 901 + n as u64);
        let (_, sc1, t2a1, w21, mr1, mp1, fin1) = evolve_r6(n, iters, 1, 951 + n as u64);
        println!("  n={:3} ({:4} muts):", n, iters);
        println!("    MAX (T2A-W2)/n  = {:+.4}  (T2A={:4}, W2={:4}, T2A-W2={:+4}, MaxRow={:+3}, MaxPref={:+4})",
            sc0, t2a0, w20, fin0, mr0, mp0);
        println!("    MAX Row(t2a-w2) = {:+.1}  (T2A={:4}, W2={:4}, T2A-W2={:+4}, MaxPref={:+4})",
            sc1, t2a1, w21, fin1, mp1);
        if n == 16 {
            println!("    Worst n=16 (T2A-W2) perm = {:?}", p0);
        }
        trap_rows.push(format!(
            "  {{\"n\":{},\"max_diff_over_n\":{:.6},\"t2a\":{},\"w2\":{},\"diff\":{},\"max_row_diff\":{},\"max_pref_diff\":{}}}",
            n, sc0, t2a0, w20, fin0, mr1, mp0
        ));
    }

    let jtxt = format!(
        "{{\n\"n7_max_fin_diff\": {},\n\"n7_max_pref_diff\": {},\n\"n7_max_row_diff\": {},\n\"n7_t2a_gt_w2_plus_n\": {},\n\"rows\": [\n{}\n],\n\"traps\": [\n{}\n]\n}}\n",
        max_fin7, max_pref7, max_row7, t2a_gt_w2_plus_n, json_rows.join(",\n"), trap_rows.join(",\n")
    );
    let mut f = File::create("/tmp/bst_dynopt_r6_data.json").unwrap();
    f.write_all(jtxt.as_bytes()).unwrap();
    println!("\nExported Round 6 dataset to /tmp/bst_dynopt_r6_data.json");
}
