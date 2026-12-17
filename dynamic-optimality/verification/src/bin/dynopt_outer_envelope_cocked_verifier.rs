// Round 8: Coupled Greedy-vs-Input Shadow & Cartesian-Tree "Cocked Z-Switch" Potential!
// Zero-dependency Pure-Rust (-O) ground-truth lab testing whether `AllCockedEdges(t)`
// (nodes in the max-Cartesian tree of `last_y_G` whose `dir[x]` is cocked to fire a Z-switch!)
// cancels BOTH StairDrop(512) (+510) AND BitReversal(1024) (+9) down to an O(1) CONSTANT!

use std::cmp::max;
use std::collections::BTreeSet;
use std::fs::File;
use std::io::Write;

const NF: usize = 8;

// Build max-Cartesian tree of `last_y` (merging consecutive equal heights into single plateau nodes
// OR keeping per-column nodes) and count EXACT "Cocked" Z-switch nodes!
fn cartesian_cocked_stats(last_y: &[i64], dir: &[i8]) -> (f64, f64, f64) {
    // 1. Per-column Cartesian tree on active columns (breaking ties by keeping distinct heights?
    //    No: a column x fires a Z-switch at row t iff it is on the visible left/right envelope from xt
    //    AND dir[x] is opposite to (xt - x)! Notice every right-exposed column on the global right envelope
    //    has y[x] > max_{z > x} y[z], and every left-exposed column has y[x] > max_{z < x} y[z]!)
    let n = last_y.len();
    let mut right_env_cocked = 0usize;
    let mut rmax = -1i64;
    for x in (0..n).rev() {
        if last_y[x] > rmax {
            rmax = last_y[x];
            if dir[x] == -1 { right_env_cocked += 1; }
        }
    }
    let mut left_env_cocked = 0usize;
    let mut lmax = -1i64;
    for x in 0..n {
        if last_y[x] > lmax {
            lmax = last_y[x];
            if dir[x] == 1 { left_env_cocked += 1; }
        }
    }

    // 2. Full Cartesian-tree spine cocked count (on ALL active columns):
    //    In max-Cartesian tree of last_y (with tie-break: equal heights don't trigger visibility strictly,
    //    so only STRICTLY greater height blocks visibility):
    //    For each active column x with dir[x] != 0:
    //      - if dir[x] == -1 (loaded from left -> cocked to fire if future xt > x):
    //        it is "cocked" inside its subtree iff NO column z > x with y[z] >= y[x] is closer than its parent?
    //        Equivalently, in the max-Cartesian tree (strictly > on left, >= on right):
    //        x is a RIGHT-DESCENDANT of its left-nearest higher neighbor -> x is cocked on the right!
    //        Wait: even simpler & exact!
    //        A column x with dir[x] = -1 is visible from SOME future xt > x iff there exists xt > x such that
    //        y[x] > max_{x < z < xt} y[z], which holds iff x + 1 < n AND y[x] > y[x+1] (or x+1 is empty)!
    //        Even sharper: count ALL active columns x with dir[x] == -1 that are STRICTLY higher than their
    //        immediate right neighbor (or on right boundary), AND dir[x] == +1 strictly higher than left neighbor!
    //        AND ALSO compute the exact Cartesian-tree "Anti-Aligned Edge Count":
    //        if x is a left child of parent p (so p > x, y[p] >= y[x]) and dir[x] == -1 => COCKED!
    //        if x is a right child of parent p (so p < x, y[p] >= y[x]) and dir[x] == +1 => COCKED!
    //        PLUS root/envelope nodes!
    let active: Vec<usize> = (0..n).filter(|&x| last_y[x] >= 0).collect();
    let m = active.len();
    let mut anti_aligned = 0usize;
    if m > 0 {
        let mut left = vec![None::<usize>; m];
        let mut right = vec![None::<usize>; m];
        let mut parent = vec![None::<usize>; m];
        let mut stack: Vec<usize> = Vec::with_capacity(m);
        for i in 0..m {
            let yi = last_y[active[i]];
            let mut lp = None;
            while let Some(&top) = stack.last() {
                if last_y[active[top]] < yi { lp = stack.pop(); } else { break; }
            }
            if let Some(l) = lp { left[i] = Some(l); parent[l] = Some(i); }
            if let Some(&top) = stack.last() { right[top] = Some(i); parent[i] = Some(top); }
            stack.push(i);
        }
        for i in 0..m {
            let x = active[i];
            if dir[x] == 0 { continue; }
            match parent[i] {
                Some(p) => {
                    // If i is left child of p (x < x_p), it faces RIGHT toward p -> fires Z-switch if dir[x] == -1!
                    // If i is right child of p (x > x_p), it faces LEFT toward p -> fires Z-switch if dir[x] == +1!
                    let is_left_child = left[p] == Some(i);
                    if (is_left_child && dir[x] == -1) || (!is_left_child && dir[x] == 1) {
                        anti_aligned += 1;
                    }
                }
                None => {
                    // Root faces both sides
                    anti_aligned += 1;
                }
            }
        }
    }

    // 3. Exposed-Shadow Count: columns x with dir[x] == -1 where y[x] > y[x+1] (if x+1 < n),
    //    plus dir[x] == +1 where y[x] > y[x-1] (if x > 0)
    let mut exposed_local = 0usize;
    for x in 0..n {
        if dir[x] == -1 {
            if x + 1 < n && last_y[x] > last_y[x + 1] { exposed_local += 1; }
        } else if dir[x] == 1 {
            if x > 0 && last_y[x] > last_y[x - 1] { exposed_local += 1; }
        }
    }

    ((left_env_cocked + right_env_cocked) as f64, anti_aligned as f64, exposed_local as f64)
}

struct StepRow {
    raw_diff: f64, // t2a(t) - w2(t)
    t2a: f64,
    w2: f64,
    dphi: [f64; NF],
}

fn trace_coupled(perm: &[usize]) -> Vec<StepRow> {
    let n = perm.len();
    let mut g = vec![vec![false; n]; n];
    let mut last_y = vec![-1i64; n];
    let mut last_x = vec![-1i64; n]; // Input-only skyline!
    let mut dir = vec![0i8; n];
    let mut prev_phi = [0.0f64; NF];
    let mut out = Vec::with_capacity(n);

    for t in 0..n {
        let xt = perm[t];
        g[t][xt] = true;
        last_x[xt] = t as i64;
        dir[xt] = 0;
        let mut t2a = 0usize;

        let mut by = -1i64;
        for x in (0..xt).rev() {
            let y = last_y[x];
            if y > by {
                g[t][x] = true; by = y;
                let px = perm[y as usize];
                if px != x && px < x { t2a += 1; }
                dir[x] = 1;
            }
        }
        let mut byr = -1i64;
        for x in (xt + 1)..n {
            let y = last_y[x];
            if y > byr {
                g[t][x] = true; byr = y;
                let px = perm[y as usize];
                if px != x && px > x { t2a += 1; }
                dir[x] = -1;
            }
        }
        for x in 0..n { if g[t][x] { last_y[x] = t as i64; } }

        // Exact Wilber-2 at row t
        let mut lo: Option<usize> = None; let mut hi: Option<usize> = None;
        let mut ls: Option<bool> = None; let mut w2 = 0usize;
        for s in (0..t).rev() {
            let xs = perm[s];
            if xs < xt { if lo.map_or(true, |v| xs > v) { lo = Some(xs); if ls == Some(true) { w2 += 1; } ls = Some(false); } }
            else if hi.map_or(true, |v| xs < v) { hi = Some(xs); if ls == Some(false) { w2 += 1; } ls = Some(true); }
        }

        // Compute 8 coupled Greedy-vs-Input & Cocked 1D potentials (all == 0 at t=-1, >= 0 always!)
        let dh_g = last_y.iter().copied().filter(|&v| v >= 0).collect::<BTreeSet<_>>().len() as f64;
        let shadow_cols = (0..n).filter(|&x| last_y[x] > last_x[x]).count() as f64;
        let shadow_dh = (0..n).filter(|&x| last_y[x] > last_x[x]).map(|x| last_y[x]).collect::<BTreeSet<_>>().len() as f64;
        let (env_cocked, cart_cocked, exp_local) = cartesian_cocked_stats(&last_y, &dir);

        // Coupled Order-Inversion count between adjacent active columns in yG vs yX:
        let mut adj_inv = 0usize;
        let active: Vec<usize> = (0..n).filter(|&x| last_y[x] >= 0).collect();
        for w in active.windows(2) {
            let (a, b) = (w[0], w[1]);
            let dg = last_y[a] - last_y[b];
            let dx = last_x[a] - last_x[b];
            if dg * dx < 0 { adj_inv += 1; }
        }
        let mut dir_sw = 0usize;
        let mut pd = 0i8;
        for &d in &dir { if d != 0 { if pd != 0 && pd != d { dir_sw += 1; } pd = d; } }

        let phi = [dh_g, shadow_cols, shadow_dh, env_cocked, cart_cocked, exp_local, adj_inv as f64, dir_sw as f64];
        let mut dphi = [0.0f64; NF];
        for i in 0..NF { dphi[i] = phi[i] - prev_phi[i]; }
        prev_phi = phi;
        out.push(StepRow { raw_diff: (t2a as f64) - (w2 as f64), t2a: t2a as f64, w2: w2 as f64, dphi });
    }
    out
}

fn eval_w(steps: &[StepRow], cw: f64, w: &[f64; NF]) -> f64 {
    let mut mx = f64::NEG_INFINITY;
    for s in steps {
        let mut val = s.t2a - cw * s.w2;
        for i in 0..NF { val += w[i] * s.dphi[i]; }
        if val > mx { mx = val; }
    }
    mx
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
fn seq_staircase_drop(n: usize) -> Vec<usize> { let mut v: Vec<usize> = (1..n).collect(); v.push(0); v }
fn seq_nested_staircase(n: usize) -> Vec<usize> {
    let mut out = Vec::with_capacity(n);
    let mut used = vec![false; n];
    let mut step = max(2, n / 4);
    while step >= 1 {
        let mut x = n;
        while x > 0 { x -= 1; if !used[x] && (x % step == 0) { used[x] = true; out.push(x); } }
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
        a.swap(i, ((seed >> 33) as usize) % (i + 1));
    }
    a
}
fn next_perm(a: &mut [usize]) -> bool {
    let n = a.len(); if n < 2 { return false; }
    let mut i = n - 2; while a[i] >= a[i + 1] { if i == 0 { return false; } i -= 1; }
    let mut j = n - 1; while a[j] <= a[i] { j -= 1; }
    a.swap(i, j); a[i + 1..].reverse(); true
}

fn main() {
    let fnames = ["DistHt_G", "ShadowCol", "ShadowDH", "EnvCocked", "CartCocked", "ExpLocal", "AdjInv", "DirSw"];
    println!("=============================================================================================================================");
    println!("  ROUND 8: COUPLED GREEDY-VS-INPUT SHADOW & CARTESIAN 'COCKED Z-SWITCH' POTENTIAL (`t2a(t) - cw*w2(t) + Delta_Phi <= c`)");
    println!("=============================================================================================================================");

    let test_seqs: Vec<(&str, Vec<usize>)> = vec![
        ("Stair_512", seq_staircase_drop(512)),
        ("Nested_512", seq_nested_staircase(512)),
        ("BitRev_64", seq_bit_reversal(64)),
        ("BitRev_256", seq_bit_reversal(256)),
        ("BitRev_512", seq_bit_reversal(512)),
        ("BitRev_1024", seq_bit_reversal(1024)),
        ("Rand42_512", seq_seeded_random(512, 42 + 512)),
        ("Rand99_512", seq_seeded_random(512, 99 + 512)),
    ];
    let traced: Vec<(&str, Vec<StepRow>)> = test_seqs.iter().map(|(nm, p)| (*nm, trace_coupled(p))).collect();

    println!("\n[PART 1: INDIVIDUAL COUPLED & COCKED POTENTIALS (cw = 1.0, w_i = 1.0)]");
    println!("  Potential   | Stair512 | Nest512 | BitR64 | BitR256 | BitR512 | BitR1024 | Rand42_512 | Rand99_512");
    println!("  ------------+----------+---------+--------+---------+---------+----------+------------+-----------");
    let z = [0.0; NF];
    print!("  {:11} |", "RAW (Phi=0)");
    for (_, tr) in &traced { print!(" {:+7.1} |", eval_w(tr, 1.0, &z)); }
    println!();
    for i in 0..NF {
        let mut w = [0.0; NF]; w[i] = 1.0;
        print!("  {:11} |", fnames[i]);
        for (_, tr) in &traced { print!(" {:+7.1} |", eval_w(tr, 1.0, &w)); }
        println!();
    }

    // PART 2: Minimax optimization for BOTH cw = 1.0 AND cw = 2.0 on training corpus (n <= 256), then OOS test on n = 512, 1024 + all 5,040 n=7 perms!
    let train_seqs: Vec<Vec<usize>> = vec![
        seq_staircase_drop(64), seq_staircase_drop(256),
        seq_nested_staircase(64), seq_nested_staircase(256),
        seq_bit_reversal(32), seq_bit_reversal(64), seq_bit_reversal(128), seq_bit_reversal(256),
        seq_seeded_random(64, 42 + 64), seq_seeded_random(256, 42 + 256),
        seq_seeded_random(64, 99 + 64), seq_seeded_random(256, 99 + 256),
        vec![5, 6, 3, 2, 11, 13, 7, 4, 1, 14, 10, 12, 8, 9, 15, 0],
    ];
    let mut train_steps: Vec<StepRow> = Vec::new();
    for p in &train_seqs { train_steps.extend(trace_coupled(p)); }

    let mut summary_json = Vec::new();
    for &cw in &[1.0f64, 2.0f64] {
        let mut w = [0.0; NF];
        w[4] = 1.0; // seed at CartCocked!
        let mut best_w = w;
        let mut best_v = eval_w(&train_steps, cw, &w);
        for step in 1..=8000usize {
            let mut wi = 0; let mut wv = f64::NEG_INFINITY;
            for (idx, s) in train_steps.iter().enumerate() {
                let mut v = s.t2a - cw * s.w2;
                for i in 0..NF { v += w[i] * s.dphi[i]; }
                if v > wv { wv = v; wi = idx; }
            }
            if wv < best_v { best_v = wv; best_w = w; }
            let lr = 0.35 / ((step as f64).sqrt());
            let g = &train_steps[wi].dphi;
            let n2: f64 = g.iter().map(|x| x * x).sum();
            if n2 > 1e-12 {
                for i in 0..NF { w[i] = (w[i] - lr * g[i] / n2.sqrt()).max(0.0).min(6.0); }
            }
        }
        // Check ALL 5,040 unseen n=7 permutations!
        let mut p7: Vec<usize> = (0..7).collect();
        let mut max_n7 = f64::NEG_INFINITY;
        loop {
            let tr = trace_coupled(&p7);
            max_n7 = max_n7.max(eval_w(&tr, cw, &best_w));
            if !next_perm(&mut p7) { break; }
        }
        println!("\n[PART 2: MINIMAX SYNTHESIS AT cw = {:.1} (train max = {:+.4}, unseen n=7 all 5040 max = {:+.4})]",
            cw, best_v, max_n7);
        print!("  Weights w*: ");
        for i in 0..NF { if best_w[i] > 0.01 { print!("{}={:.3}  ", fnames[i], best_w[i]); } }
        println!();
        let mut oos_vals = Vec::new();
        for (nm, tr) in &traced {
            let v = eval_w(tr, cw, &best_w);
            println!("    UNSEEN {:12}: max_row = {:+.4}  (RAW = {:+.1})", nm, v, eval_w(tr, cw, &z));
            oos_vals.push(format!("{{\"family\":\"{}\",\"amort_max\":{:.6},\"raw_max\":{:.4}}}", nm, v, eval_w(tr, cw, &z)));
        }
        summary_json.push(format!(
            "  {{\"cw\":{:.1},\"train_max\":{:.6},\"n7_max\":{:.6},\"weights\":{:?},\"oos\":[{}]}}",
            cw, best_v, max_n7, best_w, oos_vals.join(",")
        ));
    }

    // ALSO TEST PURE `CartCocked` ALONE AT cw = 1, 2, 3 AND CHECK BITREV SCALING!
    println!("\n[PART 3: PURE `CartCocked` & `CartCocked + EnvCocked` TEST ON BitReversal(64 -> 1024) + StairDrop(512)]");
    for &(label, cw, w_cc, w_ec, w_dh, w_sdh) in &[
        ("cw=1: 1.0*CartCocked",                  1.0, 1.0, 0.0, 0.0, 0.0),
        ("cw=1: 1.0*CartCocked + 1.0*EnvCocked",  1.0, 1.0, 1.0, 0.0, 0.0),
        ("cw=2: 1.0*CartCocked + 0.5*EnvCocked",  2.0, 1.0, 0.5, 0.0, 0.0),
        ("cw=2: 1.0*CartCocked + 0.5*ShadowDH",   2.0, 1.0, 0.0, 0.0, 0.5),
        ("cw=2: 0.5*CartCocked + 1.0*DistHt",     2.0, 0.5, 0.0, 1.0, 0.0),
    ] {
        let mut w = [0.0; NF];
        w[0] = w_dh; w[2] = w_sdh; w[3] = w_ec; w[4] = w_cc;
        print!("  {:38} |", label);
        for (nm, tr) in &traced { print!(" {}={:+5.1}", nm, eval_w(tr, cw, &w)); }
        println!();
    }

    let jtxt = format!("{{\n\"runs\": [\n{}\n]\n}}\n", summary_json.join(",\n"));
    let mut f = File::create("/tmp/bst_dynopt_r8_data.json").unwrap();
    f.write_all(jtxt.as_bytes()).unwrap();
    println!("\nExported Round 8 dataset to /tmp/bst_dynopt_r8_data.json");
}
