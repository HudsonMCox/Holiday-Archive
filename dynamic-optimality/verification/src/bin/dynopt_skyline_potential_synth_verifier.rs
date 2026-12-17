// Round 7: Automated 1D Skyline & Cartesian-Tree Potential Synthesizer for `t2a(t) - w2(t) + Delta_Phi(t) <= c`!
// Zero-dependency Pure-Rust (-O) ground-truth lab:
//   Computes 8 exact non-negative 1D skyline potentials with Phi(0) = 0, Phi(t) >= 0:
//     f0: DistinctHeights(t)        (distinct active y-values in 1D skyline)
//     f1: DirSw(t)                  (-1 <-> +1 direction transitions in 1D skyline)
//     f2: LoadedCols(t)             (# columns with dir != 0)
//     f3: SkylinePeaks(t)           (# local maxima of last_y)
//     f4: CartesianLogPot(t)        (Sleator-Tarjan sum log2(subtree_size(x)) on max-Cartesian tree of last_y!)
//     f5: CartesianZigZags(t)       (# left-right zig-zag edges in Cartesian tree of last_y!)
//     f6: LoadedGapLogSum(t)        (sum log2(1 + horizontal gap to parent) over loaded cols)
//     f7: PlateauJumps(t)           (# adjacent pairs last_y[x] != last_y[x+1])
//   Tests EVERY single potential individually AND runs a minimax Chebyshev subgradient solver to find the
//   optimal non-negative combination w >= 0 minimizing max_t (t2a(t) - w2(t) + Delta_Phi_w(t)) across
//   StaircaseDrop(256), BitReversal(512), Random(512), NestedStair(256), & all 5,040 perms of n=7!

use std::cmp::{max, min};
use std::collections::BTreeSet;
use std::fs::File;
use std::io::Write;

const NF: usize = 8;

// Build max-Cartesian tree of active columns (last_y >= 0) in O(n) via monotonic stack!
// Returns (sum log2(subtree_size), zig_zag_count)
fn cartesian_tree_stats(last_y: &[i64]) -> (f64, f64) {
    let active: Vec<i64> = last_y.iter().copied().filter(|&v| v >= 0).collect();
    let m = active.len();
    if m == 0 { return (0.0, 0.0); }
    let mut left = vec![None::<usize>; m];
    let mut right = vec![None::<usize>; m];
    let mut parent = vec![None::<usize>; m];
    let mut stack: Vec<usize> = Vec::with_capacity(m);

    for i in 0..m {
        let mut last_pop: Option<usize> = None;
        while let Some(&top) = stack.last() {
            // Tie-break stably by index so tree is strictly unique
            if active[top] < active[i] {
                last_pop = stack.pop();
            } else {
                break;
            }
        }
        if let Some(lp) = last_pop {
            left[i] = Some(lp);
            parent[lp] = Some(i);
        }
        if let Some(&top) = stack.last() {
            right[top] = Some(i);
            parent[i] = Some(top);
        }
        stack.push(i);
    }

    // Compute subtree sizes bottom-up via iterative postorder
    let root = stack[0];
    let mut order = Vec::with_capacity(m);
    let mut st = vec![root];
    while let Some(u) = st.pop() {
        order.push(u);
        if let Some(l) = left[u] { st.push(l); }
        if let Some(r) = right[u] { st.push(r); }
    }
    let mut sz = vec![1usize; m];
    for &u in order.iter().rev() {
        if let Some(l) = left[u] { sz[u] += sz[l]; }
        if let Some(r) = right[u] { sz[u] += sz[r]; }
    }
    let log_pot: f64 = sz.iter().map(|&s| (s as f64).log2()).sum();

    let mut zigzags = 0usize;
    for u in 0..m {
        if let Some(p) = parent[u] {
            if let Some(g) = parent[p] {
                let u_is_left = left[p] == Some(u);
                let p_is_left = left[g] == Some(p);
                if u_is_left != p_is_left { zigzags += 1; }
            }
        }
    }
    (log_pot, zigzags as f64)
}

struct StepRow {
    raw_diff: f64, // t2a(t) - w2(t)
    dphi: [f64; NF],
}

fn trace_potentials(perm: &[usize]) -> Vec<StepRow> {
    let n = perm.len();
    let mut g = vec![vec![false; n]; n];
    let mut last_y: Vec<i64> = vec![-1; n];
    let mut dir = vec![0i8; n];
    let mut gap = vec![0usize; n];
    let mut prev_phi = [0.0f64; NF];
    let mut out = Vec::with_capacity(n);

    for t in 0..n {
        let xt = perm[t];
        g[t][xt] = true;
        dir[xt] = 0;
        gap[xt] = 0;
        let mut t2a = 0usize;

        let mut by = -1i64;
        for x in (0..xt).rev() {
            let y = last_y[x];
            if y > by {
                g[t][x] = true; by = y;
                let px = perm[y as usize];
                if px != x && px < x { t2a += 1; }
                dir[x] = 1;
                gap[x] = xt - x;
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
                gap[x] = x - xt;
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

        // Compute all 8 non-negative 1D skyline potentials (each == 0 at t=-1!)
        let dh_set: BTreeSet<i64> = last_y.iter().copied().filter(|&v| v >= 0).collect();
        let f0 = dh_set.len() as f64;

        let mut f1 = 0.0;
        let mut prev_d = 0i8;
        for &d in &dir {
            if d != 0 {
                if prev_d != 0 && prev_d != d { f1 += 1.0; }
                prev_d = d;
            }
        }
        let f2 = dir.iter().filter(|&&d| d != 0).count() as f64;

        let mut f3 = 0.0;
        for x in 0..n {
            if last_y[x] >= 0 {
                let lok = x == 0 || last_y[x] >= last_y[x - 1];
                let rok = x + 1 == n || last_y[x] > last_y[x + 1];
                if lok && rok { f3 += 1.0; }
            }
        }
        let (f4, f5) = cartesian_tree_stats(&last_y);
        let f6: f64 = (0..n).filter(|&x| dir[x] != 0).map(|x| ((1 + gap[x]) as f64).log2()).sum();
        let mut f7 = 0.0;
        for x in 0..(n - 1) {
            if last_y[x] >= 0 && last_y[x + 1] >= 0 && last_y[x] != last_y[x + 1] { f7 += 1.0; }
        }

        let phi = [f0, f1, f2, f3, f4, f5, f6, f7];
        let mut dphi = [0.0f64; NF];
        for i in 0..NF { dphi[i] = phi[i] - prev_phi[i]; }
        prev_phi = phi;
        out.push(StepRow { raw_diff: (t2a as f64) - (w2 as f64), dphi });
    }
    out
}

fn eval_weights(steps: &[StepRow], w: &[f64; NF]) -> f64 {
    let mut mx = f64::NEG_INFINITY;
    for s in steps {
        let mut val = s.raw_diff;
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

fn seq_staircase_drop(n: usize) -> Vec<usize> {
    let mut v: Vec<usize> = (1..n).collect();
    v.push(0);
    v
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

fn main() {
    let fnames = ["DistHt", "DirSw", "Loaded", "Peaks", "CartLog", "CartZZ", "GapLog", "PlatJmp"];
    println!("===========================================================================================================================");
    println!("  ROUND 7: AUTOMATED 1D SKYLINE & CARTESIAN-TREE POTENTIAL SYNTHESIZER (`t2a(t) - w2(t) + Delta_Phi(t) <= c`)");
    println!("===========================================================================================================================");

    // Build comprehensive training corpus of rows across diverse scales & hostile families (up to n=256)
    let corpus_seqs: Vec<(String, Vec<usize>)> = vec![
        ("StairDrop_64".into(), seq_staircase_drop(64)),
        ("StairDrop_256".into(), seq_staircase_drop(256)),
        ("BitRev_32".into(), seq_bit_reversal(32)),
        ("BitRev_64".into(), seq_bit_reversal(64)),
        ("BitRev_128".into(), seq_bit_reversal(128)),
        ("BitRev_256".into(), seq_bit_reversal(256)),
        ("Nested_64".into(), seq_nested_staircase(64)),
        ("Nested_256".into(), seq_nested_staircase(256)),
        ("Rand42_64".into(), seq_seeded_random(64, 42 + 64)),
        ("Rand42_256".into(), seq_seeded_random(256, 42 + 256)),
        ("Rand99_64".into(), seq_seeded_random(64, 99 + 64)),
        ("Rand99_256".into(), seq_seeded_random(256, 99 + 256)),
        ("WorstTrap_16".into(), vec![5, 6, 3, 2, 11, 13, 7, 4, 1, 14, 10, 12, 8, 9, 15, 0]),
    ];

    let mut all_steps: Vec<StepRow> = Vec::new();
    let mut per_seq_steps: Vec<(String, Vec<StepRow>)> = Vec::new();
    for (name, p) in &corpus_seqs {
        let tr = trace_potentials(p);
        all_steps.extend(tr.iter().map(|s| StepRow { raw_diff: s.raw_diff, dphi: s.dphi }));
        per_seq_steps.push((name.clone(), tr));
    }

    // PART 1: Evaluate EVERY single 1D potential alone (w_i = 1.0, others = 0)
    println!("\n[PART 1: INDIVIDUAL 1D SKYLINE POTENTIALS (Phi = 1.0 * f_i)]");
    println!("  Potential   | Stair256 | BitRev64 | BitRev256 | Rand42_256 | Rand99_256 | Nested256 | GlobalMax");
    println!("  ------------+----------+----------+-----------+------------+------------+-----------+----------");
    let raw_w = [0.0; NF];
    print!("  {:11} |", "RAW (Phi=0)");
    for &idx in &[1usize, 3, 5, 9, 11, 7] {
        print!(" {:+8.2} |", eval_weights(&per_seq_steps[idx].1, &raw_w));
    }
    println!(" {:+8.2}", eval_weights(&all_steps, &raw_w));

    for i in 0..NF {
        let mut w = [0.0; NF];
        w[i] = 1.0;
        print!("  {:11} |", fnames[i]);
        for &idx in &[1usize, 3, 5, 9, 11, 7] {
            print!(" {:+8.2} |", eval_weights(&per_seq_steps[idx].1, &w));
        }
        println!(" {:+8.2}", eval_weights(&all_steps, &w));
    }

    // PART 2: Minimax Projected Subgradient Optimization over w >= 0 (Phi_w(t) >= 0, Phi_w(0) = 0 GUARANTEED!)
    // Minimizes C(w) = max_{step in all_steps} (raw_diff + w . dphi) over w >= 0!
    println!("\n[PART 2: MINIMAX POTENTIAL SYNTHESIS OVER ALL NON-NEGATIVE COMBINATIONS w >= 0]");
    let mut w_opt = [0.0f64; NF];
    w_opt[4] = 1.0; // seed at CartesianLogPot (Sleator-Tarjan!)
    let mut best_w = w_opt;
    let mut best_val = eval_weights(&all_steps, &w_opt);

    for step in 1..=6000usize {
        // Find worst step
        let mut worst_idx = 0;
        let mut worst_v = f64::NEG_INFINITY;
        for (idx, s) in all_steps.iter().enumerate() {
            let mut v = s.raw_diff;
            for i in 0..NF { v += w_opt[i] * s.dphi[i]; }
            if v > worst_v { worst_v = v; worst_idx = idx; }
        }
        if worst_v < best_val {
            best_val = worst_v;
            best_w = w_opt;
        }
        let lr = 0.4 / ((step as f64).sqrt());
        let g = &all_steps[worst_idx].dphi;
        let norm2: f64 = g.iter().map(|x| x * x).sum();
        if norm2 > 1e-12 {
            for i in 0..NF {
                w_opt[i] = (w_opt[i] - lr * g[i] / norm2.sqrt()).max(0.0).min(8.0);
            }
        }
    }

    println!("  OPTIMAL SYNTHESIZED NON-NEGATIVE WEIGHTS w* (Phi*(0)=0, Phi*(t)>=0 ALWAYS!):");
    for i in 0..NF {
        if best_w[i] > 0.01 {
            println!("    {:10} : {:.4}", fnames[i], best_w[i]);
        }
    }
    println!("  GLOBAL WORST SINGLE-ROW AMORTIZED COST ACROSS ENTIRE CORPUS (up to n=256): {:+.4} (vs RAW +254.00!)", best_val);

    // PART 3: OUT-OF-SAMPLE GENERALIZATION TEST on UNSEEN n = 512, n = 1024, AND ALL 5,040 PERMS OF n = 7!
    println!("\n[PART 3: STRICT OUT-OF-SAMPLE VERIFICATION OF SYNTHESIZED POTENTIAL Phi*]");
    // Also test a CLEAN rationalized version of w*!
    let mut w_clean = [0.0f64; NF];
    for i in 0..NF { w_clean[i] = (best_w[i] * 4.0).round() / 4.0; }
    println!("  Clean quarter-integer weights w_clean: {:?}", w_clean);

    let mut p7: Vec<usize> = (0..7).collect();
    let mut max_n7_opt = f64::NEG_INFINITY;
    let mut max_n7_cln = f64::NEG_INFINITY;
    let mut max_n7_cart = f64::NEG_INFINITY;
    let w_cart = [0.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0];
    loop {
        let tr = trace_potentials(&p7);
        max_n7_opt = max_n7_opt.max(eval_weights(&tr, &best_w));
        max_n7_cln = max_n7_cln.max(eval_weights(&tr, &w_clean));
        max_n7_cart = max_n7_cart.max(eval_weights(&tr, &w_cart));
        if !next_perm(&mut p7) { break; }
    }
    println!("  UNSEEN EXHAUSTIVE n = 7 (ALL 5,040 perms): max_row(Phi*) = {:+.4} | max_row(Phi_clean) = {:+.4} | max_row(CartLog) = {:+.4}",
        max_n7_opt, max_n7_cln, max_n7_cart);

    let mut oos_json = Vec::new();
    for (name, p) in [
        ("StairDrop_512", seq_staircase_drop(512)),
        ("BitRev_512", seq_bit_reversal(512)),
        ("BitRev_1024", seq_bit_reversal(1024)),
        ("Rand42_512", seq_seeded_random(512, 42 + 512)),
        ("Rand99_512", seq_seeded_random(512, 99 + 512)),
        ("Rand777_512", seq_seeded_random(512, 777 + 512)),
        ("Nested_512", seq_nested_staircase(512)),
    ] {
        let tr = trace_potentials(&p);
        let raw = eval_weights(&tr, &raw_w);
        let v_opt = eval_weights(&tr, &best_w);
        let v_cln = eval_weights(&tr, &w_clean);
        let v_crt = eval_weights(&tr, &w_cart);
        println!("  UNSEEN {:14} (n={:4}): RAW={:+6.1} | Phi*={:+6.3} | Phi_clean={:+6.3} | CartLog={:+6.3}",
            name, p.len(), raw, v_opt, v_cln, v_crt);
        oos_json.push(format!(
            "  {{\"family\":\"{}\",\"n\":{},\"raw_max\":{:.4},\"phi_star_max\":{:.6},\"phi_clean_max\":{:.6},\"cartlog_max\":{:.6}}}",
            name, p.len(), raw, v_opt, v_cln, v_crt
        ));
    }

    let jtxt = format!(
        "{{\n\"weights_opt\": {:?},\n\"weights_clean\": {:?},\n\"train_global_max\": {:.6},\n\"n7_all5040_phi_star_max\": {:.6},\n\"n7_all5040_phi_clean_max\": {:.6},\n\"n7_all5040_cartlog_max\": {:.6},\n\"oos_rows\": [\n{}\n]\n}}\n",
        best_w, w_clean, best_val, max_n7_opt, max_n7_cln, max_n7_cart, oos_json.join(",\n")
    );
    let mut f = File::create("/tmp/bst_dynopt_r7_data.json").unwrap();
    f.write_all(jtxt.as_bytes()).unwrap();
    println!("\nExported Round 7 dataset to /tmp/bst_dynopt_r7_data.json");
}
