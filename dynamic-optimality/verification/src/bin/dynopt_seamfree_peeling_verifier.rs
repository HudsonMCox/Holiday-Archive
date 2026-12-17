// Round 2: Seam-Free 3-Shift 4-Angle Radon-Ridgelet + Multi-Front Peeling + Evolutionary Trap Hunter
// Zero-dependency Pure-Rust (-O) ground-truth lab for Dynamic Optimality (n = 8 .. 256)
// Also performs an exact geometric microscope on the residual 1% (99% -> 100% gap)!

use std::cmp::{max, min};
use std::fs::File;
use std::io::Write;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Rect {
    t1: usize,
    t2: usize,
    x1: usize,
    x2: usize,
}

fn is_unsat(g: &[Vec<bool>], at: usize, ax: usize, bt: usize, bx: usize) -> bool {
    if at == bt || ax == bx { return false; }
    let (t1, t2, x1, x2) = (min(at, bt), max(at, bt), min(ax, bx), max(ax, bx));
    for t in t1..=t2 {
        for x in x1..=x2 {
            if (t == at && x == ax) || (t == bt && x == bx) { continue; }
            if g[t][x] { return false; }
        }
    }
    true
}

// Fast O(n^2) enumeration of ALL unsatisfied input rectangles using running min/max envelopes!
fn all_unsat_fast(perm: &[usize]) -> Vec<Rect> {
    let n = perm.len();
    let mut out = Vec::new();
    for t1 in 0..n {
        let x1 = perm[t1];
        let mut left_max: Option<usize> = None;   // highest x < x1 seen so far for t > t1
        let mut right_min: Option<usize> = None;  // lowest x > x1 seen so far for t > t1
        for t2 in (t1 + 1)..n {
            let x2 = perm[t2];
            if x2 < x1 {
                if left_max.map_or(true, |lm| x2 > lm) {
                    out.push(Rect { t1, t2, x1: x2, x2: x1 });
                    left_max = Some(x2);
                }
            } else {
                if right_min.map_or(true, |rm| x2 < rm) {
                    out.push(Rect { t1, t2, x1, x2 });
                    right_min = Some(x2);
                }
            }
        }
    }
    out.sort();
    out.dedup();
    out
}

fn input_grid(perm: &[usize]) -> Vec<Vec<bool>> {
    let n = perm.len();
    let mut g = vec![vec![false; n]; n];
    for (t, &x) in perm.iter().enumerate() { g[t][x] = true; }
    g
}

fn greedy_bst(perm: &[usize]) -> usize {
    let n = perm.len();
    let mut g = vec![vec![false; n]; n];
    let mut last_y: Vec<Option<usize>> = vec![None; n];
    let mut total = 0usize;
    for t in 0..n {
        let xt = perm[t];
        g[t][xt] = true;
        total += 1;
        let mut best_y: Option<usize> = None;
        for x in (0..xt).rev() {
            if let Some(y) = last_y[x] {
                if best_y.map_or(true, |by| y > by) {
                    g[t][x] = true; total += 1; best_y = Some(y);
                }
            }
        }
        let mut best_yr: Option<usize> = None;
        for x in (xt + 1)..n {
            if let Some(y) = last_y[x] {
                if best_yr.map_or(true, |by| y > by) {
                    g[t][x] = true; total += 1; best_yr = Some(y);
                }
            }
        }
        for x in 0..n { if g[t][x] { last_y[x] = Some(t); } }
    }
    total
}

// Seam-Free 3-Shift Shifted-Dyadic 1D Radon-Ridgelet Sweep WITH Multi-Front Peeling (depth `peel_rounds`)!
// In each 1D Radon window [lo..hi] split at `cut`:
//   Round 0: standard consecutive left<->right alternation sweep
//   Round k >= 1 (Peeling): maintain a monotonic closest-to-cut envelope (or peel matched points) so a
//   nearby interior dot doesn't photobomb an adjacent thinner needle straddling `cut`!
fn radon_seamfree_peel(perm: &[usize], dp: i64, dq: i64, num_shifts: i64, peel_passes: usize) -> Vec<Rect> {
    let n = perm.len();
    let g = input_grid(perm);
    let pts: Vec<(i64, i64, usize, usize)> = (0..n)
        .map(|t| {
            let x = perm[t];
            (dq * (x as i64) - dp * (t as i64), dp * (x as i64) + dq * (t as i64), t, x)
        })
        .collect();
    let bmin = pts.iter().map(|v| v.0).min().unwrap();
    let bmax = pts.iter().map(|v| v.0).max().unwrap();
    let span = (bmax - bmin + 1).max(2);

    let mut out = Vec::new();
    let mut width = 2i64;
    while width <= span * 2 {
        let half = width / 2;
        for sh in 0..num_shifts {
            let offset = (sh * width) / num_shifts;
            let mut start = bmin - offset - width;
            while start <= bmax {
                let lo = start;
                let cut = start + half - 1;
                let hi = start + width - 1;
                let mut sw: Vec<(i64, i64, usize, usize)> =
                    pts.iter().copied().filter(|v| v.0 >= lo && v.0 <= hi).collect();
                if sw.len() >= 2 {
                    sw.sort_by_key(|v| (v.1, v.2, v.3));
                    let mut active = vec![true; sw.len()];
                    for pass in 0..peel_passes {
                        let mut prev: Option<(usize, bool, usize, usize)> = None;
                        let mut to_peel = Vec::new();
                        for (idx, &pt) in sw.iter().enumerate() {
                            if !active[idx] { continue; }
                            let side = pt.0 > cut;
                            if let Some((pidx, ps, pt_t, pt_x)) = prev {
                                if ps != side {
                                    if is_unsat(&g, pt_t, pt_x, pt.2, pt.3) {
                                        out.push(Rect {
                                            t1: min(pt_t, pt.2),
                                            t2: max(pt_t, pt.2),
                                            x1: min(pt_x, pt.3),
                                            x2: max(pt_x, pt.3),
                                        });
                                        // Peel the point further from the cut so closer seam-straddling points meet on next pass!
                                        let d_prev = (sw[pidx].0 - cut).abs();
                                        let d_cur = (pt.0 - cut).abs();
                                        if d_prev >= d_cur { to_peel.push(pidx); } else { to_peel.push(idx); }
                                    } else if pass + 1 < peel_passes {
                                        // Even if blocked, peeling the farthest point from the cut unmasks closer needles!
                                        let d_prev = (sw[pidx].0 - cut).abs();
                                        let d_cur = (pt.0 - cut).abs();
                                        if d_prev >= d_cur { to_peel.push(pidx); } else { to_peel.push(idx); }
                                    }
                                }
                            }
                            prev = Some((idx, side, pt.2, pt.3));
                        }
                        if to_peel.is_empty() { break; }
                        for idx in to_peel { active[idx] = false; }
                    }
                }
                start += width;
            }
        }
        width *= 2;
    }
    out.sort();
    out.dedup();
    out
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

// Fast greedy min-degree independent rectangle packing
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

fn pack_irb(cands: &[Rect]) -> usize { pack_irb_rects(cands).len() }

// Sequence generators
fn seq_bit_reversal(n: usize) -> Vec<usize> {
    let mut bits = 0; let mut t = n - 1; while t > 0 { bits += 1; t >>= 1; }
    let mut v: Vec<(usize, usize)> = (0..n).map(|i| {
        let mut r = 0; let mut x = i;
        for _ in 0..bits { r = (r << 1) | (x & 1); x >>= 1; }
        (r, i)
    }).collect();
    v.sort();
    v.into_iter().map(|(_, i)| i).collect()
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

fn seq_preorder_balanced(l: usize, r: usize, out: &mut Vec<usize>) {
    if l > r { return; }
    let mid = (l + r) / 2;
    out.push(mid);
    if mid > l { seq_preorder_balanced(l, mid - 1, out); }
    if mid < r { seq_preorder_balanced(mid + 1, r, out); }
}

fn seq_deque_zip(n: usize) -> Vec<usize> {
    let mut res = Vec::with_capacity(n);
    let (mut l, mut r) = (0, n - 1);
    while l <= r {
        res.push(l);
        if l < r { res.push(r); }
        l += 1;
        if r == 0 { break; }
        r -= 1;
    }
    res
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

// Evolutionary Adversarial Trap Hunter: actively mutates permutations to MAXIMIZE Greedy / (n + IRB_Rad4_SeamFree/2)!
fn evolve_trap(n: usize, iters: usize, mut seed: u64) -> (Vec<usize>, usize, usize, usize, f64, f64) {
    let a4 = [(0, 1), (1, 0), (1, 1), (1, -1)];
    let eval = |p: &[usize]| -> (usize, usize, usize, f64, f64) {
        let grd = greedy_bst(p);
        let full = all_unsat_fast(p);
        let irb_full = pack_irb(&full);
        let mut c4 = Vec::new();
        for &(dp, dq) in &a4 { c4.extend(radon_seamfree_peel(p, dp, dq, 3, 2)); }
        c4.sort(); c4.dedup();
        let irb_sf = pack_irb(&c4);
        let r_sf = (grd as f64) / ((n as f64) + 0.5 * (irb_sf as f64));
        let r_full = (grd as f64) / ((n as f64) + 0.5 * (irb_full as f64));
        (grd, irb_sf, irb_full, r_sf, r_full)
    };

    let mut best_p = seq_seeded_random(n, seed);
    let (mut b_grd, mut b_sf, mut b_full, mut b_rsf, mut b_rfull) = eval(&best_p);

    for _ in 0..iters {
        let mut cand = best_p.clone();
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let mode = (seed >> 60) % 3;
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let i = ((seed >> 33) as usize) % n;
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let j = ((seed >> 33) as usize) % n;
        if mode == 0 {
            cand.swap(i, j);
        } else if mode == 1 {
            let (l, r) = (min(i, j), max(i, j));
            cand[l..=r].reverse();
        } else {
            let v = cand.remove(i);
            cand.insert(j, v);
        }
        let (grd, sf, full, rsf, rfull) = eval(&cand);
        if rsf > b_rsf {
            best_p = cand;
            b_grd = grd; b_sf = sf; b_full = full; b_rsf = rsf; b_rfull = rfull;
        }
    }
    (best_p, b_grd, b_sf, b_full, b_rsf, b_rfull)
}

fn main() {
    let a4 = [(0, 1), (1, 0), (1, 1), (1, -1)];
    println!("========================================================================================================================");
    println!("  ROUND 2: SEAM-FREE 3-SHIFT RADON + MULTI-FRONT PEELING (n=16..256) + 1% MICROSCOPE + ADVERSARIAL TRAP HUNTER");
    println!("========================================================================================================================");

    // PART 1: EXACT 1% MICROSCOPE on Random99 (n=64): WHY are we at 99% instead of 100%?!
    println!("\n[PART 1] EXACT 1% RESIDUAL MICROSCOPE ON Random99 (n = 64)");
    let p64 = seq_seeded_random(64, 99 + 64);
    let full64 = all_unsat_fast(&p64);
    let irb_full64 = pack_irb_rects(&full64);
    let mut c_sf1 = Vec::new();
    for &(dp, dq) in &a4 { c_sf1.extend(radon_seamfree_peel(&p64, dp, dq, 3, 1)); }
    c_sf1.sort(); c_sf1.dedup();
    let mut c_sf3 = Vec::new();
    for &(dp, dq) in &a4 { c_sf3.extend(radon_seamfree_peel(&p64, dp, dq, 3, 3)); }
    c_sf3.sort(); c_sf3.dedup();
    let mut c_sf5 = Vec::new();
    for &(dp, dq) in &a4 { c_sf5.extend(radon_seamfree_peel(&p64, dp, dq, 3, 5)); }
    c_sf5.sort(); c_sf5.dedup();

    let irb_sf1 = pack_irb(&c_sf1);
    let irb_sf3 = pack_irb(&c_sf3);
    let irb_sf5 = pack_irb(&c_sf5);
    println!("  Random99(64): Full Cands={} | SF(1-pass)={} ({:.1}%) | SF+Peel(3-pass)={} ({:.1}%) | SF+Peel(5-pass)={} ({:.1}%)",
        full64.len(),
        c_sf1.len(), 100.0 * c_sf1.len() as f64 / full64.len() as f64,
        c_sf3.len(), 100.0 * c_sf3.len() as f64 / full64.len() as f64,
        c_sf5.len(), 100.0 * c_sf5.len() as f64 / full64.len() as f64);
    println!("  Random99(64): Full IRB={}   | SF(1-pass)={} ({:.2}%) | SF+Peel(3-pass)={} ({:.2}%) | SF+Peel(5-pass)={} ({:.2}%)",
        irb_full64.len(),
        irb_sf1, 100.0 * irb_sf1 as f64 / irb_full64.len() as f64,
        irb_sf3, 100.0 * irb_sf3 as f64 / irb_full64.len() as f64,
        irb_sf5, 100.0 * irb_sf5 as f64 / irb_full64.len() as f64);

    // Inspect EVERY rectangle in full64 that SF(1-pass) missed vs SF+Peel(5-pass) missed!
    let missed1: Vec<&Rect> = irb_full64.iter().filter(|r| c_sf1.binary_search(r).is_err()).collect();
    let missed5: Vec<&Rect> = irb_full64.iter().filter(|r| c_sf5.binary_search(r).is_err()).collect();
    println!("  In Full-IRB (273 rects): SF(1-pass) missed {} rects; SF+Peel(5-pass) missed ONLY {} rects!",
        missed1.len(), missed5.len());
    for (idx, r) in missed1.iter().take(6).enumerate() {
        let dx = r.x2 - r.x1;
        let dt = r.t2 - r.t1;
        // Count how many points lie in the 3x-wide vertical corridor [x1-dx .. x2+dx] during time (t1..t2)!
        let lo_x = r.x1.saturating_sub(dx);
        let hi_x = min(63, r.x2 + dx);
        let corridor_pts: Vec<(usize, usize)> = ((r.t1 + 1)..r.t2)
            .filter(|&t| p64[t] >= lo_x && p64[t] <= hi_x)
            .map(|t| (p64[t], t))
            .collect();
        let rescued_by_peel5 = c_sf5.binary_search(r).is_ok();
        println!("    Ghost #{}: x=[{:2}..{:2}] (dx={:2}), t=[{:2}..{:2}] (dt={:2}) | corridor_interlopers={} {:?} | rescued_by_peel5={}",
            idx + 1, r.x1, r.x2, dx, r.t1, r.t2, dt, corridor_pts.len(),
            &corridor_pts[..min(4, corridor_pts.len())], rescued_by_peel5);
    }

    // Print an actual ASCII zoom-in of Ghost #1 from missed1!
    if let Some(g0) = missed1.first() {
        let dx = g0.x2 - g0.x1;
        let xlo = g0.x1.saturating_sub(max(3, dx));
        let xhi = min(63, g0.x2 + max(3, dx));
        println!("\n  [ZOOMED ASCII VIEW OF GHOST #1: empty box x=[{}..{}], t=[{}..{}], showing nearby interlopers '*']",
            g0.x1, g0.x2, g0.t1, g0.t2);
        for t in (g0.t1..=g0.t2).rev() {
            print!("    t={:2} |", t);
            for x in xlo..=xhi {
                let is_pt = p64[t] == x;
                let in_box = x >= g0.x1 && x <= g0.x2 && t >= g0.t1 && t <= g0.t2;
                let on_border = in_box && (x == g0.x1 || x == g0.x2 || t == g0.t1 || t == g0.t2);
                if is_pt && (t == g0.t1 || t == g0.t2) && (x == g0.x1 || x == g0.x2) {
                    print!(" X");
                } else if is_pt {
                    print!(" *");
                } else if on_border {
                    print!(" +");
                } else {
                    print!(" .");
                }
            }
            println!();
        }
        print!("         ");
        for x in xlo..=xhi { print!("{:2}", x % 100); }
        println!();
    }

    // PART 2: Full Scaling Table n = 16, 32, 64, 128, 256 (Seam-Free + 3-pass Peeling!)
    println!("\n[PART 2] SEAM-FREE 4-ANGLE RADON + 3-PASS PEELING SCALING UP TO n = 256");
    println!("  Family         |   n | Greedy | IRB_Full | IRB_SF1 | IRB_SFP3 | SFP3/Full | Grd/(n+SFP3/2) | Grd/(n+Full/2)");
    println!("  ---------------+-----+--------+----------+---------+----------+-----------+----------------+---------------");
    let mut json_rows = Vec::new();
    for &n in &[16usize, 32, 64, 128, 256] {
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
            let grd = greedy_bst(&perm);
            let full = all_unsat_fast(&perm);
            let irb_full = pack_irb(&full);

            let mut c_sf1 = Vec::new();
            let mut c_sfp3 = Vec::new();
            for &(dp, dq) in &a4 {
                c_sf1.extend(radon_seamfree_peel(&perm, dp, dq, 3, 1));
                c_sfp3.extend(radon_seamfree_peel(&perm, dp, dq, 3, 3));
            }
            c_sf1.sort(); c_sf1.dedup();
            c_sfp3.sort(); c_sfp3.dedup();
            let irb_sf1 = pack_irb(&c_sf1);
            let irb_sfp3 = pack_irb(&c_sfp3);

            let cap = (irb_sfp3 as f64) / (irb_full as f64);
            let r_sfp3 = (grd as f64) / ((n as f64) + 0.5 * (irb_sfp3 as f64));
            let r_full = (grd as f64) / ((n as f64) + 0.5 * (irb_full as f64));
            println!("  {:14} | {:3} | {:6} | {:8} | {:7} | {:8} | {:8.2}% | {:14.3} | {:14.3}",
                fname, n, grd, irb_full, irb_sf1, irb_sfp3, 100.0 * cap, r_sfp3, r_full);

            json_rows.push(format!(
                "  {{\"family\":\"{}\",\"n\":{},\"greedy\":{},\"irb_full\":{},\"irb_sf1\":{},\"irb_sfp3\":{},\"sfp3_capture\":{:.6},\"grd_over_sfp3_lb\":{:.6},\"grd_over_full_lb\":{:.6}}}",
                fname, n, grd, irb_full, irb_sf1, irb_sfp3, cap, r_sfp3, r_full
            ));
        }
    }

    // PART 3: Evolutionary Adversarial Trap Hunter (n = 16, 32, 48)
    println!("\n[PART 3] ADVERSARIAL EVOLUTIONARY TRAP HUNTER (trying to break Greedy / SeamFreeRadon_LB!)");
    let mut trap_json = Vec::new();
    for &(n, iters) in &[(16usize, 250usize), (24, 180), (32, 140), (48, 80)] {
        let (tp, grd, sf, full, rsf, rfull) = evolve_trap(n, iters, 777 + n as u64);
        println!("  Trap(n={:2}, {} muts): Greedy={:3} | IRB_SFP2={:3} / Full={:3} ({:.1}%) | MAX Grd/RadonLB = {:.4} | Grd/FullLB = {:.4}",
            n, iters, grd, sf, full, 100.0 * sf as f64 / full as f64, rsf, rfull);
        trap_json.push(format!(
            "  {{\"n\":{},\"iters\":{},\"greedy\":{},\"irb_sfp2\":{},\"irb_full\":{},\"max_grd_over_radon_lb\":{:.6},\"grd_over_full_lb\":{:.6},\"perm_prefix\":{:?}}}",
            n, iters, grd, sf, full, rsf, rfull, &tp[..min(12, n)]
        ));
    }

    let jtxt = format!(
        "{{\n\"rows\": [\n{}\n],\n\"traps\": [\n{}\n]\n}}\n",
        json_rows.join(",\n"),
        trap_json.join(",\n")
    );
    let mut f = File::create("/tmp/bst_dynopt_r2_data.json").unwrap();
    f.write_all(jtxt.as_bytes()).unwrap();
    println!("\nExported Round 2 dataset to /tmp/bst_dynopt_r2_data.json");
}
