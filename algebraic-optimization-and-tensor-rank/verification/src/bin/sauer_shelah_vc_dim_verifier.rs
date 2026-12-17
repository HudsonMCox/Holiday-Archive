fn binom(n: usize, k: usize) -> usize {
    if k > n { return 0; }
    let mut r = 1usize;
    for i in 0..k {
        r = r * (n - i) / (i + 1);
    }
    r
}

fn sauer_sum(n: usize, d: usize) -> usize {
    (0..=d).map(|k| binom(n, k)).sum()
}

fn main() {
    // 1. Exact Sauer-Shelah bound for n = 10, d = 3:
    // F = {A subseteq [10] : |A| <= 3} has size sum_{k=0}^3 C(10, k) = 1 + 10 + 45 + 120 = 176.
    let n = 10usize;
    let d = 3usize;
    let mut fam: Vec<usize> = Vec::new();
    for mask in 0..(1usize << n) {
        if (mask.count_ones() as usize) <= d {
            fam.push(mask);
        }
    }
    let bound_10_3 = sauer_sum(n, d); // 176

    // Exhaustive check across ALL C(10, 4) = 210 subsets of size 4: NONE is shattered!
    let mut four_sets = 0usize;
    let mut shattered_4 = 0usize;
    for s in 0..(1usize << n) {
        if s.count_ones() != 4 { continue; }
        four_sets += 1;
        let mut traces = [false; 1024];
        let mut distinct = 0usize;
        for &a in &fam {
            let tr = a & s;
            if !traces[tr] {
                traces[tr] = true;
                distinct += 1;
            }
        }
        if distinct == 16 { shattered_4 += 1; }
    }

    // Sharpness check: adding just ONE 4-set (mask = 0b1111 = 15, size 177) immediately shatters it!
    fam.push(0b1111usize);
    let mut traces_sharp = [false; 1024];
    let mut distinct_sharp = 0usize;
    for &a in &fam {
        let tr = a & 0b1111usize;
        if !traces_sharp[tr] {
            traces_sharp[tr] = true;
            distinct_sharp += 1;
        }
    }

    // 2. 1D intervals on n = 10 ordered points (VC-dim = 2): exact count = C(10,2) + 10 + 1 = 56 == sauer_sum(10, 2)!
    let mut intervals = vec![0usize]; // empty set
    for l in 0..n {
        for r in l..n {
            let mut m = 0usize;
            for x in l..=r { m |= 1usize << x; }
            intervals.push(m);
        }
    }
    let interval_bound = sauer_sum(n, 2); // 56

    // 3. Honest Failure Wall (Unbounded VC-dim Exponential Overfitting Wall at n = 20):
    // Full power set 2^{[20]} has 2^20 = 1,048,576 hypotheses vs d = 3 polynomial cap 1,351 (776.15x blowup!)
    let wall_pow20 = 1usize << 20;
    let poly_20_3 = sauer_sum(20, 3); // 1 + 20 + 190 + 1140 = 1351
    let wall_blowup = (wall_pow20 as f64) / (poly_20_3 as f64);

    println!(
        "SAUER_SHELAH_ORACLE: bound10_3={} fam10_3={} four_sets={} shat4={} sharp_177_traces={} intervals={} bound10_2={} wall_pow20={} poly20_3={} wall_blowup={:.2}x",
        bound_10_3, fam.len() - 1, four_sets, shattered_4, distinct_sharp, intervals.len(), interval_bound, wall_pow20, poly_20_3, wall_blowup
    );

    assert_eq!(bound_10_3, 176);
    assert_eq!(fam.len() - 1, 176);
    assert_eq!(four_sets, 210);
    assert_eq!(shattered_4, 0);
    assert_eq!(distinct_sharp, 16);
    assert_eq!(intervals.len(), 56);
    assert_eq!(interval_bound, 56);
    assert_eq!(wall_pow20, 1048576);
    assert_eq!(poly_20_3, 1351);
    assert!(wall_blowup > 776.0);
    println!("SAUER_SHELAH_VC_DIM_ORACLE_PASS");
}
