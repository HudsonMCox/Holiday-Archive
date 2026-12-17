fn lis_lds(seq: &[usize]) -> (usize, usize) {
    let n = seq.len();
    let mut inc = vec![1usize; n];
    let mut dec = vec![1usize; n];
    for i in 0..n {
        for j in 0..i {
            if seq[j] < seq[i] && inc[j] + 1 > inc[i] { inc[i] = inc[j] + 1; }
            if seq[j] > seq[i] && dec[j] + 1 > dec[i] { dec[i] = dec[j] + 1; }
        }
    }
    (*inc.iter().max().unwrap(), *dec.iter().max().unwrap())
}

fn next_perm(a: &mut [usize]) -> bool {
    let n = a.len();
    if n < 2 { return false; }
    let mut i = n - 2;
    while a[i] >= a[i + 1] {
        if i == 0 { return false; }
        i -= 1;
    }
    let mut j = n - 1;
    while a[j] <= a[i] { j -= 1; }
    a.swap(i, j);
    a[(i + 1)..].reverse();
    true
}

fn main() {
    // 1. Exhaustive audit of ALL 5! = 120 permutations of length 5 = 2*2 + 1:
    // Erdos-Szekeres guarantees max(LIS, LDS) >= 3 for EVERY permutation!
    let mut p5 = vec![0usize, 1, 2, 3, 4];
    let mut total5 = 0usize;
    let mut viol5 = 0usize;
    loop {
        total5 += 1;
        let (li, ld) = lis_lds(&p5);
        if li.max(ld) < 3 { viol5 += 1; }
        if !next_perm(&mut p5) { break; }
    }

    // 2. 200 pseudorandom permutations of length 10 = 3*3 + 1:
    // Erdos-Szekeres guarantees max(LIS, LDS) >= 4!
    let mut state: u64 = 0xCAFE_BABE_1357_2468;
    let mut viol10 = 0usize;
    for _ in 0..200 {
        let mut p10: Vec<usize> = (0..10).collect();
        for i in (1..10).rev() {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let j = ((state >> 32) as usize) % (i + 1);
            p10.swap(i, j);
        }
        let (li, ld) = lis_lds(&p10);
        if li.max(ld) < 4 { viol10 += 1; }
    }

    // 3. Exact Robinson-Schensted Young-tableau identity for n = 5: sum (f^lambda)^2 = 5! = 120
    let f_dims = [1usize, 4, 5, 6, 5, 4, 1];
    let rsk_sum: usize = f_dims.iter().map(|&d| d * d).sum();

    // 4. Honest Failure Wall (Sharpness at n = r * s = 9):
    // Canonical block-reversed sequence [3,2,1, 6,5,4, 9,8,7] of length 9 achieves LIS = 3 AND LDS = 3 (< 4)!
    let wall_seq = [3usize, 2, 1, 6, 5, 4, 9, 8, 7];
    let (wall_lis, wall_lds) = lis_lds(&wall_seq);

    println!(
        "ERDOS_SZEKERES_ORACLE: total5={} viol5={} viol10={} rsk_sum={} wall_len={} wall_lis={} wall_lds={}",
        total5, viol5, viol10, rsk_sum, wall_seq.len(), wall_lis, wall_lds
    );

    assert_eq!(total5, 120);
    assert_eq!(viol5, 0);
    assert_eq!(viol10, 0);
    assert_eq!(rsk_sum, 120);
    assert_eq!(wall_seq.len(), 9);
    assert_eq!(wall_lis, 3);
    assert_eq!(wall_lds, 3);
    println!("ERDOS_SZEKERES_MONOTONE_ORACLE_PASS");
}
