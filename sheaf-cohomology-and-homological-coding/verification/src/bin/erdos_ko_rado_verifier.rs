// Pure-Rust exact combinatorial oracle for Erdos-Ko-Rado (EKR) Intersecting Family Theorem,
// Hilton-Milner Non-Trivial Bound, and Sub-Critical (n < 2k) Pigeonhole Saturation Wall.
// Zero external crates, compiled with rustc -O.

fn main() {
    // 1. Exact Enumeration of all C(8, 3) = 56 three-element subsets of {0..7} (n=8 >= 2*k=6):
    let mut subsets3: Vec<u32> = Vec::new();
    for m in 0..256u32 {
        if m.count_ones() == 3 { subsets3.push(m); }
    }
    assert_eq!(subsets3.len(), 56);

    // Star family S_0 = {A in C([8], 3) : 0 in A}: exact size C(7, 2) = 21!
    let star: Vec<u32> = subsets3.iter().copied().filter(|&m| (m & 1) != 0).collect();
    let mut star_disjoint_pairs = 0usize;
    for i in 0..star.len() {
        for j in (i + 1)..star.len() {
            if (star[i] & star[j]) == 0 { star_disjoint_pairs += 1; }
        }
    }

    // 2. Hilton-Milner Non-Trivial Intersecting Family (no single element in all sets):
    //    Pick E = {1, 2, 3} (mask 0b1110 = 14) + all 3-sets containing 0 and intersecting E!
    //    Exact size = 1 + C(7, 2) - C(4, 2) = 1 + 21 - 6 = 16 < 21 (strictly smaller by 5!)
    let e_mask: u32 = 0b1110;
    let mut hm: Vec<u32> = vec![e_mask];
    for &m in &star {
        if (m & e_mask) != 0 { hm.push(m); }
    }
    let mut hm_disjoint_pairs = 0usize;
    for i in 0..hm.len() {
        for j in (i + 1)..hm.len() {
            if (hm[i] & hm[j]) == 0 { hm_disjoint_pairs += 1; }
        }
    }
    // Verify non-triviality: intersection of ALL sets in HM is EMPTY!
    let hm_common_all = hm.iter().fold(0xFFu32, |acc, &m| acc & m);

    // 3. Katona Cyclic-Order Verification: on Z_8, at most k=3 cyclic intervals of length 3 can mutually intersect!
    let mut cyc_intervals: Vec<u32> = Vec::new();
    for s in 0..8usize {
        let mask = (1u32 << (s % 8)) | (1u32 << ((s + 1) % 8)) | (1u32 << ((s + 2) % 8));
        cyc_intervals.push(mask);
    }
    let cyc_in_star = cyc_intervals.iter().filter(|&&m| (m & 1) != 0).count(); // exact 3 = k!

    // 4. HONEST FAILURE WALL: Sub-critical regime n = 5 < 2*k = 6 (k = 3)!
    //    By Pigeonhole (3 + 3 = 6 > 5), EVERY pair of 3-subsets of [5] intersects!
    //    Full family has size C(5, 3) = 10 > star bound C(4, 2) = 6 (exceeds EKR formula by +4!)
    let mut sub5: Vec<u32> = Vec::new();
    for m in 0..32u32 {
        if m.count_ones() == 3 { sub5.push(m); }
    }
    let mut wall_sub5_disjoint = 0usize;
    for i in 0..sub5.len() {
        for j in (i + 1)..sub5.len() {
            if (sub5[i] & sub5[j]) == 0 { wall_sub5_disjoint += 1; }
        }
    }
    let wall_sub5_star = 6usize; // C(4, 2)
    let wall_sub5_excess = sub5.len() - wall_sub5_star; // exact 10 - 6 = 4!

    println!("=== ERDOS-KO-RADO EXTREMAL INTERSECTING, HILTON-MILNER & SUB-CRITICAL WALL ORACLE ===");
    println!("EKR(n=8, k=3): total C(8,3)={}, Star |S_0|={} (disjoint_pairs={}), Katona cyclic_in_star={} (exact k=3)",
             subsets3.len(), star.len(), star_disjoint_pairs, cyc_in_star);
    println!("Hilton-Milner(n=8, k=3): |HM|={} < 21 (gap={}), disjoint_pairs={}, common_elem_mask={}",
             hm.len(), star.len() - hm.len(), hm_disjoint_pairs, hm_common_all);
    println!("wall_subcritical(n=5 < 2k=6): full |C(5,3)|={} > star C(4,2)={} (excess=+{}, disjoint_pairs={})",
             sub5.len(), wall_sub5_star, wall_sub5_excess, wall_sub5_disjoint);

    assert_eq!(star.len(), 21);
    assert_eq!(star_disjoint_pairs, 0);
    assert_eq!(cyc_in_star, 3);
    assert_eq!(hm.len(), 16);
    assert_eq!(hm_disjoint_pairs, 0);
    assert_eq!(hm_common_all, 0);
    assert_eq!(sub5.len(), 10);
    assert_eq!(wall_sub5_disjoint, 0);
    assert_eq!(wall_sub5_excess, 4);
    println!("ALL ERDOS-KO-RADO, HILTON-MILNER & SUB-CRITICAL WALL CHECKS PASSED");
}
