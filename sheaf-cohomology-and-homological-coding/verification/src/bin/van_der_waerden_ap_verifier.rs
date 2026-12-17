// Van der Waerden's Theorem on Monochromatic Arithmetic Progressions Oracle
// Exact exhaustive certification of W(2, 3) = 9 (zero AP-free 2-colorings of {1..9}),
// exact sharp boundary W(2, 3) - 1 = 8 (exactly 6 AP-free 2-colorings of {1..8}),
// Roth-type 3-AP density benchmark on {1..9}, and honest sub-critical n = 8 wall.

fn has_mono_3ap(mask: u32, n: usize) -> bool {
    for a in 0..n {
        let ca = (mask >> a) & 1;
        let mut d = 1usize;
        while a + 2 * d < n {
            let cb = (mask >> (a + d)) & 1;
            let cc = (mask >> (a + 2 * d)) & 1;
            if ca == cb && cb == cc {
                return true;
            }
            d += 1;
        }
    }
    false
}

fn has_mono_4ap_2color(mask: u32, n: usize) -> bool {
    for a in 0..n {
        let ca = (mask >> a) & 1;
        let mut d = 1usize;
        while a + 3 * d < n {
            if ((mask >> (a + d)) & 1) == ca
                && ((mask >> (a + 2 * d)) & 1) == ca
                && ((mask >> (a + 3 * d)) & 1) == ca
            {
                return true;
            }
            d += 1;
        }
    }
    false
}

fn count_mono_3aps(mask: u32, n: usize) -> usize {
    let mut cnt = 0usize;
    for a in 0..n {
        let ca = (mask >> a) & 1;
        let mut d = 1usize;
        while a + 2 * d < n {
            if ((mask >> (a + d)) & 1) == ca && ((mask >> (a + 2 * d)) & 1) == ca {
                cnt += 1;
            }
            d += 1;
        }
    }
    cnt
}

fn main() {
    // 1. Exhaustive verification of W(2, 3) = 9 across all 2^9 = 512 2-colorings
    let n9 = 9usize;
    let total9 = 1u32 << n9;
    let mut free9 = 0usize;
    let mut min_aps9 = usize::MAX;
    let mut sum_aps9 = 0usize;
    for mask in 0..total9 {
        let c = count_mono_3aps(mask, n9);
        if c == 0 {
            free9 += 1;
        }
        if c < min_aps9 {
            min_aps9 = c;
        }
        sum_aps9 += c;
    }
    // Expected average monochromatic 3-APs in random 2-coloring of {1..9}:
    // Total 3-APs in {1..9}: floor(n^2/4) for n=9 is (9-1)*(9-1)/4? Actually sum_{d=1}^4 (9 - 2d) = 7+5+3+1 = 16.
    // Each 3-AP is monochromatic with prob 2/8 = 1/4, so E[#mono 3-AP] = 16 / 4 = 4.0 exactly!
    let avg_aps9 = (sum_aps9 as f64) / (total9 as f64);
    let avg_err9 = (avg_aps9 - 4.0).abs();

    assert_eq!(free9, 0, "W(2,3)=9 violated: found AP-free coloring");
    assert_eq!(min_aps9, 1, "min monochromatic 3-APs at n=9 should be 1");
    assert!(avg_err9 < 1e-15, "exact expectation 4.0 failed: {}", avg_err9);

    // 2. Verify n = 10 also has 0 AP-free 2-colorings (monotone Ramsey property)
    let mut free10 = 0usize;
    for mask in 0..(1u32 << 10) {
        if !has_mono_3ap(mask, 10) {
            free10 += 1;
        }
    }
    assert_eq!(free10, 0);

    // 3. Exact sharp boundary n = 8 = W(2,3) - 1 (HONEST SUB-CRITICAL WALL)
    // All 2^8 = 256 2-colorings of {1..8}: exactly 6 avoid all monochromatic 3-APs.
    let mut free8 = 0usize;
    let mut witnesses8: Vec<u32> = Vec::new();
    for mask in 0..(1u32 << 8) {
        if !has_mono_3ap(mask, 8) {
            free8 += 1;
            witnesses8.push(mask);
        }
    }
    assert_eq!(free8, 6, "Expected exactly 6 AP-free 2-colorings at n=8, got {}", free8);

    // Verify canonical witness 0b01100110 = 102 (R B B R R B B R) is AP-free on {1..8}
    let canonical_w8: u32 = 0b01100110;
    assert!(!has_mono_3ap(canonical_w8, 8));
    // Yet extending by either color 0 or color 1 at index 8 forces a monochromatic 3-AP!
    assert!(has_mono_3ap(canonical_w8, 9));
    assert!(has_mono_3ap(canonical_w8 | (1 << 8), 9));

    // 4. Exhaustive check of 3-AP-free subset max size r_3(9) = 5 (Behrend/Erdos-Turan benchmark)
    // E.g. {1, 2, 6, 7, 9} -> indices {0, 1, 5, 6, 8} has size 5 and zero 3-APs in color 1.
    let mut max_r3_9 = 0usize;
    for mask in 0..(1u32 << 9) {
        let mut has_1_ap = false;
        'outer: for a in 0..9 {
            if ((mask >> a) & 1) == 0 {
                continue;
            }
            let mut d = 1usize;
            while a + 2 * d < 9 {
                if ((mask >> (a + d)) & 1) == 1 && ((mask >> (a + 2 * d)) & 1) == 1 {
                    has_1_ap = true;
                    break 'outer;
                }
                d += 1;
            }
        }
        if !has_1_ap {
            let pop = mask.count_ones() as usize;
            if pop > max_r3_9 {
                max_r3_9 = pop;
            }
        }
    }
    assert_eq!(max_r3_9, 5, "r_3(9) should be 5");

    // 5. Sub-critical 4-AP check: W(2, 4) = 35, so at n = 16 many 4-AP-free 2-colorings exist.
    // Exhaustively count 4-AP-free 2-colorings of {1..16} (2^16 = 65536) and verify an explicit witness.
    let mut free16_4ap = 0usize;
    let mut witness16_4ap = 0u32;
    for mask in 0..(1u32 << 16) {
        if !has_mono_4ap_2color(mask, 16) {
            if free16_4ap == 0 {
                witness16_4ap = mask;
            }
            free16_4ap += 1;
        }
    }
    assert!(free16_4ap > 0 && !has_mono_4ap_2color(witness16_4ap, 16));

    println!(
        "VAN_DER_WAERDEN_ORACLE: w23_n9_free={} min_aps9={} avg_aps9={:.6} avg_err9={:.3e} n10_free={} r3_9={} wall_n8_free={} wall_n16_4ap_free={}",
        free9, min_aps9, avg_aps9, avg_err9, free10, max_r3_9, free8, free16_4ap
    );
    println!("VAN_DER_WAERDEN_AP_ORACLE_PASS");
}
