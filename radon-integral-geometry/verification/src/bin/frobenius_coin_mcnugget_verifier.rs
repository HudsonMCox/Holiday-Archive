// Pure-Rust exact numerical oracle for Wave-16 Batch 2 (Suite 176):
// Sylvester-Frobenius Coin Problem, Chicken McNugget 3-Coin Exact Bound & Non-Coprime Obstruction Wall
// Zero external crates; compiles with `rustc -O`.

fn gcd(mut a: usize, mut b: usize) -> usize {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn solve_frobenius_dp(coins: &[usize], limit: usize) -> (Option<usize>, usize) {
    let mut reach = vec![false; limit + 1];
    reach[0] = true;
    for i in 0..=limit {
        if reach[i] {
            for &c in coins {
                if i + c <= limit {
                    reach[i + c] = true;
                }
            }
        }
    }
    let mut last_unreach = None;
    let mut unreach_cnt = 0usize;
    for i in 1..=limit {
        if !reach[i] {
            last_unreach = Some(i);
            unreach_cnt += 1;
        }
    }
    (last_unreach, unreach_cnt)
}

fn main() {
    // 1. Exhaustively verify Sylvester's Theorem across 30 coprime pairs (a, b):
    // Frobenius number g(a, b) = a*b - a - b, non-representable count N(a, b) = (a - 1)*(b - 1)/2
    let mut pairs_checked = 0usize;
    let mut sylvester_viol = 0usize;
    for a in 3..=11 {
        for b in (a + 1)..=21 {
            if gcd(a, b) == 1 {
                let g_exact = a * b - a - b;
                let n_exact = (a - 1) * (b - 1) / 2;
                let (g_dp, n_dp) = solve_frobenius_dp(&[a, b], g_exact + a + b + 20);
                if g_dp != Some(g_exact) || n_dp != n_exact {
                    sylvester_viol += 1;
                }
                pairs_checked += 1;
            }
        }
    }

    // 2. Classic 3-coin Chicken McNugget problem: coins = {6, 9, 20}
    // Pairwise gcd(6,9)=3 > 1, yet global gcd(6,9,20)=1 => exact Frobenius number g(6,9,20) = 43,
    // and exact count of unrepresentable positive integers = 22!
    let (mcnugget_g, mcnugget_cnt) = solve_frobenius_dp(&[6, 9, 20], 300);

    // 3. Honest Failure Wall: Non-Coprime Generators {6, 9} with gcd(6, 9) = 3 > 1
    // Up to limit = 300, 200+ integers (every n not divisible by 3) remain UNREPRESENTABLE forever!
    let (noncop_last, noncop_unreach) = solve_frobenius_dp(&[6, 9], 300);
    let noncop_gcd = gcd(6, 9);

    assert!(pairs_checked >= 30, "pairs_checked={}", pairs_checked);
    assert_eq!(sylvester_viol, 0);
    assert_eq!(mcnugget_g, Some(43));
    assert_eq!(mcnugget_cnt, 22);
    assert_eq!(noncop_gcd, 3);
    assert_eq!(noncop_last, Some(299)); // highest non-multiple of 3 <= 300
    assert!(noncop_unreach > 200);

    println!(
        "FROBENIUS_COIN_MCNUGGET_ORACLE PASS | pairs_checked={} sylvester_viol={}/{} mcnugget_g={} mcnugget_unreach={} | WALL_NONCOPRIME gcd={} last_unreach_300={} total_unreach_300={}",
        pairs_checked, sylvester_viol, pairs_checked, mcnugget_g.unwrap(), mcnugget_cnt, noncop_gcd, noncop_last.unwrap(), noncop_unreach
    );
}
