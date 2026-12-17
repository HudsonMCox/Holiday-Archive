// Pure-Rust Numerical Oracle: Shannon Source Coding Entropy, Exact Kraft-McMillan Equality, Huffman Optimality & Sub-Entropy Wall
// Zero external crates.

fn build_huffman_lengths(probs: &[f64]) -> Vec<usize> {
    // Simple O(n^2) Huffman tree builder returning exact codeword lengths
    let n = probs.len();
    let mut nodes: Vec<(f64, Vec<usize>)> = probs.iter().enumerate().map(|(i, &p)| (p, vec![i])).collect();
    let mut lengths = vec![0usize; n];
    while nodes.len() > 1 {
        nodes.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap());
        let a = nodes.remove(0);
        let b = nodes.remove(0);
        let mut merged = a.1;
        merged.extend(b.1);
        for &idx in &merged {
            lengths[idx] += 1;
        }
        nodes.push((a.0 + b.0, merged));
    }
    lengths
}

fn main() {
    println!("=== WAVE-8 #2 ORACLE: SHANNON ENTROPY, KRAFT-MCMILLAN, HUFFMAN & SUB-ENTROPY WALL ===");
    // 1. Dyadic distribution p = [1/2, 1/4, 1/8, 1/16, 1/16]:
    // H(p) = 1.875 bits EXACT, Huffman lengths = [1, 2, 3, 4, 4], avg length L = 1.875 == H(p) (0.00e0 gap!), Kraft sum = 1.0000 exact!
    let p_dyadic: [f64; 5] = [0.5, 0.25, 0.125, 0.0625, 0.0625];
    let h_dyadic: f64 = -p_dyadic.iter().map(|&p| p * p.log2()).sum::<f64>();
    let l_dyadic = build_huffman_lengths(&p_dyadic);
    let avg_dyadic: f64 = p_dyadic.iter().zip(&l_dyadic).map(|(&p, &l)| p * (l as f64)).sum();
    let kraft_dyadic: f64 = l_dyadic.iter().map(|&l| 2.0f64.powi(-(l as i32))).sum();
    println!(
        "[1] Dyadic Source [1/2,1/4,1/8,1/16,1/16]: H={:.6} bits | Huffman L={:.6} (gap={:.2e}) | Kraft sum={:.15} (err={:.2e})",
        h_dyadic, avg_dyadic, (avg_dyadic - h_dyadic).abs(), kraft_dyadic, (kraft_dyadic - 1.0).abs()
    );

    // 2. Non-dyadic skewed 8-symbol alphabet: Huffman strictly beats fixed-length (3.000 bits) and satisfies H <= L < H + 1
    let p_skew: [f64; 8] = [0.40, 0.20, 0.15, 0.10, 0.06, 0.04, 0.03, 0.02];
    let h_skew: f64 = -p_skew.iter().map(|&p| p * p.log2()).sum::<f64>();
    let l_skew = build_huffman_lengths(&p_skew);
    let avg_skew: f64 = p_skew.iter().zip(&l_skew).map(|(&p, &l)| p * (l as f64)).sum();
    let kraft_skew: f64 = l_skew.iter().map(|&l| 2.0f64.powi(-(l as i32))).sum();
    let fixed_len = 3.0f64;
    println!(
        "[2] Skewed 8-Symbol Source: H={:.6} <= Huffman L={:.6} < H+1={:.6} (gap={:.6} bits) | beats fixed 3.000 bits by {:.2}% | Kraft={:.6}",
        h_skew, avg_skew, h_skew + 1.0, avg_skew - h_skew, 100.0 * (fixed_len - avg_skew) / fixed_len, kraft_skew
    );

    // 3. Honest Kraft-McMillan Prefix-Impossibility Wall:
    // Any proposed code with lengths [1, 1, 2, 2, 3] attempting L < H has Kraft sum = 1/2 + 1/2 + 1/4 + 1/4 + 1/8 = 1.625 > 1.0!
    // Uniquely decodable coding is mathematically IMPOSSIBLE!
    let bad_lens = [1usize, 1, 2, 2, 3];
    let kraft_bad: f64 = bad_lens.iter().map(|&l| 2.0f64.powi(-(l as i32))).sum();
    let bad_avg: f64 = p_dyadic.iter().zip(&bad_lens).map(|(&p, &l)| p * (l as f64)).sum();
    println!(
        "[3] Honest Sub-Entropy Kraft Wall: proposed lengths {:?} give L={:.4} < H={:.4} ONLY by violating Kraft sum={:.4} > 1.0 (uniquely decodable code IMPOSSIBLE!)",
        bad_lens, bad_avg, h_dyadic, kraft_bad
    );
}
