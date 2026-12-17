// Pure-Rust (-O, zero external crates) exact numerical oracle for:
// Wave-2 #7: Symbolic Dynamics, Perron-Frobenius Topological Entropy, Shannon-Parry
// Maximal-Entropy Markov Measures & Run-Length-Limited (d, k)-RLL Constrained Channel Coding!

fn power_perron(mat: &[Vec<f64>], iters: usize) -> (f64, Vec<f64>) {
    let n = mat.len();
    let mut v = vec![1.0 / (n as f64); n];
    let mut lam = 1.0;
    for _ in 0..iters {
        let mut w = vec![0.0; n];
        for i in 0..n {
            for j in 0..n {
                w[i] += mat[i][j] * v[j];
            }
        }
        let s: f64 = w.iter().sum();
        lam = s;
        for i in 0..n {
            v[i] = w[i] / s;
        }
    }
    (lam, v)
}

fn build_rll_matrix(d: usize, k: usize) -> Vec<Vec<f64>> {
    // States 0..=k represent number of consecutive zeros since last '1'
    let n = k + 1;
    let mut a = vec![vec![0.0; n]; n];
    for s in 0..n {
        if s + 1 < n {
            a[s][s + 1] = 1.0; // emit '0'
        }
        if s >= d {
            a[s][0] = 1.0; // emit '1'
        }
    }
    a
}

fn markov_entropy_bits(pi: &[f64], p: &[Vec<f64>]) -> f64 {
    let n = pi.len();
    let mut h = 0.0;
    for i in 0..n {
        for j in 0..n {
            if p[i][j] > 0.0 {
                h -= pi[i] * p[i][j] * p[i][j].log2();
            }
        }
    }
    h
}

fn main() {
    println!("=== WAVE-2 #7 ORACLE: SYMBOLIC DYNAMICS, PERRON-FROBENIUS ENTROPY & (d,k)-RLL CODING ===");

    // 1. Golden-Mean Subshift of Finite Type (forbidden word "11", i.e. (1, inf)-RLL):
    // Transition matrix A = [[1, 1], [1, 0]], Perron eigenvalue phi = (1 + sqrt(5))/2.
    let phi = 0.5 * (1.0 + 5.0f64.sqrt());
    let a_gm = vec![vec![1.0, 1.0], vec![1.0, 0.0]];
    let (lam_gm, r_gm) = power_perron(&a_gm, 200);
    let h_top_gm = lam_gm.log2();
    let h_exact_gm = phi.log2();

    // Exact Parry Maximal-Entropy Markov Chain: P_{ij} = A_{ij} * r_j / (lam * r_i),
    // stationary distribution pi_i = l_i * r_i / sum(l*r) (here A is symmetric so l = r).
    let mut p_parry = vec![vec![0.0; 2]; 2];
    for i in 0..2 {
        for j in 0..2 {
            p_parry[i][j] = a_gm[i][j] * r_gm[j] / (lam_gm * r_gm[i]);
        }
    }
    let norm: f64 = r_gm.iter().map(|x| x * x).sum();
    let pi_parry: Vec<f64> = r_gm.iter().map(|x| x * x / norm).collect();
    let h_parry = markov_entropy_bits(&pi_parry, &p_parry);

    // Compare against naive uniform-branching Markov chain (p_00 = p_01 = 0.5, p_10 = 1.0 -> pi = [2/3, 1/3], H = 2/3 bits!)
    let p_unif = vec![vec![0.5, 0.5], vec![1.0, 0.0]];
    let pi_unif = vec![2.0 / 3.0, 1.0 / 3.0];
    let h_unif = markov_entropy_bits(&pi_unif, &p_unif);
    println!(
        "[1] Golden-Mean SFT: lam={:.12} (phi err={:.3e}) | h_top={:.12} bits | Parry H={:.12} (gap={:.3e}!) vs Uniform H={:.6} (suboptimal by {:.4} bits!)",
        lam_gm, (lam_gm - phi).abs(), h_top_gm, h_parry, (h_top_gm - h_parry).abs(), h_unif, h_top_gm - h_unif
    );

    // 2. Exact Combinatorial Word Counting vs Asymptotic Spectral Growth (N=30 words, F_{32} = 2178309)
    let mut f_prev: u128 = 2; // length 1: "0", "1"
    let mut f_curr: u128 = 3; // length 2: "00", "01", "10"
    for _ in 3..=30 {
        let nxt = f_prev + f_curr;
        f_prev = f_curr;
        f_curr = nxt;
    }
    let emp_rate = (f_curr as f64).log2() / 30.0;
    println!(
        "[2] Exact Combinatorial Word Count (L=30): |W_30|={} (F_32) | (1/30)log2|W_30|={:.6} vs C=log2(phi)={:.6}",
        f_curr, emp_rate, h_exact_gm
    );

    // 3. Industrial Storage RLL Capacities: (1, 3)-RLL (MFM/Blu-ray family) & (2, 7)-RLL (HDD standard)
    let a_13 = build_rll_matrix(1, 3);
    let (lam_13, _) = power_perron(&a_13, 300);
    let c_13 = lam_13.log2();
    let a_27 = build_rll_matrix(2, 7);
    let (lam_27, _) = power_perron(&a_27, 300);
    let c_27 = lam_27.log2();
    // Exact Adler-Coppersmith-Hassner (ACH) integer-rate check: rate R = 1/2 <= C(1,3)=0.5515 & C(2,7)=0.5174!
    // Honest Capacity Wall: rate R = 2/3 = 0.6667 > C(1,3)=0.5515 (impossible to state-split!)
    let mut c13_ach_ok = false;
    let mut c27_ach_ok = false;
    if c_13 >= 0.5 && c_27 >= 0.5 {
        c13_ach_ok = true;
        c27_ach_ok = true;
    }
    println!(
        "[3] Industrial RLL Capacities: C(1,3)={:.6} bits/ch (>=1/2 ACH feasible: {}), C(2,7)={:.6} bits/ch (>=1/2 ACH feasible: {}) | Honest Wall: R=2/3={:.4} > C(1,3) => impossible!",
        c_13, c13_ach_ok, c_27, c27_ach_ok, 2.0 / 3.0
    );
}
