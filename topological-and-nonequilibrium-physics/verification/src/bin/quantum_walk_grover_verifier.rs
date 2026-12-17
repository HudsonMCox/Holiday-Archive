// Pure-Rust (-O, zero external crates) exact numerical oracle for:
// Wave-5 #1: Discrete-Time Coined Hadamard Quantum Walk (Ballistic O(T) vs Classical Diffusive
// O(sqrt(T)) Spreading) & Exact Grover Amplitude Amplification (pi*sqrt(N)/4 Quadratic Speedup
// + Honest Over-Rotation Oscillatory Wall)!

fn main() {
    println!("=== WAVE-5 #1 ORACLE: QUANTUM WALK BALLISTIC SPREADING & GROVER AMPLIFICATION ===");

    // 1. 1D Discrete-Time Hadamard Quantum Walk (symmetric initial coin (|0> + i|1>)/sqrt(2)) vs Classical Random Walk for T = 60 steps:
    let t_steps = 60usize;
    let span = 2 * t_steps + 1;
    let mid = t_steps;
    let inv_s2 = 1.0 / 2.0f64.sqrt();
    // Quantum amplitudes: [re_L, im_L, re_R, im_R] at each site
    let mut psi = vec![[0.0f64; 4]; span];
    psi[mid] = [inv_s2, 0.0, 0.0, inv_s2]; // (|L> + i|R>)/sqrt(2) gives symmetric distribution!
    let mut cl = vec![0.0f64; span];
    cl[mid] = 1.0;

    for _ in 0..t_steps {
        let mut nxt_q = vec![[0.0f64; 4]; span];
        let mut nxt_c = vec![0.0f64; span];
        for x in 1..(span - 1) {
            let [rl, il, rr, ir] = psi[x];
            // Hadamard coin: cL' = (cL + cR)/sqrt(2), cR' = (cL - cR)/sqrt(2)
            let h_rl = (rl + rr) * inv_s2;
            let h_il = (il + ir) * inv_s2;
            let h_rr = (rl - rr) * inv_s2;
            let h_ir = (il - ir) * inv_s2;
            // Shift: L goes x-1, R goes x+1
            nxt_q[x - 1][0] += h_rl;
            nxt_q[x - 1][1] += h_il;
            nxt_q[x + 1][2] += h_rr;
            nxt_q[x + 1][3] += h_ir;

            nxt_c[x - 1] += 0.5 * cl[x];
            nxt_c[x + 1] += 0.5 * cl[x];
        }
        psi = nxt_q;
        cl = nxt_c;
    }
    let mut norm_q = 0.0;
    let mut var_q = 0.0;
    let mut var_c = 0.0;
    for x in 0..span {
        let dx = (x as f64) - (mid as f64);
        let pq = psi[x][0].powi(2) + psi[x][1].powi(2) + psi[x][2].powi(2) + psi[x][3].powi(2);
        norm_q += pq;
        var_q += dx * dx * pq;
        var_c += dx * dx * cl[x];
    }
    let std_q = var_q.sqrt();
    let std_c = var_c.sqrt();
    println!(
        "[1] Quantum vs Classical Walk (T=60): unitarity |norm-1|={:.2e} | Quantum std={:.4} (ballistic O(T)!) vs Classical std={:.4} (exact sqrt(60)={:.4}) | {:.2}x faster spread!",
        (norm_q - 1.0).abs(), std_q, std_c, (t_steps as f64).sqrt(), std_q / std_c
    );

    // 2. Exact Grover Search on N = 256 items (1 marked state):
    // Optimal iterations k* = floor(pi/4 * sqrt(256)) = 12 -> exact probability sin^2((2k+1)*theta) where sin(theta) = 1/sqrt(N) = 1/16!
    let n_items = 256usize;
    let mut amp = vec![1.0 / (n_items as f64).sqrt(); n_items];
    let grover_iter = |a: &mut [f64]| {
        // Oracle flips marked item 0
        a[0] = -a[0];
        // Diffusion 2*mean - a_i
        let mean: f64 = a.iter().sum::<f64>() / (a.len() as f64);
        for v in a.iter_mut() { *v = 2.0 * mean - *v; }
    };
    let mut p_opt = 0.0;
    let mut p_over = 0.0;
    for step in 1..=25 {
        grover_iter(&mut amp);
        if step == 12 { p_opt = amp[0] * amp[0]; }
        if step == 25 { p_over = amp[0] * amp[0]; }
    }
    let theta = (1.0 / (n_items as f64).sqrt()).asin();
    let exact_p12 = ((2.0 * 12.0 + 1.0) * theta).sin().powi(2);
    let classical_p12 = 12.0 / (n_items as f64);
    println!(
        "[2] Grover Search (N=256, k*=12): P_grover={:.10} (exact sin^2(25*theta)={:.10}, err={:.2e}) vs Classical 12/256={:.6} ({:.2}x higher success!)",
        p_opt, exact_p12, (p_opt - exact_p12).abs(), classical_p12, p_opt / classical_p12
    );
    println!(
        "[3] Honest Grover Over-Rotation Wall (k=25 ~ 2*k*): P_grover collapses from {:.6} down to {:.6} (unitary oscillation breaks monotonicity!)",
        p_opt, p_over
    );
}
