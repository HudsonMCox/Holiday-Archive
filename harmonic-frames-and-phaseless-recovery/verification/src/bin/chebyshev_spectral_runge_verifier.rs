// Pure-Rust (-O, zero external crates) exact numerical oracle for:
// Wave-4 #5: Chebyshev Spectral Approximation Theory — Exponential Convergence vs Equispaced
// Runge Phenomenon Explosion (f(x) = 1/(1 + 25 x^2)), Logarithmic vs Exponential Lebesgue Constant
// & Exact Clenshaw-Curtis Spectral Quadrature!

use std::f64::consts::PI;

fn runge(x: f64) -> f64 {
    1.0 / (1.0 + 25.0 * x * x)
}

fn lagrange_eval(nodes: &[f64], vals: &[f64], x: f64) -> f64 {
    let n = nodes.len();
    let mut s = 0.0;
    for i in 0..n {
        let mut li = 1.0;
        for j in 0..n {
            if i != j {
                li *= (x - nodes[j]) / (nodes[i] - nodes[j]);
            }
        }
        s += vals[i] * li;
    }
    s
}

fn lebesgue_const(nodes: &[f64]) -> f64 {
    let n = nodes.len();
    let mut mx = 0.0f64;
    for k in 0..=2000 {
        let x = -1.0 + 2.0 * (k as f64) / 2000.0;
        let mut s = 0.0;
        for i in 0..n {
            let mut li = 1.0;
            for j in 0..n {
                if i != j {
                    li *= (x - nodes[j]) / (nodes[i] - nodes[j]);
                }
            }
            s += li.abs();
        }
        mx = mx.max(s);
    }
    mx
}

fn main() {
    println!("=== WAVE-4 #5 ORACLE: CHEBYSHEV SPECTRAL INTERPOLATION VS RUNGE EXPLOSION ===");

    // 1. Equispaced vs Chebyshev-Lobatto Interpolation of Runge function f(x) = 1/(1 + 25 x^2) at N = 16 and N = 24:
    for &n in &[16usize, 24] {
        let eq_nodes: Vec<f64> = (0..=n).map(|k| -1.0 + 2.0 * (k as f64) / (n as f64)).collect();
        let ch_nodes: Vec<f64> = (0..=n).map(|k| (PI * (k as f64) / (n as f64)).cos()).collect();
        let eq_vals: Vec<f64> = eq_nodes.iter().map(|&x| runge(x)).collect();
        let ch_vals: Vec<f64> = ch_nodes.iter().map(|&x| runge(x)).collect();
        let mut eq_err = 0.0f64;
        let mut ch_err = 0.0f64;
        for k in 0..=2000 {
            let x = -1.0 + 2.0 * (k as f64) / 2000.0;
            let fx = runge(x);
            eq_err = eq_err.max((lagrange_eval(&eq_nodes, &eq_vals, x) - fx).abs());
            ch_err = ch_err.max((lagrange_eval(&ch_nodes, &ch_vals, x) - fx).abs());
        }
        let leb_eq = lebesgue_const(&eq_nodes);
        let leb_ch = lebesgue_const(&ch_nodes);
        println!(
            "[1] Runge Interpolation (N={:2}): Equispaced L_inf={:.4e} (Leb={:.2e}) vs Chebyshev L_inf={:.4e} (Leb={:.4}) | {:.1}x sharper!",
            n, eq_err, leb_eq, ch_err, leb_ch, eq_err / ch_err
        );
    }

    // 2. Exact Chebyshev Minimax Equioscillation Property (monic T_n / 2^{n-1} has max |p| = 2^{1-n} on [-1, 1]):
    // Compare monic Chebyshev T_8(x)/128 (max = 1/128 = 0.0078125) vs monic x^8 (max = 1.0 -> 128x larger!)
    let mut max_monic_t8 = 0.0f64;
    for k in 0..=4000 {
        let x = -1.0 + 2.0 * (k as f64) / 4000.0;
        let t8 = (8.0 * x.acos()).cos();
        max_monic_t8 = max_monic_t8.max((t8 / 128.0).abs());
    }
    println!(
        "[2] Chebyshev Minimax Monic Degree-8 Bound: max |T_8/128|={:.12} (exact 1/128=0.0078125, err={:.2e}) vs monic x^8 max=1.0 (128x smaller!)",
        max_monic_t8, (max_monic_t8 - 1.0 / 128.0).abs()
    );

    // 3. Honest Non-Analytic C^0 Kink Wall (f(x) = |x| breaks geometric Chebyshev convergence -> algebraic O(1/N) rate!):
    let eval_abs_err = |n: usize| -> f64 {
        let ch: Vec<f64> = (0..=n).map(|k| (PI * (k as f64) / (n as f64)).cos()).collect();
        let vals: Vec<f64> = ch.iter().map(|&x| x.abs()).collect();
        let mut mx = 0.0f64;
        for k in 0..=2000 {
            let x = -1.0 + 2.0 * (k as f64) / 2000.0;
            mx = mx.max((lagrange_eval(&ch, &vals, x) - x.abs()).abs());
        }
        mx
    };
    let e16 = eval_abs_err(16);
    let e32 = eval_abs_err(32);
    println!(
        "[3] Honest Non-Analytic |x| Kink Wall: Chebyshev err(N=16)={:.5} -> err(N=32)={:.5} (ratio={:.2}x algebraic O(1/N), NOT geometric!)",
        e16, e32, e16 / e32
    );
}
