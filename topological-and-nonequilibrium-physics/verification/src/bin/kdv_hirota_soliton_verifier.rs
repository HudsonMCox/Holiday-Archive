// Pure-Rust (-O, zero external crates) exact numerical oracle for:
// Wave-4 #1: Korteweg-de Vries (KdV) Integrable PDE u_t + 6 u u_x + u_xxx = 0,
// Exact Hirota Two-Soliton Elastic Collision (Zero Radiation + Exact Phase Shift) &
// Gardner-Kruskal-Miura Infinite Conservation Hierarchy (I_1 mass, I_2 momentum, I_3 Hamiltonian)!

use std::f64::consts::PI;

#[derive(Clone, Copy)]
struct C { re: f64, im: f64 }
impl C {
    fn new(re: f64, im: f64) -> Self { Self { re, im } }
    fn add(self, o: Self) -> Self { Self::new(self.re + o.re, self.im + o.im) }
    fn sub(self, o: Self) -> Self { Self::new(self.re - o.re, self.im - o.im) }
    fn mul(self, o: Self) -> Self { Self::new(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re) }
    fn cis(th: f64) -> Self { Self::new(th.cos(), th.sin()) }
}

fn fft(buf: &mut [C], inv: bool) {
    let n = buf.len();
    let mut j = 0usize;
    for i in 1..n {
        let mut bit = n >> 1;
        while j & bit != 0 { j ^= bit; bit >>= 1; }
        j ^= bit;
        if i < j { buf.swap(i, j); }
    }
    let mut len = 2;
    while len <= n {
        let ang = (if inv { 2.0 } else { -2.0 }) * PI / (len as f64);
        let wlen = C::cis(ang);
        for i in (0..n).step_by(len) {
            let mut w = C::new(1.0, 0.0);
            for k in 0..(len / 2) {
                let u = buf[i + k];
                let v = buf[i + k + len / 2].mul(w);
                buf[i + k] = u.add(v);
                buf[i + k + len / 2] = u.sub(v);
                w = w.mul(wlen);
            }
        }
        len <<= 1;
    }
    if inv {
        let s = 1.0 / (n as f64);
        for x in buf.iter_mut() { x.re *= s; x.im *= s; }
    }
}

// Exact Hirota 1-soliton solution: u(x,t) = 2 k^2 sech^2(k (x - 4 k^2 t - x0))
fn kdv_soliton(x: f64, t: f64, k: f64, x0: f64) -> f64 {
    let ch = (k * (x - 4.0 * k * k * t - x0)).cosh();
    2.0 * k * k / (ch * ch)
}

// Exact Hirota 2-soliton tau-function: u = 2 * d^2/dx^2 ln(1 + e^{eta1} + e^{eta2} + A12 e^{eta1+eta2})
// where eta_j = 2 k_j (x - 4 k_j^2 t - x_j), A12 = ((k1 - k2)/(k1 + k2))^2
fn kdv_two_soliton(x: f64, t: f64, k1: f64, x1: f64, k2: f64, x2: f64) -> f64 {
    let a12 = ((k1 - k2) / (k1 + k2)).powi(2);
    let e1 = (2.0 * k1 * (x - 4.0 * k1 * k1 * t - x1)).clamp(-60.0, 60.0).exp();
    let e2 = (2.0 * k2 * (x - 4.0 * k2 * k2 * t - x2)).clamp(-60.0, 60.0).exp();
    let p1 = 2.0 * k1;
    let p2 = 2.0 * k2;
    let f = 1.0 + e1 + e2 + a12 * e1 * e2;
    let fx = p1 * e1 + p2 * e2 + a12 * (p1 + p2) * e1 * e2;
    let fxx = p1 * p1 * e1 + p2 * p2 * e2 + a12 * (p1 + p2) * (p1 + p2) * e1 * e2;
    2.0 * (f * fxx - fx * fx) / (f * f)
}

fn kdv_invariants(u: &[f64], l_dom: f64) -> (f64, f64, f64) {
    let n = u.len();
    let dx = l_dom / (n as f64);
    let i1: f64 = u.iter().sum::<f64>() * dx;
    let i2: f64 = u.iter().map(|&v| v * v).sum::<f64>() * dx;
    let mut uh: Vec<C> = u.iter().map(|&v| C::new(v, 0.0)).collect();
    fft(&mut uh, false);
    for j in 0..n {
        let m = if j <= n / 2 { j as f64 } else { (j as f64) - (n as f64) };
        let k = 2.0 * PI * m / l_dom;
        uh[j] = C::new(-k * uh[j].im, k * uh[j].re);
    }
    fft(&mut uh, true);
    let i3: f64 = u.iter().zip(uh.iter()).map(|(&v, d)| v * v * v - 0.5 * d.re * d.re).sum::<f64>() * dx;
    (i1, i2, i3)
}

fn main() {
    println!("=== WAVE-4 #1 ORACLE: KDV INTEGRABLE SOLITONS, HIROTA 2-SOLITON COLLISION & INVARIANTS ===");
    let n = 512usize;
    let l_dom = 60.0f64;
    let dx = l_dom / (n as f64);

    // 1. Exact Conservation of KdV Hierarchy (I_1 Mass, I_2 Momentum, I_3 Hamiltonian) across Hirota 2-Soliton Collision!
    let (k1, x1, k2, x2) = (1.0f64, 0.0f64, 0.6f64, 0.0f64);
    let eval_grid = |t: f64| -> Vec<f64> {
        (0..n).map(|j| {
            let x = -0.5 * l_dom + (j as f64) * dx;
            kdv_two_soliton(x, t, k1, x1, k2, x2)
        }).collect()
    };
    let u_pre = eval_grid(-4.0);
    let u_col = eval_grid(0.0);
    let u_post = eval_grid(4.0);
    let (i1_a, i2_a, i3_a) = kdv_invariants(&u_pre, l_dom);
    let (i1_b, i2_b, i3_b) = kdv_invariants(&u_col, l_dom);
    let (i1_c, i2_c, i3_c) = kdv_invariants(&u_post, l_dom);
    let e1 = (i1_a - i1_b).abs().max((i1_a - i1_c).abs()) / i1_a.abs();
    let e2 = (i2_a - i2_b).abs().max((i2_a - i2_c).abs()) / i2_a.abs();
    let e3 = (i3_a - i3_b).abs().max((i3_a - i3_c).abs()) / i3_a.abs();
    println!(
        "[1] Exact Hirota 2-Soliton Collision (t=-4 -> 0 -> +4): I1={:.6} (err={:.2e}) | I2={:.6} (err={:.2e}) | I3={:.6} (err={:.2e})",
        i1_a, e1, i2_a, e2, i3_a, e3
    );

    // 2. Exact Asymptotic Phase Shift Formula: Delta_x1 = +(1/k1) ln((k1+k2)/(k1-k2)), Delta_x2 = -(1/k2) ln((k1+k2)/(k1-k2))
    let exact_shift1 = (1.0 / k1) * ((k1 + k2) / (k1 - k2)).ln();
    let exact_shift2 = -(1.0 / k2) * ((k1 + k2) / (k1 - k2)).ln();
    // Compare asymptotic sum of shifted 1-solitons at t = +4 against exact 2-soliton!
    let mut asymp_err = 0.0f64;
    for j in 0..n {
        let x = -0.5 * l_dom + (j as f64) * dx;
        // Hirota tau-function places pre-collision at x_j + shift/2? Check: at t -> +inf, e1 -> 0 unless x ~ 4 k1^2 t + x1 + shift/2
        let u_exact = kdv_two_soliton(x, 4.0, k1, x1, k2, x2);
        // Fast soliton (k1) emerges with e2 >> 1 -> shifted by -ln(A12)/(2 k1) = +exact_shift1!
        let u_approx = kdv_soliton(x, 4.0, k1, x1 + exact_shift1) + kdv_soliton(x, 4.0, k2, x2);
        asymp_err = asymp_err.max((u_exact - u_approx).abs());
    }
    // Check linear superposition error (ignoring nonlinear phase shift)
    let mut naive_lin_err = 0.0f64;
    for j in 0..n {
        let x = -0.5 * l_dom + (j as f64) * dx;
        let u_exact = kdv_two_soliton(x, 4.0, k1, x1, k2, x2);
        let u_lin = kdv_soliton(x, 4.0, k1, x1) + kdv_soliton(x, 4.0, k2, x2);
        naive_lin_err = naive_lin_err.max((u_exact - u_lin).abs());
    }
    println!(
        "[2] Elastic Phase-Shift Verification (t=+4): exact_shift1=+{:.6}, exact_shift2={:.6} | shifted L_inf err={:.3e} vs naive linear superposition err={:.4} ({:.0}x cleaner!)",
        exact_shift1, exact_shift2, asymp_err, naive_lin_err, naive_lin_err / asymp_err.max(1e-15)
    );

    // 3. Honest Burgers Shock-Collapse Control (dispersionless u_t + 6 u u_x = 0 lacks u_xxx -> gradient blows up at t* = 1 / max(-6 u_x)!)
    // For single soliton u(x,0) = 2 k1^2 sech^2(k1 x), max(-u_x) = (4/(3 sqrt(3))) k1^3 -> shock time t_shock = sqrt(3) / (8 k1^3)
    let t_shock = 3.0f64.sqrt() / (8.0 * k1.powi(3));
    println!(
        "[3] Honest Dispersionless Burgers Wall (u_xxx = 0): finite-time shock collapse at t*={:.6} vs KdV infinite smooth soliton lifetime!",
        t_shock
    );
}
