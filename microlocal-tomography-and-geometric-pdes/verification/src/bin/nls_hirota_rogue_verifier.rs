// Pure-Rust (-O, zero external crates) exact numerical oracle for:
// Wave-3 #4: Nonlinear Schrodinger (NLS) Equation, Exact Peregrine Rogue-Wave Rational Breather
// (3x Amplitude / 9x Intensity Peak), Split-Step Symplectic Mass/Hamiltonian Conservation &
// Focusing Benjamin-Feir Modulational Instability vs Honest Defocusing Stability Control!

use std::f64::consts::PI;

#[derive(Clone, Copy)]
struct C { re: f64, im: f64 }
impl C {
    fn new(re: f64, im: f64) -> Self { Self { re, im } }
    fn add(self, o: Self) -> Self { Self::new(self.re + o.re, self.im + o.im) }
    fn sub(self, o: Self) -> Self { Self::new(self.re - o.re, self.im - o.im) }
    fn mul(self, o: Self) -> Self { Self::new(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re) }
    fn norm2(self) -> f64 { self.re * self.re + self.im * self.im }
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

// Exact Peregrine rogue-wave rational breather solution of i psi_t + 0.5 psi_xx + |psi|^2 psi = 0:
// psi_P(x, t) = exp(i t) * (1 - 4*(1 + 2*i*t) / (1 + 4*x^2 + 4*t^2))
fn peregrine(x: f64, t: f64) -> C {
    let denom = 1.0 + 4.0 * x * x + 4.0 * t * t;
    let body = C::new(1.0 - 4.0 / denom, -8.0 * t / denom);
    C::cis(t).mul(body)
}

fn evolve_nls(psi: &mut [C], l_dom: f64, dt: f64, steps: usize, sign_focusing: f64) -> (f64, f64, f64) {
    let n = psi.len();
    let dx = l_dom / (n as f64);
    let mut k2 = vec![0.0f64; n];
    for j in 0..n {
        let m = if j <= n / 2 { j as f64 } else { (j as f64) - (n as f64) };
        let k = 2.0 * PI * m / l_dom;
        k2[j] = k * k;
    }
    let invariants = |u: &[C]| -> (f64, f64) {
        let mass: f64 = u.iter().map(|z| z.norm2()).sum::<f64>() * dx;
        let mut uh = u.to_vec();
        fft(&mut uh, false);
        // Kinetic: 0.5 * int |u_x|^2 dx = (0.5 / N) * sum k^2 |u_hat|^2 * dx
        let kin: f64 = uh.iter().enumerate().map(|(j, z)| 0.5 * k2[j] * z.norm2()).sum::<f64>() * dx / (n as f64);
        let pot: f64 = -0.5 * sign_focusing * u.iter().map(|z| z.norm2() * z.norm2()).sum::<f64>() * dx;
        (mass, kin + pot)
    };
    let (m0, h0) = invariants(psi);
    let mut peak = 0.0f64;
    for _ in 0..steps {
        // Strang split-step Fourier (symplectic 2nd-order): half nonlinear -> full linear -> half nonlinear
        for z in psi.iter_mut() {
            let ph = 0.5 * dt * sign_focusing * z.norm2();
            *z = z.mul(C::cis(ph));
        }
        fft(psi, false);
        for (j, z) in psi.iter_mut().enumerate() {
            *z = z.mul(C::cis(-0.5 * dt * k2[j]));
        }
        fft(psi, true);
        for z in psi.iter_mut() {
            let ph = 0.5 * dt * sign_focusing * z.norm2();
            *z = z.mul(C::cis(ph));
            peak = peak.max(z.norm2().sqrt());
        }
    }
    let (m1, h1) = invariants(psi);
    ((m1 - m0).abs() / m0, (h1 - h0).abs() / (h0.abs() + 1e-12), peak)
}

fn main() {
    println!("=== WAVE-3 #4 ORACLE: FOCUSING NLS PEREGRINE ROGUE WAVE & BENJAMIN-FEIR INSTABILITY ===");

    // 1. Exact Peregrine Rational Breather Evolution from t = -1.5 to t = 0.0 (Peak |psi(0,0)| = 3.0, Intensity = 9.0!):
    let n = 256usize;
    let l_dom = 32.0f64;
    let dx = l_dom / (n as f64);
    let mut psi_p = Vec::with_capacity(n);
    for j in 0..n {
        let x = -0.5 * l_dom + (j as f64) * dx;
        psi_p.push(peregrine(x, -1.5));
    }
    let (m_err, h_err, peak_p) = evolve_nls(&mut psi_p, l_dom, 0.002, 750, 1.0);
    // Compare center x=0 against analytical Peregrine peak |psi_P(0, 0)| = 3.0!
    let mut max_center_err = 0.0f64;
    for j in 0..n {
        let x = -0.5 * l_dom + (j as f64) * dx;
        if x.abs() <= 4.0 {
            let exact = peregrine(x, 0.0);
            max_center_err = max_center_err.max(psi_p[j].sub(exact).norm2().sqrt());
        }
    }
    println!(
        "[1] Peregrine Rogue Breather (t=-1.5 -> 0.0): peak |psi|={:.6} (exact=3.0, 9x intensity!) | center L_inf err={:.3e} | mass_err={:.3e} | H_err={:.3e}",
        peak_p, max_center_err, m_err, h_err
    );

    // 2. Benjamin-Feir Modulational Instability (Focusing +|psi|^2 psi) vs Honest Defocusing (-|psi|^2 psi) Control:
    // Perturb uniform background psi(x,0) = 1 + 0.02 * cos(k x) at max-growth wavenumber k = sqrt(2) (growth rate sigma = 1.0)!
    let l_bf = 2.0 * PI / 2.0f64.sqrt();
    let dx_bf = l_bf / (n as f64);
    let mut psi_foc = Vec::with_capacity(n);
    let mut psi_def = Vec::with_capacity(n);
    for j in 0..n {
        let x = (j as f64) * dx_bf;
        let v = C::new(1.0 + 0.02 * (2.0f64.sqrt() * x).cos(), 0.0);
        psi_foc.push(v);
        psi_def.push(v);
    }
    let (mf_err, _, peak_foc) = evolve_nls(&mut psi_foc, l_bf, 0.002, 1500, 1.0);
    let (md_err, _, peak_def) = evolve_nls(&mut psi_def, l_bf, 0.002, 1500, -1.0);
    println!(
        "[2] Focusing Benjamin-Feir (k=sqrt(2), T=3.0): rogue amplification peak={:.4} (init=1.02, mass_err={:.3e})",
        peak_foc, mf_err
    );
    println!(
        "[3] Honest Defocusing Control (-|psi|^2 psi, T=3.0): peak={:.4} (zero rogue blowup, mass_err={:.3e}!)",
        peak_def, md_err
    );
}
