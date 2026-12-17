// Pure-Rust exact numerical oracle for Fukui-Hatsugai-Suzuki Discrete Berry Curvature,
// Quantized Chern Number of the 2D QWZ Insulator, and Gap-Closing Topological Transition Wall.
// Zero external crates, compiled with rustc -O.

use std::f64::consts::PI;

#[derive(Clone, Copy)]
struct C64 { re: f64, im: f64 }

impl C64 {
    fn new(re: f64, im: f64) -> Self { Self { re, im } }
    fn conj(self) -> Self { Self { re: self.re, im: -self.im } }
    fn mul(self, o: Self) -> Self {
        Self { re: self.re * o.re - self.im * o.im, im: self.re * o.im + self.im * o.re }
    }
    fn add(self, o: Self) -> Self { Self { re: self.re + o.re, im: self.im + o.im } }
    fn norm(self) -> f64 { (self.re * self.re + self.im * self.im).sqrt() }
    fn arg(self) -> f64 { self.im.atan2(self.re) }
    fn exp_i(theta: f64) -> Self { Self { re: theta.cos(), im: theta.sin() } }
}

// Lower-band normalized eigenstate of H(kx, ky) = dx*sx + dy*sy + dz*sz
// where dx = sin(kx), dy = sin(ky), dz = m + cos(kx) + cos(ky)
fn lower_band_state(kx: f64, ky: f64, m: f64, gauge_phase: f64) -> ([C64; 2], f64) {
    let dx = kx.sin();
    let dy = ky.sin();
    let dz = m + kx.cos() + ky.cos();
    let d = (dx * dx + dy * dy + dz * dz).sqrt();
    // Choose numerically stable chart based on sign of dz
    let (v0, v1) = if dz >= 0.0 {
        // (-dx + i*dy, d + dz) normalized
        let a = C64::new(-dx, dy);
        let b = C64::new(d + dz, 0.0);
        let n = (a.norm().powi(2) + b.norm().powi(2)).sqrt();
        (C64::new(a.re / n, a.im / n), C64::new(b.re / n, b.im / n))
    } else {
        // (d - dz, -dx - i*dy) normalized
        let a = C64::new(d - dz, 0.0);
        let b = C64::new(-dx, -dy);
        let n = (a.norm().powi(2) + b.norm().powi(2)).sqrt();
        (C64::new(a.re / n, a.im / n), C64::new(b.re / n, b.im / n))
    };
    let g = C64::exp_i(gauge_phase);
    ([v0.mul(g), v1.mul(g)], 2.0 * d) // spectral gap = 2*|d|
}

fn inner(a: [C64; 2], b: [C64; 2]) -> C64 {
    a[0].conj().mul(b[0]).add(a[1].conj().mul(b[1]))
}

// Deterministic pseudo-random gauge phase on N x N grid
fn gauge_angle(ix: usize, iy: usize, seed: u64) -> f64 {
    if seed == 0 { return 0.0; }
    let x = ((ix as u64).wrapping_mul(6364136223846793005)
        ^ (iy as u64).wrapping_mul(1442695040888963407)
        ^ seed.wrapping_mul(0x9e3779b97f4a7c15))
        .wrapping_add(1);
    let frac = ((x >> 11) as f64) / ((1u64 << 53) as f64);
    2.0 * PI * frac
}

fn fhs_chern_number(m: f64, n: usize, gauge_seed: u64) -> (f64, f64) {
    let mut states = vec![vec![[C64::new(0.0, 0.0); 2]; n]; n];
    let mut min_gap = f64::INFINITY;
    for ix in 0..n {
        let kx = -PI + 2.0 * PI * (ix as f64) / (n as f64);
        for iy in 0..n {
            let ky = -PI + 2.0 * PI * (iy as f64) / (n as f64);
            let (st, gap) = lower_band_state(kx, ky, m, gauge_angle(ix, iy, gauge_seed));
            states[ix][iy] = st;
            if gap < min_gap { min_gap = gap; }
        }
    }
    let mut total_flux = 0.0_f64;
    for ix in 0..n {
        let ix1 = (ix + 1) % n;
        for iy in 0..n {
            let iy1 = (iy + 1) % n;
            let u1 = inner(states[ix][iy], states[ix1][iy]);
            let u2 = inner(states[ix1][iy], states[ix1][iy1]);
            let u3 = inner(states[ix1][iy1], states[ix][iy1]);
            let u4 = inner(states[ix][iy1], states[ix][iy]);
            let plaq = u1.mul(u2).mul(u3).mul(u4);
            total_flux += plaq.arg();
        }
    }
    (total_flux / (2.0 * PI), min_gap)
}

fn main() {
    let n = 32usize;

    // 1. Exact QWZ topological phases:
    //    m = -1.0 -> C1 = +1 (topological Chern insulator), gap = 2.0
    //    m = +1.0 -> C1 = -1 (inverted Chern insulator), gap = 2.0
    //    m = +3.0 -> C1 =  0 (trivial band insulator), gap = 2.0
    let (c_neg1, gap_neg1) = fhs_chern_number(-1.0, n, 0);
    let (c_pos1, gap_pos1) = fhs_chern_number( 1.0, n, 0);
    let (c_triv, gap_triv) = fhs_chern_number( 3.0, n, 0);

    // 2. Exact U(1) local gauge invariance under random site-dependent phases e^{i chi(k)}
    let (c_neg1_gauged, _) = fhs_chern_number(-1.0, n, 42);
    let gauge_inv_err = (c_neg1 - c_neg1_gauged).abs();

    // 3. HONEST FAILURE WALL A: Gap-closing topological phase transition at m = 0
    //    At m = 0, spectral gap closes to EXACT 0 at Dirac points (0, pi) and (pi, 0),
    //    and C1 jumps discontinuously by Delta C1 = -2 across m = -0.1 -> m = +0.1!
    let (_, gap_critical) = fhs_chern_number(0.0, n, 0);
    let (c_minus_eps, _) = fhs_chern_number(-0.1, n, 0);
    let (c_plus_eps, _) = fhs_chern_number( 0.1, n, 0);
    let jump_delta_c = c_plus_eps - c_minus_eps; // exact -2.0!

    // 4. HONEST FAILURE WALL B: Naive non-gauge-invariant Berry connection sum fails under random gauge
    //    Summing raw Im(<psi(k) | psi(k+dk) - psi(k)>) across a closed loop depends on random phase jumps!
    let mut naive_no_gauge = 0.0_f64;
    let mut naive_with_gauge = 0.0_f64;
    for ix in 0..n {
        let kx0 = -PI + 2.0 * PI * (ix as f64) / (n as f64);
        let kx1 = -PI + 2.0 * PI * (((ix + 1) % n) as f64) / (n as f64);
        let (a0, _) = lower_band_state(kx0, 0.5, -1.0, 0.0);
        let (a1, _) = lower_band_state(kx1, 0.5, -1.0, 0.0);
        naive_no_gauge += inner(a0, a1).im;
        let (b0, _) = lower_band_state(kx0, 0.5, -1.0, gauge_angle(ix, 3, 42));
        let (b1, _) = lower_band_state(kx1, 0.5, -1.0, gauge_angle((ix + 1) % n, 3, 42));
        naive_with_gauge += inner(b0, b1).im;
    }
    let naive_gauge_drift = (naive_with_gauge - naive_no_gauge).abs();

    println!("=== FHS DISCRETE BERRY CURVATURE & CHERN NUMBER ORACLE ===");
    println!("m=-1: C1 = {:.15}, gap = {:.6}, err = {:.3e}", c_neg1, gap_neg1, (c_neg1 + 1.0).abs());
    println!("m=+1: C1 = {:.15}, gap = {:.6}, err = {:.3e}", c_pos1, gap_pos1, (c_pos1 - 1.0).abs());
    println!("m=+3: C1 = {:.15}, gap = {:.6}, err = {:.3e}", c_triv, gap_triv, c_triv.abs());
    println!("gauge_inv_err = {:.3e} (random U(1) local phases across {}x{} BZ)", gauge_inv_err, n, n);
    println!("wall_critical_gap(m=0) = {:.3e}, C(-0.1)={:.6}, C(+0.1)={:.6}, jump={:.6}",
             gap_critical, c_minus_eps, c_plus_eps, jump_delta_c);
    println!("wall_naive_gauge_drift = {:.6} (non-gauge-invariant connection fails)", naive_gauge_drift);

    assert!((c_neg1 + 1.0).abs() < 1.0e-12, "m=-1 lower-band Chern != -1");
    assert!((c_pos1 - 1.0).abs() < 1.0e-12, "m=+1 lower-band Chern != +1");
    assert!(c_triv.abs() < 1.0e-12, "m=+3 Chern != 0");
    assert!(gauge_inv_err < 1.0e-12, "FHS U(1) gauge invariance failed");
    assert!(gap_critical < 1.0e-12, "Dirac gap must close at m=0");
    assert!((jump_delta_c - 2.0).abs() < 1.0e-12, "Chern jump at m=0 must equal +2");
    assert!(naive_gauge_drift > 0.5, "Naive connection must fail under local gauge shift");
    println!("ALL FHS BERRY CURVATURE & CHERN TRANSITION WALL CHECKS PASSED");
}
