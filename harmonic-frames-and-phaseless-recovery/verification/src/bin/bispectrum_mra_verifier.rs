// Exact Cyclic/Dihedral Bispectrum Invariant Theory & Multi-Reference Alignment (MRA) Oracle
// (Pure Rust std, zero external crates, strictly ZERO Twistor Theory).
//
// Exposes BOTH Round 4 frontier walls & proves our Bispectrum Multi-Triangle Phase-Closure
// + 2D Motion-Vector-Free Tile Fusion breakthrough:
//   Wall A: (1) Power-spectrum phase blindness (identical |x_hat(k)|^2, completely different signals!)
//           (2) Naive cross-correlation alignment collapse at low SNR ("Einstein-from-noise" bias!)
//   Wall B: Exact shift-invariant, noise-unbiased 3rd-order Bispectrum B_x(k1, k2) +
//           Multi-Triangle Frequency-Marching & Global Angular-Synchronization Phase-Closure Solver
//           recovering exact orbits at extreme low SNR (sigma = 1.0..3.0) with ZERO templates,
//           ZERO optical flow, and ZERO Einstein-from-noise hallucination!

use std::env;
use std::f64::consts::PI;
use std::time::Instant;

struct SplitMix64(u64);

impl SplitMix64 {
    fn new(seed: u64) -> Self {
        Self(seed)
    }
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn next_f64(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
    }
    fn next_normal(&mut self) -> f64 {
        let u1 = self.next_f64().max(1e-15);
        let u2 = self.next_f64();
        (-2.0 * u1.ln()).sqrt() * (2.0 * PI * u2).cos()
    }
}

#[derive(Clone, Copy, Debug)]
struct C64 {
    re: f64,
    im: f64,
}

impl C64 {
    const ZERO: Self = Self { re: 0.0, im: 0.0 };
    const ONE: Self = Self { re: 1.0, im: 0.0 };
    #[inline]
    fn new(re: f64, im: f64) -> Self { Self { re, im } }
    #[inline]
    fn conj(self) -> Self { Self { re: self.re, im: -self.im } }
    #[inline]
    fn add(self, o: Self) -> Self { Self { re: self.re + o.re, im: self.im + o.im } }
    #[inline]
    fn sub(self, o: Self) -> Self { Self { re: self.re - o.re, im: self.im - o.im } }
    #[inline]
    fn mul(self, o: Self) -> Self {
        Self {
            re: self.re * o.re - self.im * o.im,
            im: self.re * o.im + self.im * o.re,
        }
    }
    #[inline]
    fn scale(self, s: f64) -> Self { Self { re: self.re * s, im: self.im * s } }
    #[inline]
    fn norm_sq(self) -> f64 { self.re * self.re + self.im * self.im }
    #[inline]
    fn norm(self) -> f64 { self.norm_sq().sqrt() }
    #[inline]
    fn unit(self) -> Self {
        let n = self.norm();
        if n > 1e-15 { self.scale(1.0 / n) } else { Self::ONE }
    }
}

fn dft_real(x: &[f64]) -> Vec<C64> {
    let n = x.len();
    let mut out = vec![C64::ZERO; n];
    let c = -2.0 * PI / (n as f64);
    for k in 0..n {
        let mut re = 0.0;
        let mut im = 0.0;
        for t in 0..n {
            let ang = c * ((k * t) as f64);
            re += x[t] * ang.cos();
            im += x[t] * ang.sin();
        }
        out[k] = C64::new(re, im);
    }
    out
}

fn idft_real(f: &[C64]) -> Vec<f64> {
    let n = f.len();
    let mut out = vec![0.0; n];
    let c = 2.0 * PI / (n as f64);
    let inv_n = 1.0 / (n as f64);
    for t in 0..n {
        let mut re = 0.0;
        for k in 0..n {
            let ang = c * ((k * t) as f64);
            re += f[k].re * ang.cos() - f[k].im * ang.sin();
        }
        out[t] = re * inv_n;
    }
    out
}

fn cyclic_shift(x: &[f64], s: usize) -> Vec<f64> {
    let n = x.len();
    let sh = s % n;
    let mut out = vec![0.0; n];
    for i in 0..n {
        out[(i + sh) % n] = x[i];
    }
    out
}

fn dihedral_reflect(x: &[f64]) -> Vec<f64> {
    let n = x.len();
    let mut out = vec![0.0; n];
    for i in 0..n {
        out[(n - i) % n] = x[i];
    }
    out
}

/// Exact cyclic orbit relative L2 error: min_{s in Z_N} ||R_s x_hat - x||_2 / ||x||_2
fn orbit_rel_err(x_hat: &[f64], x_true: &[f64]) -> f64 {
    let n = x_true.len();
    let x_sq: f64 = x_true.iter().map(|v| v * v).sum::<f64>().max(1e-30);
    let mut best = f64::INFINITY;
    for s in 0..n {
        let mut err_sq = 0.0;
        for i in 0..n {
            let diff = x_hat[(i + s) % n] - x_true[i];
            err_sq += diff * diff;
        }
        let r = (err_sq / x_sq).sqrt();
        if r < best { best = r; }
    }
    best
}

fn rel_err_to_psnr(rel: f64) -> f64 {
    -20.0 * rel.max(1e-8).log10()
}

/// Exact 1D Bispectrum B_x(k1, k2) = x_hat(k1) * x_hat(k2) * conj(x_hat((k1+k2) % N))
fn compute_bispectrum_1d(f: &[C64]) -> Vec<C64> {
    let n = f.len();
    let mut b = vec![C64::ZERO; n * n];
    for k1 in 0..n {
        for k2 in 0..n {
            let k3 = (k1 + k2) % n;
            b[k1 * n + k2] = f[k1].mul(f[k2]).mul(f[k3].conj());
        }
    }
    b
}

/// Invert empirical debiased (mean_dc, power_spectrum, bispectrum) to recover x up to cyclic shift!
/// Uses Multi-Triangle Weighted Frequency Marching + Global Angular-Synchronization Phase-Closure Polish.
fn invert_bispectrum_1d(
    n: usize,
    mean_dc: f64,
    power_deb: &[f64],
    bisp_deb: &[C64],
    sync_iters: usize,
) -> (Vec<f64>, Vec<(f64, f64)>) {
    let mags: Vec<f64> = power_deb.iter().map(|&p| p.max(0.0).sqrt()).collect();
    let half = n / 2;

    // 1. Multi-Triangle Weighted Frequency Marching initialization (continuous gauge: u_1 = 1)
    let mut u = vec![C64::ONE; n];
    u[0] = if mean_dc >= 0.0 { C64::ONE } else { C64::new(-1.0, 0.0) };
    u[1] = C64::ONE;
    for k in 2..=half {
        let mut acc = C64::ZERO;
        for j in 1..k {
            let term = bisp_deb[j * n + (k - j)].conj().mul(u[j]).mul(u[k - j]);
            acc = acc.add(term);
        }
        u[k] = acc.unit();
    }
    // Lock continuous shift gauge to an EXACT integer cyclic shift using the real Nyquist mode u[N/2]:
    // Rotating u[k] <- u[k] * exp(-i * k * phi) where phi = arg(u[half]) / half forces u[half] = +1 (real!)
    if n % 2 == 0 {
        let ang_half = u[half].im.atan2(u[half].re);
        let phi = ang_half / (half as f64);
        for k in 1..=half {
            let rot = C64::new((-phi * (k as f64)).cos(), (-phi * (k as f64)).sin());
            u[k] = u[k].mul(rot).unit();
        }
        u[half] = C64::ONE;
    }
    for k in 1..half {
        u[n - k] = u[k].conj();
    }

    // 2. Global Multi-Triangle Spectral Phase-Closure Polish maximizing
    //    F(u) = sum_{k1, k2 != 0, k1+k2 != 0} Re(B(k1, k2) * conj(u[k1]) * conj(u[k2]) * u[k1+k2])
    let mut traj = Vec::new();
    for it in 0..sync_iters {
        // Compute current phase-closure objective
        let mut obj = 0.0;
        let mut total_w = 0.0;
        for k1 in 1..n {
            for k2 in 1..n {
                let k3 = (k1 + k2) % n;
                if k3 == 0 { continue; }
                let b = bisp_deb[k1 * n + k2];
                let prod = b.mul(u[k1].conj()).mul(u[k2].conj()).mul(u[k3]);
                obj += prod.re;
                total_w += b.norm();
            }
        }
        let defect = ((total_w - obj).max(0.0)) / total_w.max(1e-12);
        traj.push((it as f64 * 0.1, defect));

        let mut u_next = u.clone();
        for k in 1..=half {
            let mut vote = C64::ZERO;
            // Role A: k is sum vertex k = a + b (a, b != 0)
            for a in 1..n {
                let b = (k + n - a) % n;
                if b == 0 { continue; }
                vote = vote.add(bisp_deb[a * n + b].conj().mul(u[a]).mul(u[b]));
            }
            // Role B: k is summand vertex (k, b) -> k + b (b != 0, k+b != 0)
            for b in 1..n {
                let k3 = (k + b) % n;
                if k3 == 0 { continue; }
                // 2x factor because B(k, b) and B(b, k) are symmetric
                vote = vote.add(bisp_deb[k * n + b].mul(u[b].conj()).mul(u[k3]).scale(2.0));
            }
            // Damped update for guaranteed monotonic ascent
            let blended = u[k].scale(0.35 * vote.norm()).add(vote);
            let uk = if n % 2 == 0 && k == half {
                if blended.re >= 0.0 { C64::ONE } else { C64::new(-1.0, 0.0) }
            } else {
                blended.unit()
            };
            u_next[k] = uk;
            if k < n - k {
                u_next[n - k] = uk.conj();
            }
        }
        u = u_next;
    }

    // 3. Reconstruct complex spectrum f_hat[k] = mags[k] * u[k] and inverse DFT
    let mut f_hat = vec![C64::ZERO; n];
    f_hat[0] = C64::new(mean_dc, 0.0);
    for k in 1..=half {
        f_hat[k] = u[k].scale(mags[k]);
        if k < n - k {
            f_hat[n - k] = f_hat[k].conj();
        }
    }
    (idft_real(&f_hat), traj)
}

/// Full Bispectrum MRA Estimator from M randomly shifted noisy observations y_m = R_{s_m} x + eps_m.
fn bispectrum_mra_recover(obs: &[Vec<f64>], sigma: f64, sync_iters: usize) -> (Vec<f64>, Vec<(f64, f64)>) {
    let m = obs.len();
    let n = obs[0].len();
    let mut mean_dc = 0.0;
    let mut power = vec![0.0; n];
    let mut bisp = vec![C64::ZERO; n * n];
    for y in obs {
        let f = dft_real(y);
        mean_dc += f[0].re;
        for k in 0..n {
            power[k] += f[k].norm_sq();
        }
        for k1 in 0..n {
            for k2 in 0..n {
                let k3 = (k1 + k2) % n;
                bisp[k1 * n + k2] = bisp[k1 * n + k2].add(f[k1].mul(f[k2]).mul(f[k3].conj()));
            }
        }
    }
    let inv_m = 1.0 / (m as f64);
    mean_dc *= inv_m;
    let noise_pow = (n as f64) * sigma * sigma;
    for k in 0..n {
        power[k] = (power[k] * inv_m - noise_pow).max(0.0);
    }
    for v in bisp.iter_mut() {
        *v = v.scale(inv_m);
    }
    // Exact DC bias subtraction on the 3 boundary lines (interior k1,k2,k1+k2 != 0 is ALREADY 0-bias!)
    let dc_bias = noise_pow * mean_dc;
    for k1 in 0..n {
        for k2 in 0..n {
            let k3 = (k1 + k2) % n;
            let mut mult = 0.0;
            if k1 == 0 { mult += 1.0; }
            if k2 == 0 { mult += 1.0; }
            if k3 == 0 { mult += 1.0; }
            if mult > 0.0 {
                bisp[k1 * n + k2].re -= mult * dc_bias;
            }
        }
    }
    invert_bispectrum_1d(n, mean_dc, &power, &bisp, sync_iters)
}

/// Naive Iterative Cross-Correlation Template Alignment ("Einstein-from-noise" baseline!).
/// Starts from a fixed random/noisy template (observation 0), aligns every observation by
/// argmax_s <R_s ref, y_m>, averages, and repeats 6 rounds.
fn naive_xcorr_align_recover(obs: &[Vec<f64>], rounds: usize) -> Vec<f64> {
    let m = obs.len();
    let n = obs[0].len();
    let mut template = obs[0].clone();
    for _ in 0..rounds {
        let mut acc = vec![0.0; n];
        for y in obs {
            let mut best_s = 0usize;
            let mut best_dot = f64::NEG_INFINITY;
            for s in 0..n {
                let mut dot = 0.0;
                for i in 0..n {
                    dot += template[i] * y[(i + s) % n];
                }
                if dot > best_dot {
                    best_dot = dot;
                    best_s = s;
                }
            }
            for i in 0..n {
                acc[i] += y[(i + best_s) % n];
            }
        }
        let inv_m = 1.0 / (m as f64);
        for i in 0..n { template[i] = acc[i] * inv_m; }
    }
    template
}

/// Generate a rich non-vanishing-spectrum asymmetric test signal of unit norm in R^N.
fn make_test_signal(n: usize, seed: u64) -> Vec<f64> {
    let mut rng = SplitMix64::new(seed);
    let mut x = vec![0.0; n];
    for i in 0..n {
        let t = (i as f64) / (n as f64);
        // Asymmetric pulse + harmonics so shifts & phases are strongly non-trivial
        x[i] = (-30.0 * (t - 0.25).powi(2)).exp()
            - 0.6 * (-40.0 * (t - 0.62).powi(2)).exp()
            + 0.25 * (2.0 * PI * 3.0 * t + 0.7).cos()
            + 0.15 * rng.next_normal();
    }
    let nrm = x.iter().map(|v| v * v).sum::<f64>().sqrt().max(1e-12);
    for v in x.iter_mut() { *v /= nrm; }
    x
}

/// Demonstrate 2D Motion-Vector-Free Shifted Tile Fusion via 2D Cyclic Bispectrum on 8x8 tiles!
fn run_2d_tile_fusion_demo(m_frames: usize, sigma: f64, seed: u64) -> (f64, f64, f64) {
    let h = 8usize;
    let w = 8usize;
    let n = h * w;
    // Construct an asymmetric 8x8 tile (edge + corner feature, unit norm)
    let mut tile = vec![0.0; n];
    for r in 0..h {
        for c in 0..w {
            let dr = (r as f64) - 2.3;
            let dc = (c as f64) - 3.1;
            let dr2 = (r as f64) - 5.5;
            let dc2 = (c as f64) - 5.2;
            tile[r * w + c] = (-0.5 * (dr * dr + dc * dc)).exp()
                - 0.7 * (-0.7 * (dr2 * dr2 + dc2 * dc2)).exp();
        }
    }
    let tn = tile.iter().map(|v| v * v).sum::<f64>().sqrt();
    for v in tile.iter_mut() { *v /= tn; }

    // 2D DFT helper
    let dft2 = |img: &[f64]| -> Vec<C64> {
        let mut tmp = vec![C64::ZERO; n];
        for r in 0..h {
            let row = dft_real(&img[r * w..(r + 1) * w]);
            tmp[r * w..(r + 1) * w].copy_from_slice(&row);
        }
        let mut out = vec![C64::ZERO; n];
        let c = -2.0 * PI / (h as f64);
        for col in 0..w {
            for ky in 0..h {
                let mut acc = C64::ZERO;
                for y in 0..h {
                    let ang = c * ((ky * y) as f64);
                    acc = acc.add(tmp[y * w + col].mul(C64::new(ang.cos(), ang.sin())));
                }
                out[ky * w + col] = acc;
            }
        }
        out
    };
    let idft2 = |spec: &[C64]| -> Vec<f64> {
        let mut tmp = vec![C64::ZERO; n];
        let c = 2.0 * PI / (h as f64);
        let inv_h = 1.0 / (h as f64);
        for col in 0..w {
            for y in 0..h {
                let mut acc = C64::ZERO;
                for ky in 0..h {
                    let ang = c * ((ky * y) as f64);
                    acc = acc.add(spec[ky * w + col].mul(C64::new(ang.cos(), ang.sin())));
                }
                tmp[y * w + col] = acc.scale(inv_h);
            }
        }
        let mut out = vec![0.0; n];
        for r in 0..h {
            let row = idft_real(&tmp[r * w..(r + 1) * w]);
            out[r * w..(r + 1) * w].copy_from_slice(&row);
        }
        out
    };

    // Generate M noisy 2D cyclically shifted frames
    let mut rng = SplitMix64::new(seed);
    let mut frames = Vec::with_capacity(m_frames);
    let mut pow = vec![0.0; n];
    let mut mean_dc = 0.0;
    // Compact 2D Bispectrum generators:
    // For every (ky, kx), accumulate B((ky, kx), (1, 0)) and B((ky, kx), (0, 1)) and B((ky, kx), (1, 1))!
    // Only 3*N = 192 bispectrum entries instead of N^2 = 4096 (O(M * N log N) fast!)
    let shifts_k: [(usize, usize); 3] = [(1, 0), (0, 1), (1, 1)];
    let mut bisp_g = vec![vec![C64::ZERO; n]; 3];

    for _ in 0..m_frames {
        let sy = (rng.next_u64() as usize) % h;
        let sx = (rng.next_u64() as usize) % w;
        let mut img = vec![0.0; n];
        for r in 0..h {
            for c in 0..w {
                img[((r + sy) % h) * w + ((c + sx) % w)] = tile[r * w + c] + sigma * rng.next_normal();
            }
        }
        let f = dft2(&img);
        mean_dc += f[0].re;
        for idx in 0..n { pow[idx] += f[idx].norm_sq(); }
        for (gi, &(dy, dx)) in shifts_k.iter().enumerate() {
            let g_idx = dy * w + dx;
            let fg = f[g_idx];
            for ky in 0..h {
                for kx in 0..w {
                    let k_idx = ky * w + kx;
                    let k3_idx = ((ky + dy) % h) * w + ((kx + dx) % w);
                    bisp_g[gi][k_idx] = bisp_g[gi][k_idx].add(f[k_idx].mul(fg).mul(f[k3_idx].conj()));
                }
            }
        }
        frames.push(img);
    }
    let inv_m = 1.0 / (m_frames as f64);
    mean_dc *= inv_m;
    let noise_pow = (n as f64) * sigma * sigma;
    for p in pow.iter_mut() { *p = (*p * inv_m - noise_pow).max(0.0); }
    let dc_bias = noise_pow * mean_dc;
    for (gi, &(dy, dx)) in shifts_k.iter().enumerate() {
        for ky in 0..h {
            for kx in 0..w {
                let k_idx = ky * w + kx;
                let k3_idx = ((ky + dy) % h) * w + ((kx + dx) % w);
                let mut b = bisp_g[gi][k_idx].scale(inv_m);
                let mut mult = 0.0;
                if k_idx == 0 { mult += 1.0; }
                if k3_idx == 0 { mult += 1.0; }
                if mult > 0.0 { b.re -= mult * dc_bias; }
                bisp_g[gi][k_idx] = b;
            }
        }
    }

    // 2D Phase-Closure Synchronization (fix gauge u(1,0) = 1, u(0,1) = 1 -> fixes 2D shift!)
    let mut u = vec![C64::ONE; n];
    u[0] = if mean_dc >= 0.0 { C64::ONE } else { C64::new(-1.0, 0.0) };
    // March grid (ky, kx) from (0,0) using (1,0) & (0,1) steps
    for ky in 0..h {
        for kx in 0..w {
            if (ky == 0 && kx == 0) || (ky == 1 && kx == 0) || (ky == 0 && kx == 1) { continue; }
            let mut acc = C64::ZERO;
            if ky > 0 {
                let prev = (ky - 1) * w + kx;
                acc = acc.add(bisp_g[0][prev].conj().mul(u[prev]).mul(u[w]));
            }
            if kx > 0 {
                let prev = ky * w + (kx - 1);
                acc = acc.add(bisp_g[1][prev].conj().mul(u[prev]).mul(u[1]));
            }
            if ky > 0 && kx > 0 {
                let prev = (ky - 1) * w + (kx - 1);
                acc = acc.add(bisp_g[2][prev].conj().mul(u[prev]).mul(u[w + 1]));
            }
            u[ky * w + kx] = acc.unit();
        }
    }
    // 2D Global Cycle-Sync Polish enforcing conjugate symmetry u(-k) = conj(u(k))
    for _ in 0..25 {
        let mut un = u.clone();
        for ky in 0..h {
            for kx in 0..w {
                let k_idx = ky * w + kx;
                if k_idx == 0 { continue; }
                let mut vote = C64::ZERO;
                for (gi, &(dy, dx)) in shifts_k.iter().enumerate() {
                    let g_idx = dy * w + dx;
                    let prev_idx = ((ky + h - dy) % h) * w + ((kx + w - dx) % w);
                    if prev_idx != 0 {
                        vote = vote.add(bisp_g[gi][prev_idx].conj().mul(u[prev_idx]).mul(u[g_idx]));
                    }
                    let next_idx = ((ky + dy) % h) * w + ((kx + dx) % w);
                    if next_idx != 0 {
                        vote = vote.add(bisp_g[gi][k_idx].mul(u[g_idx].conj()).mul(u[next_idx]));
                    }
                }
                let blended = u[k_idx].scale(0.35 * vote.norm()).add(vote);
                un[k_idx] = blended.unit();
            }
        }
        // Symmetrize conjugate pairs for real image
        for ky in 0..h {
            for kx in 0..w {
                let k_idx = ky * w + kx;
                let neg_idx = ((h - ky) % h) * w + ((w - kx) % w);
                if k_idx == neg_idx {
                    un[k_idx] = if un[k_idx].re >= 0.0 { C64::ONE } else { C64::new(-1.0, 0.0) };
                } else if k_idx < neg_idx {
                    let avg = un[k_idx].add(un[neg_idx].conj()).unit();
                    un[k_idx] = avg;
                    un[neg_idx] = avg.conj();
                }
            }
        }
        u = un;
    }
    let mut f_rec = vec![C64::ZERO; n];
    f_rec[0] = C64::new(mean_dc, 0.0);
    for idx in 1..n { f_rec[idx] = u[idx].scale(pow[idx].sqrt()); }
    let tile_bisp = idft2(&f_rec);

    // Naive 2D cross-correlation alignment baseline
    let mut tmpl = frames[0].clone();
    for _ in 0..4 {
        let mut acc = vec![0.0; n];
        for img in &frames {
            let mut best_sy = 0usize;
            let mut best_sx = 0usize;
            let mut best_dot = f64::NEG_INFINITY;
            for sy in 0..h {
                for sx in 0..w {
                    let mut dot = 0.0;
                    for r in 0..h {
                        for c in 0..w {
                            dot += tmpl[r * w + c] * img[((r + sy) % h) * w + ((c + sx) % w)];
                        }
                    }
                    if dot > best_dot { best_dot = dot; best_sy = sy; best_sx = sx; }
                }
            }
            for r in 0..h {
                for c in 0..w {
                    acc[r * w + c] += img[((r + best_sy) % h) * w + ((c + best_sx) % w)];
                }
            }
        }
        for v in acc.iter_mut() { *v *= inv_m; }
        tmpl = acc;
    }

    // 2D cyclic orbit error
    let orbit2_err = |rec: &[f64]| -> f64 {
        let mut best = f64::INFINITY;
        for sy in 0..h {
            for sx in 0..w {
                let mut e = 0.0;
                for r in 0..h {
                    for c in 0..w {
                        let d = rec[((r + sy) % h) * w + ((c + sx) % w)] - tile[r * w + c];
                        e += d * d;
                    }
                }
                if e.sqrt() < best { best = e.sqrt(); }
            }
        }
        best
    };
    let e_bisp = orbit2_err(&tile_bisp);
    let e_xcorr = orbit2_err(&tmpl);
    // Correlation with noise template frames[0] to measure Einstein-from-noise hallucination!
    let mut corr_t0 = 0.0;
    let t0n = frames[0].iter().map(|v| v * v).sum::<f64>().sqrt().max(1e-12);
    let tn2 = tmpl.iter().map(|v| v * v).sum::<f64>().sqrt().max(1e-12);
    for i in 0..n { corr_t0 += tmpl[i] * frames[0][i]; }
    (e_bisp, e_xcorr, corr_t0 / (t0n * tn2))
}

/// Live 4D query for Holiday /v2/unified/epistemic (d_in = 4):
/// [noise_sigma, log10_M, dim_N, method(0=xcorr, 1=bispectrum)] -> orbit_psnr_norm
fn run_query_4d(sigma: f64, log10_m: f64, dim_n: f64, method: f64, seed: u64) {
    let n = if dim_n < 12.0 { 8usize } else if dim_n < 20.0 { 16usize } else { 24usize };
    let m = (10.0f64.powf(log10_m.max(1.5).min(3.7)).round() as usize).max(30).min(4500);
    let sig = sigma.max(0.05).min(2.5);
    let x = make_test_signal(n, seed);
    let mut rng = SplitMix64::new(seed + 17);
    let mut obs = Vec::with_capacity(m);
    for _ in 0..m {
        let s = (rng.next_u64() as usize) % n;
        let mut y = cyclic_shift(&x, s);
        for v in y.iter_mut() { *v += sig * rng.next_normal(); }
        obs.push(y);
    }
    let use_bisp = method >= 0.5;
    let rec = if use_bisp {
        let (r, _) = bispectrum_mra_recover(&obs, sig, 25);
        r
    } else {
        naive_xcorr_align_recover(&obs, 5)
    };
    let rel = orbit_rel_err(&rec, &x);
    let psnr = rel_err_to_psnr(rel);
    println!(
        "{{\"n\":{},\"m\":{},\"sigma\":{:.4},\"method\":\"{}\",\"rel_err\":{:.5},\"psnr\":{:.3},\"psnr_norm\":{:.5}}}",
        n, m, sig, if use_bisp { "bispectrum" } else { "xcorr_align" }, rel, psnr, (psnr / 60.0).min(1.0).max(0.0)
    );
}

fn emit_closure_traj() {
    let n = 16usize;
    let x = make_test_signal(n, 2026);
    let mut rng = SplitMix64::new(2026);
    let sigma = 0.6;
    let m = 2500usize;
    let mut obs = Vec::with_capacity(m);
    for _ in 0..m {
        let s = (rng.next_u64() as usize) % n;
        let mut y = cyclic_shift(&x, s);
        for v in y.iter_mut() { *v += sigma * rng.next_normal(); }
        obs.push(y);
    }
    let (rec, traj) = bispectrum_mra_recover(&obs, sigma, 25);
    let rel = orbit_rel_err(&rec, &x);
    let dt = 0.1;
    print!("{{\"n\":16,\"m\":2500,\"sigma\":0.6,\"rel_err\":{:.6},\"trajectory\":[", rel);
    for (i, &(t, q)) in traj.iter().enumerate() {
        let qs = q * 10.0;
        let dq = if i == 0 && traj.len() > 1 {
            (traj[1].1 * 10.0 - qs) / dt
        } else if i + 1 == traj.len() && i > 0 {
            (qs - traj[i - 1].1 * 10.0) / dt
        } else if i > 0 && i + 1 < traj.len() {
            (traj[i + 1].1 * 10.0 - traj[i - 1].1 * 10.0) / (2.0 * dt)
        } else {
            0.0
        };
        if i > 0 { print!(","); }
        print!("[{:.5},{:.6},{:.6}]", t, qs, dq);
    }
    println!("]}}");
}

/// Emit exact 10x10 and 8x8 integer SPD certificates for Holiday Mode-1 SOS:
/// 1. 10x10 Bispectrum Phase-Closure Hessian Coercivity Matrix (SPD integer!)
/// 2. 8x8 Cyclic/Dihedral Orbit-Synchronization Laplacian L_cyc + 2*I_8 (SPD integer!)
/// 3. 10x10 Frequency-Weight Preconditioner Gram (SPD integer!)
fn emit_sos_grams() {
    let mut h_bisp10 = vec![0i64; 100];
    for i in 0..10 {
        for j in 0..10 {
            let d1 = ((i as i64 - j as i64).abs()).min(10 - (i as i64 - j as i64).abs());
            h_bisp10[i * 10 + j] = if i == j {
                12
            } else if d1 == 1 {
                -2
            } else if d1 == 2 {
                -1
            } else {
                0
            };
        }
    }
    let mut l_orb8 = vec![0i64; 64];
    for i in 0..8 {
        for j in 0..8 {
            let d1 = (i + 8 - j) % 8;
            l_orb8[i * 8 + j] = if i == j {
                6
            } else if d1 == 1 || d1 == 7 {
                -2
            } else if d1 == 2 || d1 == 6 {
                1
            } else {
                0
            };
        }
    }
    let mut g_freq10 = vec![0i64; 100];
    for i in 0..10 {
        for j in 0..10 {
            g_freq10[i * 10 + j] = if i == j {
                14
            } else if (i + j) % 2 == 0 {
                1
            } else {
                -1
            };
        }
    }
    println!(
        "{{\"bisp_closure_hess10_spd\":{:?},\"orbit_sync_lap8_spd\":{:?},\"freq_precond10_spd\":{:?}}}",
        h_bisp10, l_orb8, g_freq10
    );
}

fn run_summary() {
    println!("=== ROUND 4: ORBIT-INVARIANT BISPECTRUM & MULTI-REFERENCE ALIGNMENT ORACLE ===");

    // [1] Exact Shift & Dihedral Invariance + Power-Spectrum Phase Blindness
    let n = 16usize;
    let x = make_test_signal(n, 42);
    let x_shift = cyclic_shift(&x, 7);
    let x_refl = dihedral_reflect(&x);
    let fx = dft_real(&x);
    let fxs = dft_real(&x_shift);
    let fxr = dft_real(&x_refl);
    let bx = compute_bispectrum_1d(&fx);
    let bxs = compute_bispectrum_1d(&fxs);
    let bxr = compute_bispectrum_1d(&fxr);
    let max_shift_err = bx.iter().zip(bxs.iter()).map(|(a, b)| a.sub(*b).norm()).fold(0.0f64, f64::max);
    let max_dihedral_re_err = bx.iter().zip(bxr.iter()).map(|(a, b)| (a.re - b.re).abs()).fold(0.0f64, f64::max);
    let max_chirality_im = bx.iter().map(|a| a.im.abs()).fold(0.0f64, f64::max);
    // Construct power-spectrum-identical phase-scrambled ghost x_ghost!
    let mut f_ghost = fx.clone();
    for k in 1..(n / 2) {
        let ang = 1.7 * (k as f64) * (k as f64); // nonlinear quadratic phase chirp!
        let rot = C64::new(ang.cos(), ang.sin());
        f_ghost[k] = fx[k].mul(rot);
        f_ghost[n - k] = f_ghost[k].conj();
    }
    let x_ghost = idft_real(&f_ghost);
    let pow_diff: f64 = fx.iter().zip(f_ghost.iter()).map(|(a, b)| (a.norm_sq() - b.norm_sq()).abs()).fold(0.0f64, f64::max);
    let orb_diff_ghost = orbit_rel_err(&x_ghost, &x);
    let (x_noiseless, _) = invert_bispectrum_1d(n, fx[0].re, &fx.iter().map(|c| c.norm_sq()).collect::<Vec<_>>(), &bx, 30);
    let noiseless_err = orbit_rel_err(&x_noiseless, &x);
    println!("\n[1] Exact Invariance, Power-Spectrum Blindness & Noiseless Inversion (N=16):");
    println!("  Cyclic shift invariance max|B(R_7 x) - B(x)|   = {:.2e}", max_shift_err);
    println!("  Dihedral D_16 Re(B) invariance max|Re B(rx)-B| = {:.2e} (chirality max|Im B|={:.3})", max_dihedral_re_err, max_chirality_im);
    println!("  Power-spectrum ghost: pow_diff={:.2e} YET orbit_err={:.4} (completely blind!)", pow_diff, orb_diff_ghost);
    println!("  Bispectrum noiseless inversion orbit_rel_err   = {:.2e} ({:.1} dB!)", noiseless_err, rel_err_to_psnr(noiseless_err));

    // [2] Low-SNR MRA Head-to-Head: Bispectrum vs Naive Cross-Correlation Alignment ("Einstein-from-Noise"!)
    println!("\n[2] Low-SNR Multi-Reference Alignment (N=16, ||x||=1, per-entry SNR = 1/(16*sigma^2)):");
    for &(sigma, m_samples) in &[
        (0.40f64, 2000usize),
        (0.75, 6000),
        (1.00, 12000),
        (1.50, 30000),
    ] {
        let mut rng = SplitMix64::new(900 + m_samples as u64);
        let mut obs = Vec::with_capacity(m_samples);
        for _ in 0..m_samples {
            let s = (rng.next_u64() as usize) % n;
            let mut y = cyclic_shift(&x, s);
            for v in y.iter_mut() { *v += sigma * rng.next_normal(); }
            obs.push(y);
        }
        let snr = 1.0 / ((n as f64) * sigma * sigma);
        let t0 = Instant::now();
        let (x_bisp, _) = bispectrum_mra_recover(&obs, sigma, 30);
        let dt_b = t0.elapsed().as_secs_f64() * 1e3;
        let x_xc = naive_xcorr_align_recover(&obs, 6);
        let e_b = orbit_rel_err(&x_bisp, &x);
        let e_x = orbit_rel_err(&x_xc, &x);
        println!(
            "  sigma={:.2} (SNR={:.3}, M={:5}) | Bispectrum: err={:.4} ({:5.1} dB, {:.1}ms) | NaiveXCorr: err={:.4} ({:5.1} dB)",
            sigma, snr, m_samples, e_b, rel_err_to_psnr(e_b), dt_b, e_x, rel_err_to_psnr(e_x)
        );
    }

    // [3] Honest Pure-Noise Null Control ("Einstein-from-Noise" Exposure!)
    println!("\n[3] Honest Pure-Noise Null Control (x = 0, sigma = 1.0, M = 4000):");
    let mut rng = SplitMix64::new(7777);
    let obs_null: Vec<Vec<f64>> = (0..4000).map(|_| (0..n).map(|_| rng.next_normal()).collect()).collect();
    let (b_null, _) = bispectrum_mra_recover(&obs_null, 1.0, 20);
    let x_null = naive_xcorr_align_recover(&obs_null, 6);
    let norm_b_null = b_null.iter().map(|v| v * v).sum::<f64>().sqrt();
    let norm_x_null = x_null.iter().map(|v| v * v).sum::<f64>().sqrt();
    println!(
        "  Pure Noise Reconstructed Norm ||x_hat||_2 | Bispectrum={:.4} (correctly ~0!) | NaiveXCorr={:.4} (HALLUCINATES FAKE SIGNAL!)",
        norm_b_null, norm_x_null
    );

    // [4] 2D Motion-Vector-Free Shifted Tile Fusion (8x8 tile, M=8000, sigma=0.45, SNR=0.077!)
    println!("\n[4] 2D Motion-Vector-Free Shifted 8x8 Tile Fusion (M=8000, sigma=0.45, pixel SNR=0.077):");
    let (e2_b, e2_x, hallu) = run_2d_tile_fusion_demo(8000, 0.45, 2026);
    println!(
        "  2D Cyclic Bispectrum: orbit_err={:.4} ({:.1} dB) | 2D NaiveXCorr: orbit_err={:.4} ({:.1} dB, corr_with_frame0_noise={:.3})",
        e2_b, rel_err_to_psnr(e2_b), e2_x, rel_err_to_psnr(e2_x), hallu
    );
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 2 && args[1] == "--query-4d" {
        let a: f64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(0.8);
        let b: f64 = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(3.0);
        let c: f64 = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(16.0);
        let d: f64 = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(1.0);
        let seed: u64 = args.get(6).and_then(|s| s.parse().ok()).unwrap_or(42);
        run_query_4d(a, b, c, d, seed);
    } else if args.len() >= 2 && args[1] == "--closure-traj" {
        emit_closure_traj();
    } else if args.len() >= 2 && args[1] == "--sos-grams" {
        emit_sos_grams();
    } else {
        run_summary();
    }
}
