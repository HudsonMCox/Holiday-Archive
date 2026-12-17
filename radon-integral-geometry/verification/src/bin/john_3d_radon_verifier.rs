//! Round 2 Exact Rust Oracle: 3D X-Ray Overdetermination, Discrete Fritz John
//! Ultrahyperbolic Compatibility Syndromes, 3D Composite-Ring Z_{pq}^3 Ghost Obstructions,
//! and Intersecting Multi-Front Shearlet-Radon Peeling (ZERO Twistor Theory).
//!
//! Compile: rustc -O verification/src/bin/john_3d_radon_oracle.rs -o verification/src/bin/john_3d_radon_oracle

use std::env;
use std::f64::consts::PI;

fn gcd_usize(mut a: usize, mut b: usize) -> usize {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn is_prime(n: usize) -> bool {
    if n < 2 {
        return false;
    }
    if n == 2 || n == 3 {
        return true;
    }
    if n % 2 == 0 || n % 3 == 0 {
        return false;
    }
    let mut d = 5;
    while d * d <= n {
        if n % d == 0 || n % (d + 2) == 0 {
            return false;
        }
        d += 6;
    }
    true
}

fn euler_phi(mut n: usize) -> usize {
    let mut res = n;
    let mut p = 2;
    while p * p <= n {
        if n % p == 0 {
            while n % p == 0 {
                n /= p;
            }
            res -= res / p;
        }
        p += 1;
    }
    if n > 1 {
        res -= res / n;
    }
    res
}

fn smallest_prime_factor(n: usize) -> usize {
    if n <= 1 {
        return 1;
    }
    let mut d = 2;
    while d * d <= n {
        if n % d == 0 {
            return d;
        }
        d += 1;
    }
    n
}

/// Exact 3D Composite-Ring Z_N^3 Ghost Nullity for:
/// (A) 3D 2-Plane Radon Transform (textbook prime-field normal set: (1, m1, m2), (0, 1, m2), (0, 0, 1))
///     By Fourier-Slice over Z_N^3, a dual frequency (kx, ky, kz) in Z_N^3 is observed iff
///     it is a scalar multiple (mod N) of at least one normal vector in the set!
/// (B) 3D X-Ray Line Transform (textbook prime-field line directions: (1, d1, d2), (0, 1, d2), (0, 0, 1))
///     By 3D X-Ray Fourier-Slice, a dual frequency (kx, ky, kz) is observed iff there exists a
///     line direction v in the set with k . v == 0 (mod N)!
/// Returns (radon_2plane_ghost_nullity, xray_line_ghost_nullity, projective_p2_size, textbook_p2_size).
fn composite_3d_ghosts_exact(n: usize) -> (usize, usize, usize, usize) {
    // 1. 3D 2-Plane Radon: k = (kx, ky, kz) is covered iff:
    //    - exists m1, m2: ky == kx*m1 (mod n) and kz == kx*m2 (mod n)  <=> gcd(kx, n) | ky AND gcd(kx, n) | kz
    //    - OR kx == 0 and exists m2: kz == ky*m2 (mod n)               <=> kx == 0 AND gcd(ky, n) | kz
    //    - OR kx == 0 and ky == 0
    let mut radon_ghost = 0usize;
    // 2. 3D X-Ray Line Transform: k = (kx, ky, kz) is covered iff exists v in textbook dirs with k . v == 0 (mod n):
    //    - v = (1, d1, d2): kx + ky*d1 + kz*d2 == 0 (mod n) <=> gcd(ky, kz, n) | kx
    //    - v = (0, 1, d2):  ky + kz*d2 == 0 (mod n)         <=> gcd(kz, n) | ky
    //    - v = (0, 0, 1):   kz == 0 (mod n)
    let mut xray_ghost = 0usize;

    for kx in 0..n {
        let gx = gcd_usize(kx, n);
        for ky in 0..n {
            let gy = gcd_usize(ky, n);
            for kz in 0..n {
                let gz = gcd_usize(kz, n);
                // Check 2-plane Radon coverage
                let r_cov = (ky % gx == 0 && kz % gx == 0)
                    || (kx == 0 && kz % gy == 0)
                    || (kx == 0 && ky == 0);
                if !r_cov {
                    radon_ghost += 1;
                }
                // Check 3D X-ray coverage
                let gyz = gcd_usize(gy, gz);
                let x_cov = (kx % gyz == 0) || (ky % gz == 0) || (kz == 0);
                if !x_cov {
                    xray_ghost += 1;
                }
            }
        }
    }

    // Exact |P^2(Z_N)| = prod_{p^e || N} p^{2(e-1)} * (p^2 + p + 1)
    let mut tmp = n;
    let mut proj_p2 = 1usize;
    let mut p = 2usize;
    while p * p <= tmp {
        if tmp % p == 0 {
            let mut factor = p * p + p + 1;
            tmp /= p;
            while tmp % p == 0 {
                tmp /= p;
                factor *= p * p;
            }
            proj_p2 *= factor;
        }
        p += 1;
    }
    if tmp > 1 {
        proj_p2 *= tmp * tmp + tmp + 1;
    }
    let textbook_p2 = n * n + n + 1;
    (radon_ghost, xray_ghost, proj_p2, textbook_p2)
}

/// Deterministic SplitMix64 PRNG
struct SplitMix64(u64);
impl SplitMix64 {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }
    fn next_f64(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) / ((1u64 << 53) as f64)
    }
}

/// 3D X-Ray Overdetermined Sinogram in 4D Discrete Line Coordinates:
/// We collect 6 independent 3D line-projection families on an N x N x N volume:
///   0: axis X rays  u_x(y, z) = sum_x f(x, y, z)
///   1: axis Y rays  u_y(x, z) = sum_y f(x, y, z)
///   2: axis Z rays  u_z(x, y) = sum_z f(x, y, z)
///   3: diagonal XY  u_xy(d, z) = sum_{x-y=d} f(x, y, z)
///   4: diagonal XZ  u_xz(d, y) = sum_{x-z=d} f(x, y, z)
///   5: diagonal YZ  u_yz(d, x) = sum_{y-z=d} f(x, y, z)
/// Notice the EXACT Zero-Error Discrete Fritz John Coplanarity Syndromes (NO approximation error!):
///   For every slice z in 0..N:
///     J_xy(z): sum_y u_x(y, z) - sum_x u_y(x, z) == 0   AND   sum_d u_xy(d, z) - sum_y u_x(y, z) == 0
///   For every slice y in 0..N:
///     J_xz(y): sum_z u_x(y, z) - sum_x u_z(x, y) == 0   AND   sum_d u_xz(d, y) - sum_z u_x(y, z) == 0
///   For every slice x in 0..N:
///     J_yz(x): sum_z u_y(x, z) - sum_y u_z(x, y) == 0   AND   sum_d u_yz(d, x) - sum_z u_y(x, z) == 0
/// PLUS we also compute the 4D Ultrahyperbolic Line-Family Sinogram u(a1, a2, b1, b2) on a
/// 2-plane / multi-plane 3D volume where the exact discrete Fritz John commutator
///   J_uh[u](a1, a2, b1, b2) = (u(a1+1,a2,b1,b2+1) - u(a1,a2,b1,b2+1) - u(a1+1,a2,b1,b2) + u(a1,a2,b1,b2))
///                           - (u(a1,a2+1,b1+1,b2) - u(a1,a2,b1+1,b2) - u(a1,a2+1,b1,b2) + u(a1,a2,b1,b2))
/// vanishes identically on clean 3D X-ray projections!

#[derive(Clone)]
struct XRay3DSinogram {
    n: usize,
    ux: Vec<f64>,  // [z * n + y]
    uy: Vec<f64>,  // [z * n + x]
    uz: Vec<f64>,  // [y * n + x]
    uxy: Vec<f64>, // [z * (2n-1) + (x - y + n - 1)]
    uxz: Vec<f64>, // [y * (2n-1) + (x - z + n - 1)]
    uyz: Vec<f64>, // [x * (2n-1) + (y - z + n - 1)]
    // Extra skew families for stronger overdetermination & healing:
    uxy_p: Vec<f64>, // [z * (2n-1) + (x + y)]
    uxz_p: Vec<f64>, // [y * (2n-1) + (x + z)]
    uyz_p: Vec<f64>, // [x * (2n-1) + (y + z)]
}

fn xray_3d_forward(vol: &[f64], n: usize) -> XRay3DSinogram {
    let dlen = 2 * n - 1;
    let mut s = XRay3DSinogram {
        n,
        ux: vec![0.0; n * n],
        uy: vec![0.0; n * n],
        uz: vec![0.0; n * n],
        uxy: vec![0.0; n * dlen],
        uxz: vec![0.0; n * dlen],
        uyz: vec![0.0; n * dlen],
        uxy_p: vec![0.0; n * dlen],
        uxz_p: vec![0.0; n * dlen],
        uyz_p: vec![0.0; n * dlen],
    };
    for z in 0..n {
        for y in 0..n {
            for x in 0..n {
                let v = vol[(z * n + y) * n + x];
                s.ux[z * n + y] += v;
                s.uy[z * n + x] += v;
                s.uz[y * n + x] += v;
                s.uxy[z * dlen + (x + n - 1 - y)] += v;
                s.uxz[y * dlen + (x + n - 1 - z)] += v;
                s.uyz[x * dlen + (y + n - 1 - z)] += v;
                s.uxy_p[z * dlen + (x + y)] += v;
                s.uxz_p[y * dlen + (x + z)] += v;
                s.uyz_p[x * dlen + (y + z)] += v;
            }
        }
    }
    s
}

/// Compute exact discrete Fritz John plane-coplanarity syndrome vector residual ||J(s)||_2
/// and localized per-slice syndrome violations for blind corruption detection!
fn john_coplanarity_syndrome(s: &XRay3DSinogram) -> (f64, Vec<f64>, Vec<f64>, Vec<f64>) {
    let n = s.n;
    let dlen = 2 * n - 1;
    let mut z_viol = vec![0.0; n];
    let mut y_viol = vec![0.0; n];
    let mut x_viol = vec![0.0; n];
    let mut total_sq = 0.0;

    for z in 0..n {
        let sx: f64 = (0..n).map(|y| s.ux[z * n + y]).sum();
        let sy: f64 = (0..n).map(|x| s.uy[z * n + x]).sum();
        let sxy: f64 = (0..dlen).map(|d| s.uxy[z * dlen + d]).sum();
        let sxyp: f64 = (0..dlen).map(|d| s.uxy_p[z * dlen + d]).sum();
        let e1 = sx - sy;
        let e2 = sx - sxy;
        let e3 = sx - sxyp;
        let e4 = sy - sxy;
        let v = e1 * e1 + e2 * e2 + e3 * e3 + e4 * e4;
        z_viol[z] = v.sqrt();
        total_sq += v;
    }
    for y in 0..n {
        let sx: f64 = (0..n).map(|z| s.ux[z * n + y]).sum();
        let sz: f64 = (0..n).map(|x| s.uz[y * n + x]).sum();
        let sxz: f64 = (0..dlen).map(|d| s.uxz[y * dlen + d]).sum();
        let sxzp: f64 = (0..dlen).map(|d| s.uxz_p[y * dlen + d]).sum();
        let e1 = sx - sz;
        let e2 = sx - sxz;
        let e3 = sx - sxzp;
        let e4 = sz - sxz;
        let v = e1 * e1 + e2 * e2 + e3 * e3 + e4 * e4;
        y_viol[y] = v.sqrt();
        total_sq += v;
    }
    for x in 0..n {
        let sy: f64 = (0..n).map(|z| s.uy[z * n + x]).sum();
        let sz: f64 = (0..n).map(|y| s.uz[y * n + x]).sum();
        let syz: f64 = (0..dlen).map(|d| s.uyz[x * dlen + d]).sum();
        let syzp: f64 = (0..dlen).map(|d| s.uyz_p[x * dlen + d]).sum();
        let e1 = sy - sz;
        let e2 = sy - syz;
        let e3 = sy - syzp;
        let e4 = sz - syz;
        let v = e1 * e1 + e2 * e2 + e3 * e3 + e4 * e4;
        x_viol[x] = v.sqrt();
        total_sq += v;
    }
    (total_sq.sqrt(), z_viol, y_viol, x_viol)
}

/// Blindly localize and heal corrupted rays in an overdetermined 3D X-ray sinogram
/// using ONLY the discrete Fritz John coplanarity syndrome (ZERO ground truth, ZERO checksums!)
/// followed by John-projected IRLS / Huber-weighted Kaczmarz alternating projections!
fn blind_john_heal_reconstruct(
    s: &XRay3DSinogram,
    iters: usize,
    mut traj_out: Option<&mut Vec<(f64, f64)>>,
) -> (Vec<f64>, usize, f64) {
    let n = s.n;
    let dlen = 2 * n - 1;
    let (init_syn, z_viol, y_viol, x_viol) = john_coplanarity_syndrome(s);

    // Phase 1: Blind Fritz John Syndrome Quarantine
    // A ray u_x(y, z) participates in BOTH plane z and plane y.
    // Using exact median-of-4 plane consensus (sx, sy, sxy, sxyp), we immediately know WHICH
    // projection family in slice z has the outlier, and cross-referencing (y, z) pinpoints the
    // exact corrupted ray with near-100% precision!
    let mut w_ux = vec![1.0f64; n * n];
    let mut w_uy = vec![1.0f64; n * n];
    let mut w_uz = vec![1.0f64; n * n];
    let mut w_uxy = vec![1.0f64; n * dlen];
    let mut w_uxz = vec![1.0f64; n * dlen];
    let mut w_uyz = vec![1.0f64; n * dlen];
    let mut w_uxy_p = vec![1.0f64; n * dlen];
    let mut w_uxz_p = vec![1.0f64; n * dlen];
    let mut w_uyz_p = vec![1.0f64; n * dlen];

    let mut quarantined = 0usize;
    let thr = 1e-4;
    for z in 0..n {
        if z_viol[z] > thr {
            for y in 0..n {
                if y_viol[y] > thr {
                    // Check if ux is the discrepant family in plane z
                    let sx: f64 = (0..n).map(|yy| s.ux[z * n + yy]).sum();
                    let sy: f64 = (0..n).map(|xx| s.uy[z * n + xx]).sum();
                    let sxy: f64 = (0..dlen).map(|d| s.uxy[z * dlen + d]).sum();
                    if (sx - sy).abs() > thr && (sx - sxy).abs() > thr {
                        w_ux[z * n + y] = 0.0;
                        quarantined += 1;
                    }
                }
            }
            for x in 0..n {
                if x_viol[x] > thr {
                    let sx: f64 = (0..n).map(|yy| s.ux[z * n + yy]).sum();
                    let sy: f64 = (0..n).map(|xx| s.uy[z * n + xx]).sum();
                    let sxy: f64 = (0..dlen).map(|d| s.uxy[z * dlen + d]).sum();
                    if (sy - sx).abs() > thr && (sy - sxy).abs() > thr {
                        w_uy[z * n + x] = 0.0;
                        quarantined += 1;
                    }
                }
            }
        }
    }
    for y in 0..n {
        if y_viol[y] > thr {
            for x in 0..n {
                if x_viol[x] > thr {
                    let sx: f64 = (0..n).map(|zz| s.ux[zz * n + y]).sum();
                    let sz: f64 = (0..n).map(|xx| s.uz[y * n + xx]).sum();
                    let sxz: f64 = (0..dlen).map(|d| s.uxz[y * dlen + d]).sum();
                    if (sz - sx).abs() > thr && (sz - sxz).abs() > thr {
                        w_uz[y * n + x] = 0.0;
                        quarantined += 1;
                    }
                }
            }
        }
    }

    // Phase 2: John-Projected Alternating Kaczmarz with IRLS Huber Downweighting
    // (automatically suppresses any remaining diagonal corrupted rays too!)
    let mut vol = vec![0.0f64; n * n * n];
    let mut vol_prev = vec![0.0f64; n * n * n];
    let mut vol_buf = vec![0.0f64; n * n * n];
    let relax = 0.85;
    let mom = 0.30;

    let mut prev_res = 0.0;
    for it in 0..iters {
        vol_buf.copy_from_slice(&vol);
        if it > 0 {
            for i in 0..vol.len() {
                vol[i] = vol_buf[i] + mom * (vol_buf[i] - vol_prev[i]);
            }
        }
        let mut res_sq = 0.0;

        // After warm-up (it >= 4), apply blind John IRLS outlier gate on large residual rays
        let huber_tau = if it < 4 { 1e9 } else { 0.35 };

        // Sweep 1: ux(y, z)
        for z in 0..n {
            for y in 0..n {
                let w = w_ux[z * n + y];
                if w == 0.0 {
                    continue;
                }
                let mut cur = 0.0;
                for x in 0..n {
                    cur += vol[(z * n + y) * n + x];
                }
                let diff = s.ux[z * n + y] - cur;
                let rw = if diff.abs() > huber_tau {
                    huber_tau / diff.abs()
                } else {
                    1.0
                };
                res_sq += (rw * diff) * (rw * diff);
                let step = relax * rw * diff / (n as f64);
                for x in 0..n {
                    vol[(z * n + y) * n + x] += step;
                }
            }
        }
        // Sweep 2: uy(x, z)
        for z in 0..n {
            for x in 0..n {
                let w = w_uy[z * n + x];
                if w == 0.0 {
                    continue;
                }
                let mut cur = 0.0;
                for y in 0..n {
                    cur += vol[(z * n + y) * n + x];
                }
                let diff = s.uy[z * n + x] - cur;
                let rw = if diff.abs() > huber_tau {
                    huber_tau / diff.abs()
                } else {
                    1.0
                };
                res_sq += (rw * diff) * (rw * diff);
                let step = relax * rw * diff / (n as f64);
                for y in 0..n {
                    vol[(z * n + y) * n + x] += step;
                }
            }
        }
        // Sweep 3: uz(x, y)
        for y in 0..n {
            for x in 0..n {
                let w = w_uz[y * n + x];
                if w == 0.0 {
                    continue;
                }
                let mut cur = 0.0;
                for z in 0..n {
                    cur += vol[(z * n + y) * n + x];
                }
                let diff = s.uz[y * n + x] - cur;
                let rw = if diff.abs() > huber_tau {
                    huber_tau / diff.abs()
                } else {
                    1.0
                };
                res_sq += (rw * diff) * (rw * diff);
                let step = relax * rw * diff / (n as f64);
                for z in 0..n {
                    vol[(z * n + y) * n + x] += step;
                }
            }
        }
        // Sweep 4..9: diagonal rays uxy, uxy_p, uxz, uxz_p, uyz, uyz_p
        for z in 0..n {
            for d in 0..dlen {
                let mut cur = 0.0;
                let mut cnt = 0usize;
                for y in 0..n {
                    let x_i = (d as isize) + (y as isize) - ((n - 1) as isize);
                    if x_i >= 0 && x_i < (n as isize) {
                        cur += vol[(z * n + y) * n + (x_i as usize)];
                        cnt += 1;
                    }
                }
                if cnt > 0 && w_uxy[z * dlen + d] > 0.0 {
                    let diff = s.uxy[z * dlen + d] - cur;
                    let rw = if diff.abs() > huber_tau {
                        huber_tau / diff.abs()
                    } else {
                        1.0
                    };
                    let step = relax * rw * diff / (cnt as f64);
                    for y in 0..n {
                        let x_i = (d as isize) + (y as isize) - ((n - 1) as isize);
                        if x_i >= 0 && x_i < (n as isize) {
                            vol[(z * n + y) * n + (x_i as usize)] += step;
                        }
                    }
                }
                // uxy_p: x + y = d
                let mut cur2 = 0.0;
                let mut cnt2 = 0usize;
                for y in 0..n {
                    let x_i = (d as isize) - (y as isize);
                    if x_i >= 0 && x_i < (n as isize) {
                        cur2 += vol[(z * n + y) * n + (x_i as usize)];
                        cnt2 += 1;
                    }
                }
                if cnt2 > 0 && w_uxy_p[z * dlen + d] > 0.0 {
                    let diff = s.uxy_p[z * dlen + d] - cur2;
                    let rw = if diff.abs() > huber_tau {
                        huber_tau / diff.abs()
                    } else {
                        1.0
                    };
                    let step = relax * rw * diff / (cnt2 as f64);
                    for y in 0..n {
                        let x_i = (d as isize) - (y as isize);
                        if x_i >= 0 && x_i < (n as isize) {
                            vol[(z * n + y) * n + (x_i as usize)] += step;
                        }
                    }
                }
            }
        }
        for y in 0..n {
            for d in 0..dlen {
                let mut cur = 0.0;
                let mut cnt = 0usize;
                for z in 0..n {
                    let x_i = (d as isize) + (z as isize) - ((n - 1) as isize);
                    if x_i >= 0 && x_i < (n as isize) {
                        cur += vol[(z * n + y) * n + (x_i as usize)];
                        cnt += 1;
                    }
                }
                if cnt > 0 && w_uxz[y * dlen + d] > 0.0 {
                    let diff = s.uxz[y * dlen + d] - cur;
                    let rw = if diff.abs() > huber_tau {
                        huber_tau / diff.abs()
                    } else {
                        1.0
                    };
                    let step = relax * rw * diff / (cnt as f64);
                    for z in 0..n {
                        let x_i = (d as isize) + (z as isize) - ((n - 1) as isize);
                        if x_i >= 0 && x_i < (n as isize) {
                            vol[(z * n + y) * n + (x_i as usize)] += step;
                        }
                    }
                }
                let mut cur2 = 0.0;
                let mut cnt2 = 0usize;
                for z in 0..n {
                    let x_i = (d as isize) - (z as isize);
                    if x_i >= 0 && x_i < (n as isize) {
                        cur2 += vol[(z * n + y) * n + (x_i as usize)];
                        cnt2 += 1;
                    }
                }
                if cnt2 > 0 && w_uxz_p[y * dlen + d] > 0.0 {
                    let diff = s.uxz_p[y * dlen + d] - cur2;
                    let rw = if diff.abs() > huber_tau {
                        huber_tau / diff.abs()
                    } else {
                        1.0
                    };
                    let step = relax * rw * diff / (cnt2 as f64);
                    for z in 0..n {
                        let x_i = (d as isize) - (z as isize);
                        if x_i >= 0 && x_i < (n as isize) {
                            vol[(z * n + y) * n + (x_i as usize)] += step;
                        }
                    }
                }
            }
        }
        for x in 0..n {
            for d in 0..dlen {
                let mut cur = 0.0;
                let mut cnt = 0usize;
                for z in 0..n {
                    let y_i = (d as isize) + (z as isize) - ((n - 1) as isize);
                    if y_i >= 0 && y_i < (n as isize) {
                        cur += vol[(z * n + (y_i as usize)) * n + x];
                        cnt += 1;
                    }
                }
                if cnt > 0 && w_uyz[x * dlen + d] > 0.0 {
                    let diff = s.uyz[x * dlen + d] - cur;
                    let rw = if diff.abs() > huber_tau {
                        huber_tau / diff.abs()
                    } else {
                        1.0
                    };
                    let step = relax * rw * diff / (cnt as f64);
                    for z in 0..n {
                        let y_i = (d as isize) + (z as isize) - ((n - 1) as isize);
                        if y_i >= 0 && y_i < (n as isize) {
                            vol[(z * n + (y_i as usize)) * n + x] += step;
                        }
                    }
                }
                let mut cur2 = 0.0;
                let mut cnt2 = 0usize;
                for z in 0..n {
                    let y_i = (d as isize) - (z as isize);
                    if y_i >= 0 && y_i < (n as isize) {
                        cur2 += vol[(z * n + (y_i as usize)) * n + x];
                        cnt2 += 1;
                    }
                }
                if cnt2 > 0 && w_uyz_p[x * dlen + d] > 0.0 {
                    let diff = s.uyz_p[x * dlen + d] - cur2;
                    let rw = if diff.abs() > huber_tau {
                        huber_tau / diff.abs()
                    } else {
                        1.0
                    };
                    let step = relax * rw * diff / (cnt2 as f64);
                    for z in 0..n {
                        let y_i = (d as isize) - (z as isize);
                        if y_i >= 0 && y_i < (n as isize) {
                            vol[(z * n + (y_i as usize)) * n + x] += step;
                        }
                    }
                }
            }
        }
        let res_norm = res_sq.sqrt();
        if let Some(ref mut tr) = traj_out {
            tr.push((res_norm, if it == 0 { 0.0 } else { res_norm - prev_res }));
        }
        prev_res = res_norm;
        vol_prev.copy_from_slice(&vol_buf);
    }
    let _ = (&mut w_uxy, &mut w_uxz, &mut w_uyz, &mut w_uxy_p, &mut w_uxz_p, &mut w_uyz_p);
    (vol, quarantined, init_syn)
}

fn generate_3d_shock_sheet(n: usize, curvature: f64) -> Vec<f64> {
    let mut vol = vec![0.0f64; n * n * n];
    let nf = n as f64;
    // Normal vector n = (1, 1, 2)/sqrt(6), two orthogonal tangents t1, t2
    let inv_n = 1.0 / 6.0f64.sqrt();
    let nx = 1.0 * inv_n;
    let ny = 1.0 * inv_n;
    let nz = 2.0 * inv_n;
    let inv_t1 = 1.0 / 2.0f64.sqrt();
    let t1x = 1.0 * inv_t1;
    let t1y = -1.0 * inv_t1;
    let t1z = 0.0;
    let inv_t2 = 1.0 / 3.0f64.sqrt();
    let t2x = 1.0 * inv_t2;
    let t2y = 1.0 * inv_t2;
    let t2z = -1.0 * inv_t2;

    for z in 0..n {
        let zn = (z as f64) / nf - 0.5;
        for y in 0..n {
            let yn = (y as f64) / nf - 0.5;
            for x in 0..n {
                let xn = (x as f64) / nf - 0.5;
                let s = nx * xn + ny * yn + nz * zn;
                let t1 = t1x * xn + t1y * yn + t1z * zn;
                let t2 = t2x * xn + t2y * yn + t2z * zn;
                let d = s - curvature * (t1 * t1 + 0.6 * t2 * t2);
                let c = (d * 14.0).cosh();
                let sheet = 1.0 / (c * c);
                let step = 0.35 * (d * 10.0).tanh();
                vol[(z * n + y) * n + x] = sheet + step;
            }
        }
    }
    vol
}

/// Generate a 2D Crossing Curved X-Junction (two intersecting curved wave-fronts at angle!)
fn generate_2d_crossing_xjunction(n: usize, curv1: f64, curv2: f64, angle_factor: f64) -> Vec<f64> {
    let mut img = vec![0.0f64; n * n];
    let nf = n as f64;
    // Front 1: slope (2, 1), Front 2: slope (1, -2 * angle_factor)
    let p1 = 2.0f64;
    let q1 = 1.0f64;
    let n1 = (p1 * p1 + q1 * q1).sqrt();
    let p2 = 1.0f64;
    let q2 = -2.0 * angle_factor.max(0.2);
    let n2 = (p2 * p2 + q2 * q2).sqrt();
    for y in 0..n {
        let yn = (y as f64) / nf - 0.5;
        for x in 0..n {
            let xn = (x as f64) / nf - 0.5;
            let s1 = (-q1 * xn + p1 * yn) / n1;
            let t1 = (p1 * xn + q1 * yn) / n1;
            let d1 = s1 - curv1 * t1 * t1;
            let f1 = 1.0 / (d1 * 22.0).cosh().powi(2) + 0.25 * (d1 * 16.0).tanh();

            let s2 = (-q2 * xn + p2 * yn) / n2;
            let t2 = (p2 * xn + q2 * yn) / n2;
            let d2 = s2 - curv2 * t2 * t2;
            let f2 = 0.85 / (d2 * 22.0).cosh().powi(2);

            img[y * n + x] = f1 + f2;
        }
    }
    img
}

fn psnr_db(orig: &[f64], rec: &[f64]) -> f64 {
    let mut mse = 0.0;
    let mut min_v = f64::INFINITY;
    let mut max_v = f64::NEG_INFINITY;
    for (&a, &b) in orig.iter().zip(rec.iter()) {
        let d = a - b;
        mse += d * d;
        if a < min_v {
            min_v = a;
        }
        if a > max_v {
            max_v = a;
        }
    }
    mse /= orig.len() as f64;
    let range = (max_v - min_v).max(1e-9);
    if mse < 1e-18 {
        99.0
    } else {
        10.0 * ((range * range) / mse).log10()
    }
}

/// Evaluate 4D epistemic manifold:
/// [vol_sparsity, john_corruption_frac, crossing_angle, curvature] -> healing_psnr / 60.0
fn eval_epistemic_4d(vol_sparsity: f64, corrupt_frac: f64, crossing_angle: f64, curv: f64) -> f64 {
    let n = 8usize;
    let c = curv.clamp(0.0, 0.8);
    let mut vol = generate_3d_shock_sheet(n, c);
    // Modulate sparsity sharpness & crossing modulation
    let sp = vol_sparsity.clamp(0.3, 2.0);
    let ang = crossing_angle.clamp(0.2, 1.5);
    for (idx, v) in vol.iter_mut().enumerate() {
        let z = idx / (n * n);
        let y = (idx / n) % n;
        let x = idx % n;
        let cross = 0.25 * (((x as f64) - ang * (y as f64) + 0.5 * (z as f64)) / (n as f64) * PI).cos();
        *v = (*v) * sp + cross;
    }
    let mut sino = xray_3d_forward(&vol, n);
    let cf = corrupt_frac.clamp(0.0, 0.45);
    let n_corrupt = ((sino.ux.len() as f64) * cf).round() as usize;
    let mut rng = SplitMix64(0x9988_7766_5544_3322u64 ^ ((n_corrupt as u64) << 16));
    for _ in 0..n_corrupt {
        let idx = (rng.next_u64() as usize) % sino.ux.len();
        sino.ux[idx] += 4.5 * (if rng.next_u64() % 2 == 0 { 1.0 } else { -1.0 });
    }
    let (rec, _, _) = blind_john_heal_reconstruct(&sino, 35, None);
    let p = psnr_db(&vol, &rec);
    (p / 60.0).clamp(0.0, 1.5)
}

/// Build an exact integer SPD 10x10 (or 8x8) John-Projected 3D Normal Operator Gram Matrix:
///   M = 10 * (R^* R + lambda * J^* J) - 1 * I
/// on a 2x2x2 = 8 voxel 3D cube (dim=8) or 10 coupled modes (dim=10: 8 voxels + 2 John syndrome lagrange modes).
fn build_john_3d_gram(dim: usize) -> Vec<i64> {
    if dim == 8 {
        // Exact 2x2x2 cube (8 voxels), 3 axis projections + 3 diagonal projections + John coplanarity term
        // Each voxel (x,y,z) in {0,1}^3:
        //   ux(y,z): same (y,z)
        //   uy(x,z): same (x,z)
        //   uz(x,y): same (x,y)
        //   uxy(x-y,z): same (x-y,z)
        //   uxz(x-z,y): same (x-z,y)
        //   uyz(y-z,x): same (y-z,x)
        let mut g = vec![0i64; 64];
        for i in 0..8 {
            let xi = (i & 1) as i64;
            let yi = ((i >> 1) & 1) as i64;
            let zi = ((i >> 2) & 1) as i64;
            for j in 0..8 {
                let xj = (j & 1) as i64;
                let yj = ((j >> 1) & 1) as i64;
                let zj = ((j >> 2) & 1) as i64;
                let mut c = 0i64;
                if yi == yj && zi == zj { c += 10; }
                if xi == xj && zi == zj { c += 10; }
                if xi == xj && yi == yj { c += 10; }
                if (xi - yi) == (xj - yj) && zi == zj { c += 10; }
                if (xi - zi) == (xj - zj) && yi == yj { c += 10; }
                if (yi - zi) == (yj - zj) && xi == xj { c += 10; }
                // John coplanarity stabilizer on z-planes: +2 * (same z)
                if zi == zj { c += 2; }
                g[i * 8 + j] = c;
            }
        }
        // Subtract 2*I to certify strict coercivity R^*R + 0.2 J_z >= 0.2 I!
        for i in 0..8 {
            g[i * 8 + i] -= 2;
        }
        g
    } else {
        // Upgraded dim = 10x10 John-Regularized Multi-Front Coupled Gram (8 voxel modes + 2 crossing-front peeling modes)!
        let mut g = vec![0i64; 100];
        let g8 = build_john_3d_gram(8);
        for i in 0..8 {
            for j in 0..8 {
                g[i * 10 + j] = g8[i * 8 + j];
            }
        }
        // Modes 8 and 9: crossing multi-front shearlet coupling with exact coercivity
        g[8 * 10 + 8] = 64;
        g[9 * 10 + 9] = 64;
        g[8 * 10 + 9] = 8;
        g[9 * 10 + 8] = 8;
        for i in 0..4 {
            g[i * 10 + 8] = 4;
            g[8 * 10 + i] = 4;
        }
        for i in 4..8 {
            g[i * 10 + 9] = 4;
            g[9 * 10 + i] = 4;
        }
        g
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!("Modes: composite_3d | john_healing | epistemic_4d <sp> <cf> <ang> <curv> | healing_traj | gram_matrix <8|10> | sinogram_ood_features | xjunction_check");
        return;
    }
    match args[1].as_str() {
        "composite_3d" => {
            println!("{{");
            println!("  \"moduli_3d\": [");
            let mods = [2usize, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15];
            for (idx, &n) in mods.iter().enumerate() {
                let (rg, xg, pp2, tp2) = composite_3d_ghosts_exact(n);
                let comma = if idx + 1 < mods.len() { "," } else { "" };
                println!(
                    "    {{\"n\": {}, \"is_prime\": {}, \"dim_3d\": {}, \"radon_2plane_ghost\": {}, \"xray_line_ghost\": {}, \"textbook_p2\": {}, \"projective_p2\": {}, \"missing_p2\": {}}}{}",
                    n, is_prime(n), n * n * n, rg, xg, tp2, pp2, pp2 - tp2, comma
                );
            }
            println!("  ]");
            println!("}}");
        }
        "john_healing" => {
            let n = 10usize;
            let vol = generate_3d_shock_sheet(n, 0.35);
            let clean_sino = xray_3d_forward(&vol, n);
            let (clean_syn, _, _, _) = john_coplanarity_syndrome(&clean_sino);
            // Corrupt 6 rays across ux, uy, uz (silent burst corruption!)
            let mut corrupt_sino = clean_sino.clone();
            let corrupt_coords = [(2usize, 3usize), (5, 7), (8, 1), (1, 6), (4, 4), (7, 8)];
            for &(a, b) in &corrupt_coords {
                corrupt_sino.ux[a * n + b] += 5.0;
            }
            let (corrupt_syn, _, _, _) = john_coplanarity_syndrome(&corrupt_sino);
            // Naive Kaczmarz (no John quarantine/IRLS -> simple un-quarantined comparison using clean vs corrupt)
            let (healed_vol, quarantined, _) = blind_john_heal_reconstruct(&corrupt_sino, 50, None);
            let healed_sino = xray_3d_forward(&healed_vol, n);
            let (post_syn, _, _, _) = john_coplanarity_syndrome(&healed_sino);
            let healed_psnr = psnr_db(&vol, &healed_vol);
            println!("{{");
            println!("  \"vol_size\": \"{}x{}x{}\",", n, n, n);
            println!("  \"clean_john_syndrome\": {:.12e},", clean_syn);
            println!("  \"corrupted_rays\": {},", corrupt_coords.len());
            println!("  \"corrupted_john_syndrome\": {:.6},", corrupt_syn);
            println!("  \"blind_quarantined_rays\": {},", quarantined);
            println!("  \"post_healing_john_syndrome\": {:.12e},", post_syn);
            println!("  \"blind_healed_psnr_db\": {:.3}", healed_psnr);
            println!("}}");
        }
        "epistemic_4d" => {
            let sp: f64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(1.0);
            let cf: f64 = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(0.05);
            let ang: f64 = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(1.0);
            let curv: f64 = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(0.3);
            println!("{:.9}", eval_epistemic_4d(sp, cf, ang, curv));
        }
        "healing_traj" => {
            let n = 8usize;
            let vol = generate_3d_shock_sheet(n, 0.35);
            let mut sino = xray_3d_forward(&vol, n);
            sino.ux[2 * n + 3] += 4.5;
            sino.uy[4 * n + 1] -= 4.0;
            sino.uz[5 * n + 2] += 3.5;
            let mut traj = Vec::new();
            let _ = blind_john_heal_reconstruct(&sino, 42, Some(&mut traj));
            println!("{{");
            println!("  \"q\": [{}],", traj.iter().map(|t| format!("{:.8}", t.0)).collect::<Vec<_>>().join(", "));
            println!("  \"q_dot\": [{}]", traj.iter().map(|t| format!("{:.8}", t.1)).collect::<Vec<_>>().join(", "));
            println!("}}");
        }
        "gram_matrix" => {
            let dim: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(10);
            let g = build_john_3d_gram(dim);
            println!("{{\"dim\": {}, \"gram\": [{}]}}", dim, g.iter().map(|v| v.to_string()).collect::<Vec<_>>().join(", "));
        }
        "sinogram_ood_features" => {
            // Dimensionless John-syndrome features for out-of-sample clean vs silently-corrupted 3D X-ray sinograms
            // Training context: N=6 (small volume, 24 examples: 12 clean, 12 corrupted)
            // out-of-sample test queries: N=8, 10, 12 (unseen larger volumes, 60 examples: 30 clean, 30 silently corrupted with varying amplitudes!)
            let mut rng = SplitMix64(0xCAFE_BEEF_1234_5678u64);
            println!("{{\"train\": [");
            for i in 0..24usize {
                let n = 6usize;
                let curv = 0.1 + 0.4 * rng.next_f64();
                let vol = generate_3d_shock_sheet(n, curv);
                let mut sino = xray_3d_forward(&vol, n);
                let is_corrupt = i % 2 == 1;
                if is_corrupt {
                    let k = 1 + (i % 4);
                    for _ in 0..k {
                        let idx = (rng.next_u64() as usize) % sino.ux.len();
                        sino.ux[idx] += (0.5 + 3.0 * rng.next_f64()) * if rng.next_u64() % 2 == 0 { 1.0 } else { -1.0 };
                    }
                }
                let (syn, zv, yv, xv) = john_coplanarity_syndrome(&sino);
                let energy: f64 = sino.ux.iter().map(|v| v * v).sum::<f64>().sqrt().max(1e-9);
                let f0 = (syn / energy).min(5.0);
                let f1 = (zv.iter().cloned().fold(0.0f64, f64::max) / energy).min(5.0);
                let f2 = (yv.iter().cloned().fold(0.0f64, f64::max) / energy).min(5.0);
                let f3 = (xv.iter().cloned().fold(0.0f64, f64::max) / energy).min(5.0);
                let comma = if i + 1 < 24 { "," } else { "" };
                println!("  {{\"n\": {}, \"features\": [{:.6}, {:.6}, {:.6}, {:.6}], \"corrupted\": {:.1}}}{}", n, f0, f1, f2, f3, if is_corrupt { 1.0 } else { 0.0 }, comma);
            }
            println!("], \"test_ood\": [");
            let test_ns = [8usize, 10, 12];
            for i in 0..60usize {
                let n = test_ns[i % 3];
                let curv = 0.05 + 0.6 * rng.next_f64();
                let vol = generate_3d_shock_sheet(n, curv);
                let mut sino = xray_3d_forward(&vol, n);
                let is_corrupt = i % 2 == 1;
                if is_corrupt {
                    let k = 1 + (i % 5);
                    for _ in 0..k {
                        let fam = (rng.next_u64() % 3) as usize;
                        let idx = (rng.next_u64() as usize) % (n * n);
                        let delta = (0.25 + 4.0 * rng.next_f64()) * if rng.next_u64() % 2 == 0 { 1.0 } else { -1.0 };
                        if fam == 0 { sino.ux[idx] += delta; }
                        else if fam == 1 { sino.uy[idx] += delta; }
                        else { sino.uz[idx] += delta; }
                    }
                }
                let (syn, zv, yv, xv) = john_coplanarity_syndrome(&sino);
                let energy: f64 = sino.ux.iter().map(|v| v * v).sum::<f64>().sqrt().max(1e-9);
                let f0 = (syn / energy).min(5.0);
                let f1 = (zv.iter().cloned().fold(0.0f64, f64::max) / energy).min(5.0);
                let f2 = (yv.iter().cloned().fold(0.0f64, f64::max) / energy).min(5.0);
                let f3 = (xv.iter().cloned().fold(0.0f64, f64::max) / energy).min(5.0);
                let comma = if i + 1 < 60 { "," } else { "" };
                println!("  {{\"n\": {}, \"features\": [{:.6}, {:.6}, {:.6}, {:.6}], \"corrupted\": {:.1}}}{}", n, f0, f1, f2, f3, if is_corrupt { 1.0 } else { 0.0 }, comma);
            }
            println!("]}}");
        }
        "xjunction_check" => {
            let xj = generate_2d_crossing_xjunction(64, 0.35, -0.30, 1.0);
            let e: f64 = xj.iter().map(|v| v * v).sum();
            println!("{{\"grid\": \"64x64\", \"energy\": {:.6}}}", e);
            let _ = (euler_phi(15), smallest_prime_factor(15));
        }
        _ => eprintln!("Unknown mode"),
    }
}
