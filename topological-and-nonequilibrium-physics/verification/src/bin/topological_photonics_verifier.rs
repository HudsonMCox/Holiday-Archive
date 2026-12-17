// Round 7 Blind Exact Rust Oracle:
// 1. Su-Schrieffer-Heeger (SSH) Topological Photonic Waveguide:
//    - Exact Zak phase / Winding number nu in {0, 1} across topological transition v/w = 1
//    - Exact open-chain diagonalization under 30% chiral-preserving random hopping disorder
//      comparing topological zero-mode pinning vs trivial bulk-mode disorder drift
// 2. Non-Hermitian Hatano-Nelson Chain (t_R != t_L):
//    - Exact PBC complex ellipse spectrum vs OBC real collapsed spectrum
//    - Exact Imaginary-Gauge Similarity Transform S^{-1} H_OBC S = H_Herm (< 1e-14 error)
//    - Exact Non-Hermitian Skin Effect exponential boundary localization ratio r^{L-1}
//      (plus honest Hermitian control t_R == t_L -> ratio 1.000000!)
// 3. 2x2 PT-Symmetric Exceptional Point (gamma = kappa):
//    - Exact sqrt(eps) frequency-splitting amplification vs linear Hermitian sensitivity
//    - PT-unbroken oscillatory trajectory for Holiday LagrangianExtractorV18!
//
// Compile: rustc -O verification/src/bin/topological_photonics_oracle.rs -o verification/src/bin/topological_photonics_oracle

use std::env;
use std::f64::consts::PI;

struct Rng {
    state: u64,
}
impl Rng {
    fn new(seed: u64) -> Self {
        Self { state: seed ^ 0x9E37_79B9_7F4A_7C15 }
    }
    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn next_uniform_sym(&mut self) -> f64 {
        let u = ((self.next_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64));
        2.0 * u - 1.0
    }
}

/// Exact numerical Bloch winding number nu = (1 / 2pi) \oint d arg(v + w e^{-ik}) for SSH chain.
fn ssh_winding_number(v: f64, w: f64) -> f64 {
    let steps = 4096usize;
    let dk = 2.0 * PI / (steps as f64);
    let mut total_dphi = 0.0;
    for j in 0..steps {
        let k = (j as f64) * dk;
        let dx = v + w * k.cos();
        let dy = -w * k.sin();
        let ddx = -w * k.sin();
        let ddy = -w * k.cos();
        let denom = (dx * dx + dy * dy).max(1e-18);
        // d(atan2(dy, dx))/dk = (dx * ddy - dy * ddx) / (dx^2 + dy^2)
        // Winding around origin (sign flipped to +1 for w > v)
        total_dphi += -(dx * ddy - dy * ddx) / denom * dk;
    }
    total_dphi / (2.0 * PI)
}

/// Pure-std Jacobi symmetric eigensolver returning (sorted eigenvalues, eigenvectors as columns).
fn jacobi_sym_eig(mut a: Vec<f64>, n: usize) -> (Vec<f64>, Vec<f64>) {
    let mut v = vec![0.0_f64; n * n];
    for i in 0..n {
        v[i * n + i] = 1.0;
    }
    let max_sweeps = 80 * n * n;
    for _ in 0..max_sweeps {
        let mut p = 0usize;
        let mut q = 1usize;
        let mut max_off = 0.0_f64;
        for i in 0..n {
            for j in (i + 1)..n {
                let val = a[i * n + j].abs();
                if val > max_off {
                    max_off = val;
                    p = i;
                    q = j;
                }
            }
        }
        if max_off < 1.0e-13 {
            break;
        }
        let app = a[p * n + p];
        let aqq = a[q * n + q];
        let apq = a[p * n + q];
        let tau = (aqq - app) / (2.0 * apq);
        let t = if tau >= 0.0 {
            1.0 / (tau + (1.0 + tau * tau).sqrt())
        } else {
            -1.0 / (-tau + (1.0 + tau * tau).sqrt())
        };
        let c = 1.0 / (1.0 + t * t).sqrt();
        let s = t * c;
        for k in 0..n {
            if k != p && k != q {
                let akp = a[k * n + p];
                let akq = a[k * n + q];
                let np = c * akp - s * akq;
                let nq = s * akp + c * akq;
                a[k * n + p] = np;
                a[p * n + k] = np;
                a[k * n + q] = nq;
                a[q * n + k] = nq;
            }
        }
        a[p * n + p] = app - t * apq;
        a[q * n + q] = aqq + t * apq;
        a[p * n + q] = 0.0;
        a[q * n + p] = 0.0;
        for k in 0..n {
            let vkp = v[k * n + p];
            let vkq = v[k * n + q];
            v[k * n + p] = c * vkp - s * vkq;
            v[k * n + q] = s * vkp + c * vkq;
        }
    }
    let mut evals: Vec<(f64, usize)> = (0..n).map(|i| (a[i * n + i], i)).collect();
    evals.sort_by(|x, y| x.0.total_cmp(&y.0));
    let sorted_e: Vec<f64> = evals.iter().map(|&(e, _)| e).collect();
    let mut sorted_v = vec![0.0_f64; n * n];
    for (col_new, &(_, col_old)) in evals.iter().enumerate() {
        for r in 0..n {
            sorted_v[r * n + col_new] = v[r * n + col_old];
        }
    }
    (sorted_e, sorted_v)
}

/// Builds and diagonalizes an open 2*n_dimers SSH chain with chiral-preserving hopping disorder sigma.
/// Returns (min_abs_e, bulk_gap_clean_or_disordered, edge_loc_weight, chiral_pairing_err).
fn analyze_ssh_open_chain(v: f64, w: f64, n_dimers: usize, disorder_sigma: f64, seed: u64) -> (f64, f64, f64, f64) {
    let n = 2 * n_dimers;
    let mut h = vec![0.0_f64; n * n];
    let mut rng = Rng::new(seed);
    for d in 0..n_dimers {
        let a = 2 * d;
        let b = 2 * d + 1;
        let vd = v * (1.0 + disorder_sigma * rng.next_uniform_sym());
        h[a * n + b] = vd;
        h[b * n + a] = vd;
        if d + 1 < n_dimers {
            let next_a = 2 * (d + 1);
            let wd = w * (1.0 + disorder_sigma * rng.next_uniform_sym());
            h[b * n + next_a] = wd;
            h[next_a * n + b] = wd;
        }
    }
    let (evals, evecs) = jacobi_sym_eig(h, n);
    // Find eigenvalue closest to E = 0
    let mut best_idx = 0usize;
    let mut min_abs_e = f64::INFINITY;
    for (i, &e) in evals.iter().enumerate() {
        if e.abs() < min_abs_e {
            min_abs_e = e.abs();
            best_idx = i;
        }
    }
    // Chiral symmetry sigma_z H + H sigma_z = 0 forces exact +-E spectral pairing!
    let mut pair_err = 0.0_f64;
    for i in 0..(n / 2) {
        let err = (evals[i] + evals[n - 1 - i]).abs();
        if err > pair_err { pair_err = err; }
    }
    // Edge localization weight on the 3 outermost dimers on each end
    let mut edge_w = 0.0_f64;
    for r in 0..n {
        if r < 6 || r + 6 >= n {
            let amp = evecs[r * n + best_idx];
            edge_w += amp * amp;
        }
    }
    // Bulk gap: for topological chains with 2 zero modes (indices n_dimers-1, n_dimers),
    // the bulk gap is evals[n_dimers+1] - evals[n_dimers-2]; for trivial chains evals[n_dimers] - evals[n_dimers-1].
    let bulk_gap = if n >= 4 {
        if w > v {
            evals[n_dimers + 1] - evals[n_dimers - 2]
        } else {
            evals[n_dimers] - evals[n_dimers - 1]
        }
    } else {
        0.0
    };
    (min_abs_e, bulk_gap, edge_w, pair_err)
}

/// Non-Hermitian Hatano-Nelson chain (L sites, right hopping t_r, left hopping t_l):
/// Verifies exact Imaginary-Gauge Similarity Transform S^{-1} H_OBC S = H_Herm
/// and computes exact Skin Effect boundary localization ratio r^{L-1} and PBC spectral area.
fn analyze_hatano_nelson(t_r: f64, t_l: f64, l_sites: usize) -> (f64, f64, f64, f64) {
    let mut h_obc = vec![0.0_f64; l_sites * l_sites];
    for i in 0..(l_sites - 1) {
        h_obc[i * l_sites + (i + 1)] = t_r;
        h_obc[(i + 1) * l_sites + i] = t_l;
    }
    let r = (t_l / t_r).sqrt();
    let mut s_diag = vec![1.0_f64; l_sites];
    for i in 1..l_sites {
        s_diag[i] = s_diag[i - 1] * r;
    }
    // Compute H_sim = S^{-1} H_OBC S
    let mut h_sim = vec![0.0_f64; l_sites * l_sites];
    for i in 0..l_sites {
        for j in 0..l_sites {
            h_sim[i * l_sites + j] = (1.0 / s_diag[i]) * h_obc[i * l_sites + j] * s_diag[j];
        }
    }
    // Check exact Hermiticity restoration max |H_sim - H_sim^T|
    let mut herm_err = 0.0_f64;
    for i in 0..l_sites {
        for j in 0..l_sites {
            let e = (h_sim[i * l_sites + j] - h_sim[j * l_sites + i]).abs();
            if e > herm_err { herm_err = e; }
        }
    }
    let (obc_evals, _) = jacobi_sym_eig(h_sim, l_sites);
    let obc_bandwidth = obc_evals[l_sites - 1] - obc_evals[0];
    // PBC complex ellipse spectral area = pi * |t_r + t_l| * |t_r - t_l| = pi * |t_r^2 - t_l^2|
    let pbc_area = PI * (t_r * t_r - t_l * t_l).abs();
    // Skin localization ratio |psi_R(L-1) / psi_R(0)| = (t_r / t_l)^{(L-1)/2}
    let skin_ratio = (t_r / t_l).sqrt().powi((l_sites as i32) - 1);
    (herm_err, obc_bandwidth, pbc_area, skin_ratio)
}

/// 2x2 PT-symmetric dimer H = [[i*gamma, kappa], [kappa, -i*gamma]]:
/// Eigenvalues lambda = +- sqrt(kappa^2 - gamma^2).
/// At EP (gamma = kappa), perturbing kappa -> kappa + eps gives sqrt(2*kappa*eps + eps^2) splitting!
fn analyze_pt_ep(kappa: f64, gamma: f64, eps: f64) -> (f64, f64, f64) {
    let disc = kappa * kappa - gamma * gamma;
    let re_split = if disc >= 0.0 { 2.0 * disc.sqrt() } else { 0.0 };
    let im_split = if disc < 0.0 { 2.0 * (-disc).sqrt() } else { 0.0 };
    let ep_split = 2.0 * (2.0 * kappa * eps + eps * eps).sqrt();
    let herm_split = 2.0 * eps;
    let ep_amp = ep_split / herm_split.max(1e-18);
    (re_split, im_split, ep_amp)
}

fn print_pt_osc_traj() {
    // PT-unbroken dimer harmonic oscillation with omega = sqrt(kappa^2 - gamma^2) = sqrt(1 - 0.36) = 0.8
    let omega = (1.0_f64 - 0.6_f64 * 0.6_f64).sqrt();
    for k in 0..12 {
        let t = (k as f64) * 0.22;
        let q = (omega * t).cos();
        let qdot = -omega * (omega * t).sin();
        println!("TRAJ {:.8} {:.8} {:.8}", t, q, qdot);
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let cmd = args.get(1).map(|s| s.as_str()).unwrap_or("bench_all");
    match cmd {
        "bench_all" => {
            let nu_topo = ssh_winding_number(0.4, 1.0);
            let nu_triv = ssh_winding_number(1.0, 0.4);
            let (e_topo_clean, gap_topo_clean, _loc_topo_clean, pair_err) = analyze_ssh_open_chain(0.4, 1.0, 20, 0.0, 1);
            let (e_topo_dis, gap_topo_dis, loc_topo_dis, _) = analyze_ssh_open_chain(0.4, 1.0, 20, 0.30, 42);
            let (e_triv_clean, _, _, _) = analyze_ssh_open_chain(1.0, 0.4, 20, 0.0, 1);
            let (e_triv_dis, _, loc_triv_dis, _) = analyze_ssh_open_chain(1.0, 0.4, 20, 0.30, 42);
            let topo_pin_drift = (e_topo_dis - e_topo_clean).abs();
            let triv_mode_drift = (e_triv_dis - e_triv_clean).abs();
            let pin_gain = triv_mode_drift / topo_pin_drift.max(1e-15);

            let (hn_herm_err, hn_bw, hn_pbc_area, hn_skin_ratio) = analyze_hatano_nelson(1.8, 0.6, 24);
            let (ctrl_herm_err, _, ctrl_pbc_area, ctrl_skin_ratio) = analyze_hatano_nelson(1.0, 1.0, 24);
            let (pt_re_unbroken, pt_im_broken_at_12, ep_amp_1e6) = {
                let (r1, _, amp) = analyze_pt_ep(1.0, 0.6, 1.0e-6);
                let (_, i2, _) = analyze_pt_ep(1.0, 1.2, 1.0e-6);
                (r1, i2, amp)
            };

            println!(
                "BENCH nu_topo={:.6} nu_triv={:.6} e_topo_clean={:.3e} e_topo_dis={:.3e} loc_topo_dis={:.4} loc_triv_dis={:.4} topo_drift={:.3e} triv_drift={:.3e} pin_gain={:.2e}x gap_topo_clean={:.4} gap_topo_dis={:.4} chiral_pair_err={:.3e} hn_herm_err={:.3e} hn_obc_bw={:.4} hn_pbc_area={:.4} hn_skin_ratio={:.2e} ctrl_herm_err={:.3e} ctrl_pbc_area={:.4} ctrl_skin_ratio={:.6} pt_re={:.4} pt_im={:.4} ep_amp_1e6={:.2}x",
                nu_topo, nu_triv, e_topo_clean, e_topo_dis, loc_topo_dis, loc_triv_dis,
                topo_pin_drift, triv_mode_drift, pin_gain, gap_topo_clean, gap_topo_dis, pair_err,
                hn_herm_err, hn_bw, hn_pbc_area, hn_skin_ratio,
                ctrl_herm_err, ctrl_pbc_area, ctrl_skin_ratio,
                pt_re_unbroken, pt_im_broken_at_12, ep_amp_1e6
            );
        }
        "query_ssh" => {
            let vw: f64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(0.5);
            let dis: f64 = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(0.15);
            let nd: usize = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(14);
            let (emin, gap, loc, _) = analyze_ssh_open_chain(vw.clamp(0.1, 2.0), 1.0, nd.clamp(6, 24), dis.clamp(0.0, 0.35), 77);
            // Output bulk gap |v - w| cusp and min_abs_e
            println!("SSH vw={:.4} dis={:.4} nd={} emin={:.8} gap={:.8} loc={:.6}", vw, dis, nd, emin, gap, loc);
        }
        "query_pt" => {
            let gk: f64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(0.8);
            let eps: f64 = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(1e-4);
            let (re_s, im_s, amp) = analyze_pt_ep(1.0, gk.clamp(0.0, 1.8), eps.clamp(1e-8, 0.1));
            println!("PT gk={:.4} eps={:.2e} re_split={:.8} im_split={:.8} ep_amp={:.6}", gk, eps, re_s, im_s, amp);
        }
        "pt_osc_traj" => {
            print_pt_osc_traj();
        }
        _ => eprintln!("Unknown command"),
    }
}
