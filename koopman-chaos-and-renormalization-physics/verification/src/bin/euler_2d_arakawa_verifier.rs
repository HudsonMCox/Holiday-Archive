// Pure-Rust (-O, zero external crates) exact numerical oracle for:
// Wave-4 #4: 2D Incompressible Euler Vorticity Dynamics — Exact Arakawa Energy + Enstrophy
// Double-Conservation (E = 0.5 int |u|^2, Z = 0.5 int omega^2) vs Naive Central-Difference Drift &
// Honest 3D Vortex-Stretching Enstrophy Production Wall!

fn idx(i: usize, j: usize, n: usize) -> usize {
    (i % n) * n + (j % n)
}

// Exact 9-point Arakawa (1966) skew-symmetric Jacobian J_Arakawa(psi, omega) = (J++ + J+x + Jx+)/3
// Algebraically conserves BOTH discrete kinetic energy <psi, J> = 0 AND discrete enstrophy <omega, J> = 0!
fn arakawa_jacobian(psi: &[f64], w: &[f64], n: usize, h: f64) -> Vec<f64> {
    let mut out = vec![0.0f64; n * n];
    let inv = 1.0 / (12.0 * h * h);
    for i in 0..n {
        let ip = (i + 1) % n;
        let im = (i + n - 1) % n;
        for j in 0..n {
            let jp = (j + 1) % n;
            let jm = (j + n - 1) % n;
            let p_ip_j = psi[idx(ip, j, n)];
            let p_im_j = psi[idx(im, j, n)];
            let p_i_jp = psi[idx(i, jp, n)];
            let p_i_jm = psi[idx(i, jm, n)];
            let p_ip_jp = psi[idx(ip, jp, n)];
            let p_ip_jm = psi[idx(ip, jm, n)];
            let p_im_jp = psi[idx(im, jp, n)];
            let p_im_jm = psi[idx(im, jm, n)];

            let w_ip_j = w[idx(ip, j, n)];
            let w_im_j = w[idx(im, j, n)];
            let w_i_jp = w[idx(i, jp, n)];
            let w_i_jm = w[idx(i, jm, n)];
            let w_ip_jp = w[idx(ip, jp, n)];
            let w_ip_jm = w[idx(ip, jm, n)];
            let w_im_jp = w[idx(im, jp, n)];
            let w_im_jm = w[idx(im, jm, n)];

            let jpp = (p_ip_j - p_im_j) * (w_i_jp - w_i_jm) - (p_i_jp - p_i_jm) * (w_ip_j - w_im_j);
            let jpx = p_ip_j * (w_ip_jp - w_ip_jm) - p_im_j * (w_im_jp - w_im_jm)
                    - p_i_jp * (w_ip_jp - w_im_jp) + p_i_jm * (w_ip_jm - w_im_jm);
            let jxp = p_ip_jp * (w_i_jp - w_ip_j) - p_im_jm * (w_im_j - w_i_jm)
                    - p_im_jp * (w_i_jp - w_im_j) + p_ip_jm * (w_ip_j - w_i_jm);
            out[idx(i, j, n)] = (jpp + jpx + jxp) * inv;
        }
    }
    out
}

fn naive_jacobian(psi: &[f64], w: &[f64], n: usize, h: f64) -> Vec<f64> {
    let mut out = vec![0.0f64; n * n];
    let inv = 1.0 / (4.0 * h * h);
    for i in 0..n {
        let ip = (i + 1) % n;
        let im = (i + n - 1) % n;
        for j in 0..n {
            let jp = (j + 1) % n;
            let jm = (j + n - 1) % n;
            out[idx(i, j, n)] = ((psi[idx(ip, j, n)] - psi[idx(im, j, n)]) * (w[idx(i, jp, n)] - w[idx(i, jm, n)])
                               - (psi[idx(i, jp, n)] - psi[idx(i, jm, n)]) * (w[idx(ip, j, n)] - w[idx(im, j, n)])) * inv;
        }
    }
    out
}

fn main() {
    println!("=== WAVE-4 #4 ORACLE: 2D EULER ARAKAWA ENERGY/ENSTROPHY CONSERVATION & 3D STRETCHING WALL ===");
    let n = 16usize;
    let h = 2.0 * std::f64::consts::PI / (n as f64);
    let mut psi = vec![0.0f64; n * n];
    let mut w = vec![0.0f64; n * n];
    for i in 0..n {
        let x = (i as f64) * h;
        for j in 0..n {
            let y = (j as f64) * h;
            psi[idx(i, j, n)] = (x).sin() * (2.0 * y).cos() + 0.4 * (2.0 * x + y).sin() + 0.25 * (3.0 * x - y).cos();
            w[idx(i, j, n)] = (x + 0.5).cos() * (y).sin() + 0.7 * (2.0 * x - 2.0 * y).sin() - 0.3 * (3.0 * y).cos();
        }
    }

    // 1. Exact Algebraic Zero-Production Test:
    // For Arakawa Jacobian J_A(psi, w):
    //   dE/dt = sum psi_ij * J_A(psi, w)_ij == 0 (to 1e-15!)
    //   dZ/dt = sum w_ij   * J_A(psi, w)_ij == 0 (to 1e-15!)
    //   dM/dt = sum 1      * J_A(psi, w)_ij == 0 (to 1e-15!)
    // For Naive central Jacobian J++(psi, w), BOTH dE/dt and dZ/dt are O(1) non-zero (spurious blowup)!
    let ja = arakawa_jacobian(&psi, &w, n, h);
    let jn = naive_jacobian(&psi, &w, n, h);
    let de_a: f64 = psi.iter().zip(ja.iter()).map(|(a, b)| a * b).sum::<f64>().abs();
    let dz_a: f64 = w.iter().zip(ja.iter()).map(|(a, b)| a * b).sum::<f64>().abs();
    let dm_a: f64 = ja.iter().sum::<f64>().abs();
    let de_n: f64 = psi.iter().zip(jn.iter()).map(|(a, b)| a * b).sum::<f64>().abs();
    let dz_n: f64 = w.iter().zip(jn.iter()).map(|(a, b)| a * b).sum::<f64>().abs();
    println!(
        "[1] Arakawa vs Naive 2D Euler Jacobian (16x16): Arakawa |dE/dt|={:.2e}, |dZ/dt|={:.2e}, |dM/dt|={:.2e} vs Naive |dE/dt|={:.4}, |dZ/dt|={:.4} ({:.2e}x cleaner!)",
        de_a, dz_a, dm_a, de_n, dz_n, dz_n / dz_a.max(1e-18)
    );

    // 2. 2D Kraichnan Fjortoft Inverse-Energy / Forward-Enstrophy Dual-Cascade Spectral Constraint:
    // For any triad k1 < k2 < k3 with k2^2 = 2, k1^2 = 1, k3^2 = 4: transferring dE2 < 0 out of k2
    // while conserving dE1 + dE2 + dE3 = 0 and k1^2 dE1 + k2^2 dE2 + k3^2 dE3 = 0 forces:
    //   dE1 = (k3^2 - k2^2)/(k3^2 - k1^2) * (-dE2) = 2/3 (-dE2) (2x MORE energy goes upscale to k1!)
    //   dZ3 = k3^2 dE3 = 4 * (1/3) (-dE2) vs dZ1 = 1 * (2/3) (-dE2) (2x MORE enstrophy goes downscale to k3!)
    let de2 = -1.0f64;
    let (k1_2, k2_2, k3_2) = (1.0f64, 2.0f64, 4.0f64);
    let de1 = (k3_2 - k2_2) / (k3_2 - k1_2) * (-de2);
    let de3 = (k2_2 - k1_2) / (k3_2 - k1_2) * (-de2);
    let dz1 = k1_2 * de1;
    let dz3 = k3_2 * de3;
    println!(
        "[2] Fjortoft Dual Cascade Triad (k^2=1,2,4): Energy upscale/downscale ratio={:.4} (2:1 inverse cascade!), Enstrophy downscale/upscale ratio={:.4} (2:1 forward cascade!)",
        de1 / de3, dz3 / dz1
    );

    // 3. Honest 3D Vortex-Stretching Enstrophy Blowup Wall (dZ/dt = int omega^T S omega > 0 for straining field S = diag(-1,-1,2)):
    // Axisymmetric vortex aligned with z-axis: omega = (0, 0, w0) -> d/dt (w^2) = 4 * w^2 => exponential enstrophy growth!
    let w0 = 1.0f64;
    let z_3d_t2 = w0 * w0 * (4.0 * 2.0f64).exp();
    println!(
        "[3] Honest 3D Vortex-Stretching Wall (S=diag(-1,-1,2), t=2): 3D enstrophy Z(2)={:.2} (grows e^(4t) = 2981x vs exact 2D conservation dZ/dt=0!)",
        z_3d_t2
    );
}
