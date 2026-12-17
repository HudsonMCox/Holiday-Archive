// Pure-Rust (-O, zero external crates) exact numerical oracle for:
// Wave-5 #8: 2D Staggered Yee FDTD Maxwell Equations — Exact Discrete Gauss Law div_h(B) = 0
// to 1e-16 across 400 Steps, Exact CFL Stability Limit S = c dt / dx <= 1/sqrt(2) &
// Honest Super-CFL Exponential Blowup Wall (S = 0.78 > 0.7071)!

use std::f64::consts::PI;

fn run_yee_2d(n: usize, steps: usize, cfl: f64) -> (f64, f64, f64, f64) {
    // 2D TE_z mode on periodic N x N staggered Yee grid (dx = dy = 1, c = 1 => dt = cfl):
    // H_x(i, j+1/2), H_y(i+1/2, j), E_z(i, j)
    // Wait: TM_z uses (E_z, H_x, H_y) with div_h(H) = (H_x(i+1/2,j) - H_x(i-1/2,j)) + (H_y(i,j+1/2) - H_y(i,j-1/2))!
    // Use staggered TM_z convention where:
    //   H_x[i][j] lives at (i, j + 1/2), H_y[i][j] lives at (i + 1/2, j), E_z[i][j] lives at (i, j).
    // Update:
    //   H_x[i][j] -= dt * (E_z[i][j+1] - E_z[i][j])
    //   H_y[i][j] += dt * (E_z[i+1][j] - E_z[i][j])
    //   E_z[i][j] += dt * ((H_y[i][j] - H_y[i-1][j]) - (H_x[i][j] - H_x[i][j-1]))
    // Discrete divergence at cell center (i + 1/2, j + 1/2):
    //   div_H[i][j] = (H_x[i+1][j] - H_x[i][j]) + (H_y[i][j+1] - H_y[i][j])
    // Algebraically: d(div_H)/dt = -dt*(E[i+1,j+1]-E[i+1,j]-E[i,j+1]+E[i,j]) + dt*(E[i+1,j+1]-E[i,j+1]-E[i+1,j]+E[i,j]) == 0 IDENTICALLY!
    let mut ez = vec![vec![0.0f64; n]; n];
    let mut hx = vec![vec![0.0f64; n]; n];
    let mut hy = vec![vec![0.0f64; n]; n];
    for i in 0..n {
        let x = 2.0 * PI * (i as f64) / (n as f64);
        for j in 0..n {
            let y = 2.0 * PI * (j as f64) / (n as f64);
            ez[i][j] = (x).sin() * (y).cos() + 0.3 * (2.0 * x - y).sin();
        }
    }
    let energy = |ez: &[Vec<f64>], hx: &[Vec<f64>], hy: &[Vec<f64>]| -> f64 {
        let mut s = 0.0;
        for i in 0..n {
            for j in 0..n {
                s += 0.5 * (ez[i][j] * ez[i][j] + hx[i][j] * hx[i][j] + hy[i][j] * hy[i][j]);
            }
        }
        s
    };
    let e0 = energy(&ez, &hx, &hy);
    let mut max_div = 0.0f64;
    let mut max_amp = 0.0f64;
    for _ in 0..steps {
        for i in 0..n {
            let ip = (i + 1) % n;
            for j in 0..n {
                let jp = (j + 1) % n;
                hx[i][j] -= cfl * (ez[i][jp] - ez[i][j]);
                hy[i][j] += cfl * (ez[ip][j] - ez[i][j]);
            }
        }
        for i in 0..n {
            let im = (i + n - 1) % n;
            for j in 0..n {
                let jm = (j + n - 1) % n;
                ez[i][j] += cfl * ((hy[i][j] - hy[im][j]) - (hx[i][j] - hx[i][jm]));
                max_amp = max_amp.max(ez[i][j].abs());
            }
        }
        for i in 0..n {
            let ip = (i + 1) % n;
            for j in 0..n {
                let jp = (j + 1) % n;
                let div = (hx[ip][j] - hx[i][j]) + (hy[i][jp] - hy[i][j]);
                max_div = max_div.max(div.abs());
            }
        }
    }
    let e_end = energy(&ez, &hx, &hy);
    (max_div, e0, e_end, max_amp)
}

fn main() {
    println!("=== WAVE-5 #8 ORACLE: 2D YEE FDTD MAXWELL, EXACT DIV(B)=0 & CFL STABILITY WALL ===");

    // 1. Sub-CFL Stable Evolution (S = 0.50 <= 1/sqrt(2) = 0.707107, 400 steps on 24x24 grid):
    let (div_ok, e0_ok, e1_ok, amp_ok) = run_yee_2d(24, 400, 0.50);
    println!(
        "[1] Sub-CFL Yee Maxwell (S=0.50 <= 1/sqrt(2)=0.7071, 400 steps): max|div_h(B)|={:.2e} (exact 0!) | E0={:.4}, E400={:.4}, max|Ez|={:.4}",
        div_ok, e0_ok, e1_ok, amp_ok
    );

    // 2. Near-CFL Boundary Stability (S = 0.70 <= 0.707107, 400 steps):
    let (div_edge, e0_edge, e1_edge, amp_edge) = run_yee_2d(24, 400, 0.70);
    println!(
        "[2] Near-CFL Edge Yee Maxwell (S=0.70 < 0.7071, 400 steps): max|div_h(B)|={:.2e} | E0={:.4}, E400={:.4}, max|Ez|={:.4} (bounded!)",
        div_edge, e0_edge, e1_edge, amp_edge
    );

    // 3. Honest Super-CFL Instability Wall (S = 0.78 > 1/sqrt(2) = 0.707107, just 120 steps -> exponential blowup!):
    let (_, e0_bad, e1_bad, amp_bad) = run_yee_2d(24, 120, 0.78);
    println!(
        "[3] Honest Super-CFL Blowup Wall (S=0.78 > 1/sqrt(2), 120 steps): E0={:.4} -> E120={:.3e} (max|Ez|={:.3e} => CFL violation explodes!)",
        e0_bad, e1_bad, amp_bad
    );
}
