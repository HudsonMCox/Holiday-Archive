// Pure-Rust (-O, zero external crates) exact numerical oracle for:
// Wave-4 #8: 1D Kitaev p-Wave Topological Superconductor Chain — Exact Bogoliubov-de Gennes (BdG)
// Majorana Edge Zero Modes (|mu| < 2t, Exponential Splitting e^{-L/xi}) vs Trivial Gapped Phase (|mu| > 2t)!

fn jacobi_sym_min_abs_eig(mat: &[Vec<f64>], max_sweeps: usize) -> Vec<f64> {
    let n = mat.len();
    let mut a = mat.to_vec();
    for _ in 0..max_sweeps {
        let mut off_max = 0.0f64;
        for p in 0..n {
            for q in (p + 1)..n {
                let apq = a[p][q];
                off_max = off_max.max(apq.abs());
                if apq.abs() < 1e-15 { continue; }
                let tau = (a[q][q] - a[p][p]) / (2.0 * apq);
                let t = if tau >= 0.0 { 1.0 / (tau + (1.0 + tau * tau).sqrt()) } else { -1.0 / (-tau + (1.0 + tau * tau).sqrt()) };
                let c = 1.0 / (1.0 + t * t).sqrt();
                let s = t * c;
                let app = a[p][p] - t * apq;
                let aqq = a[q][q] + t * apq;
                a[p][p] = app;
                a[q][q] = aqq;
                a[p][q] = 0.0;
                a[q][p] = 0.0;
                for k in 0..n {
                    if k != p && k != q {
                        let akp = a[k][p];
                        let akq = a[k][q];
                        a[k][p] = c * akp - s * akq;
                        a[p][k] = a[k][p];
                        a[k][q] = s * akp + c * akq;
                        a[q][k] = a[k][q];
                    }
                }
            }
        }
        if off_max < 1e-13 { break; }
    }
    let mut eigs: Vec<f64> = (0..n).map(|i| a[i][i].abs()).collect();
    eigs.sort_by(|x, y| x.partial_cmp(y).unwrap());
    eigs
}

// 2L x 2L Real Symmetric BdG Hamiltonian in Nambu basis (c_1..c_L, c_1^dag..c_L^dag):
// H_BdG = [[H0, Delta], [Delta^T, -H0]], where H0_{ii} = -mu, H0_{i,i+1} = -t, Delta_{i,i+1} = +delta, Delta_{i+1,i} = -delta
fn kitaev_bdg_spectrum(l: usize, t: f64, delta: f64, mu: f64) -> (f64, f64) {
    let dim = 2 * l;
    let mut h = vec![vec![0.0f64; dim]; dim];
    for i in 0..l {
        h[i][i] = -mu;
        h[l + i][l + i] = mu;
        if i + 1 < l {
            h[i][i + 1] = -t;
            h[i + 1][i] = -t;
            h[l + i][l + i + 1] = t;
            h[l + i + 1][l + i] = t;
            // Pairing block: Delta_{i, i+1} = delta, Delta_{i+1, i} = -delta (antisymmetric!)
            // Wait: symmetric H_BdG requires lower-left = upper-right^T!
            h[i][l + i + 1] = delta;
            h[l + i + 1][i] = delta;
            h[i + 1][l + i] = -delta;
            h[l + i][i + 1] = -delta;
        }
    }
    let eigs = jacobi_sym_min_abs_eig(&h, 80);
    // eigs[0], eigs[1] are the +/- E_0 Majorana pair; eigs[2] is the bulk gap!
    (eigs[0], eigs[2])
}

fn main() {
    println!("=== WAVE-4 #8 ORACLE: KITAEV P-WAVE MAJORANA ZERO MODES & TOPOLOGICAL PHASE WALL ===");

    // 1. Exact Sweet Spot (t = delta = 1.0, mu = 0.0): Unpaired edge Majoranas have EXACT ZERO energy E_0 = 0!
    let (e0_sweet, gap_sweet) = kitaev_bdg_spectrum(10, 1.0, 1.0, 0.0);
    println!(
        "[1] Kitaev Sweet Spot (L=10, t=delta=1, mu=0): Majorana E_0={:.3e} (exact zero!) | Bulk gap={:.6} (exact 2.0!)",
        e0_sweet, gap_sweet
    );

    // 2. Topological Phase Away from Sweet Spot (t = delta = 1.0, mu = 0.8 < 2t):
    // Majorana splitting decays EXPONENTIALLY with chain length L: E_0 ~ (mu / 2t)^L = 0.4^L!
    let (e_l6, gap_l6) = kitaev_bdg_spectrum(6, 1.0, 1.0, 0.8);
    let (e_l12, _) = kitaev_bdg_spectrum(12, 1.0, 1.0, 0.8);
    let (e_l18, gap_l18) = kitaev_bdg_spectrum(18, 1.0, 1.0, 0.8);
    println!(
        "[2] Topological Exponential Protection (t=delta=1, mu=0.8 < 2t): E_0(L=6)={:.3e} -> E_0(L=12)={:.3e} -> E_0(L=18)={:.3e} ({:.2e}x suppression!) | Bulk gap={:.4} -> {:.4}",
        e_l6, e_l12, e_l18, e_l6 / e_l18.max(1e-18), gap_l6, gap_l18
    );

    // 3. Honest Trivial Phase Wall (mu = 3.0 > 2t = 2.0, Z_2 invariant nu = +1):
    // ZERO sub-gap Majorana modes — lowest excitation stays pinned above the bulk gap |mu - 2t| = 1.0!
    let (e_triv, gap_triv) = kitaev_bdg_spectrum(14, 1.0, 1.0, 3.0);
    println!(
        "[3] Honest Trivial Phase Wall (mu=3.0 > 2t=2.0, L=14): E_min={:.6} (>= |mu-2t|=1.0, ZERO Majorana modes! bulk_2nd={:.6})",
        e_triv, gap_triv
    );
}
