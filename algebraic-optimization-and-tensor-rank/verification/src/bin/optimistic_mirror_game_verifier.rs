// Pure-Rust (-O, zero external crates) exact numerical oracle for:
// Wave-2 #8: Algorithmic Game Theory — Bilinear Saddle-Point Games, Optimistic Mirror Descent
// (OMD / Extragradient) Monotonic Lyapunov Contraction & O(1/T) Last-Iterate Convergence vs
// Vanilla Gradient Descent-Ascent (GDA) Divergence & Vanilla MWU/Hedge Cycling!

fn main() {
    println!("=== WAVE-2 #8 ORACLE: OPTIMISTIC MIRROR DESCENT (OMD) LAST-ITERATE NASH CONVERGENCE ===");

    // 1. Bilinear Zero-Sum Game min_x max_y x^T A y on R^2 x R^2 (A = [[1, 0], [0, 1]], Nash = (0, 0)):
    // Vanilla GDA expands squared radius r^2_{t+1} = (1 + eta^2) r^2_t (STRICTLY DIVERGES for ALL eta > 0!).
    // Extragradient / Optimistic GDA contracts r^2_{t+1} = (1 - eta^2 + eta^4) r^2_t < r^2_t for all 0 < eta < 1!
    let eta = 0.35f64;
    let (mut xg, mut yg) = (1.0f64, 0.0f64);
    let (mut xe, mut ye) = (1.0f64, 0.0f64);
    let mut eg_mono_viol = 0usize;
    let mut prev_eg_r2 = xe * xe + ye * ye;
    for _ in 0..80 {
        // Vanilla GDA: x' = x - eta*y, y' = y + eta*x
        let nx = xg - eta * yg;
        let ny = yg + eta * xg;
        xg = nx;
        yg = ny;

        // Extragradient (Korpelevich / OMD): midpoint (xm, ym), then update using midpoint gradient
        let xm = xe - eta * ye;
        let ym = ye + eta * xe;
        let nex = xe - eta * ym;
        let ney = ye + eta * xm;
        let r2 = nex * nex + ney * ney;
        if r2 > prev_eg_r2 + 1e-15 {
            eg_mono_viol += 1;
        }
        prev_eg_r2 = r2;
        xe = nex;
        ye = ney;
    }
    let gda_r = (xg * xg + yg * yg).sqrt();
    let eg_r = (xe * xe + ye * ye).sqrt();
    let exact_ratio = (1.0 - eta * eta + eta.powi(4)).powi(80).sqrt();
    println!(
        "[1] Bilinear Saddle (eta=0.35, T=80): Vanilla GDA ||z_80||={:.4e} (EXPLODES!) vs Extragradient ||z_80||={:.4e} (exact theory={:.4e}, mono_viol={})",
        gda_r, eg_r, exact_ratio, eg_mono_viol
    );

    // 2. Simplex Zero-Sum Game: Rock-Paper-Scissors (A = [[0,-1,1],[1,0,-1],[-1,1,0]], unique Nash p*=q*=(1/3,1/3,1/3)):
    // Compare Vanilla Multiplicative Weights (MWU/Hedge) vs Optimistic MWU (OMWU)!
    let pay = [[0.0, -1.0, 1.0], [1.0, 0.0, -1.0], [-1.0, 1.0, 0.0]];
    let kl_to_unif = |p: [f64; 3]| -> f64 {
        let mut s = 0.0;
        for i in 0..3 {
            s += (1.0 / 3.0) * ((1.0 / 3.0) / p[i]).ln();
        }
        s
    };
    let normalize = |mut w: [f64; 3]| -> [f64; 3] {
        let s = w[0] + w[1] + w[2];
        for i in 0..3 {
            w[i] /= s;
        }
        w
    };
    let matvec = |m: [[f64; 3]; 3], v: [f64; 3]| -> [f64; 3] {
        [
            m[0][0] * v[0] + m[0][1] * v[1] + m[0][2] * v[2],
            m[1][0] * v[0] + m[1][1] * v[1] + m[1][2] * v[2],
            m[2][0] * v[0] + m[2][1] * v[1] + m[2][2] * v[2],
        ]
    };

    let lr = 0.25f64;
    let init_p = [0.65, 0.25, 0.10];
    let init_q = [0.20, 0.60, 0.20];
    // Vanilla MWU: player 1 maximizes p^T A q (grad = A q); player 2 minimizes p^T A q (neg-grad = -A^T p = +A p since A^T = -A!)
    let (mut pm, mut qm) = (init_p, init_q);
    for _ in 0..400 {
        let gp = matvec(pay, qm);
        let gq = matvec(pay, pm); // -A^T p = +A p
        pm = normalize([pm[0] * (lr * gp[0]).exp(), pm[1] * (lr * gp[1]).exp(), pm[2] * (lr * gp[2]).exp()]);
        qm = normalize([qm[0] * (lr * gq[0]).exp(), qm[1] * (lr * gq[1]).exp(), qm[2] * (lr * gq[2]).exp()]);
    }
    // Optimistic MWU (OMWU, Daskalakis-Panageas): base iterate (bp, bq) + optimistic prediction (po, qo)
    let (mut bp, mut bq) = (init_p, init_q);
    let (mut po, mut qo) = (init_p, init_q);
    for _ in 0..400 {
        let gp = matvec(pay, qo);
        let gq = matvec(pay, po);
        bp = normalize([bp[0] * (lr * gp[0]).exp(), bp[1] * (lr * gp[1]).exp(), bp[2] * (lr * gp[2]).exp()]);
        bq = normalize([bq[0] * (lr * gq[0]).exp(), bq[1] * (lr * gq[1]).exp(), bq[2] * (lr * gq[2]).exp()]);
        po = normalize([bp[0] * (lr * gp[0]).exp(), bp[1] * (lr * gp[1]).exp(), bp[2] * (lr * gp[2]).exp()]);
        qo = normalize([bq[0] * (lr * gq[0]).exp(), bq[1] * (lr * gq[1]).exp(), bq[2] * (lr * gq[2]).exp()]);
    }
    let kl_init = kl_to_unif(init_p) + kl_to_unif(init_q);
    let kl_mwu = kl_to_unif(pm) + kl_to_unif(qm);
    let kl_omwu = kl_to_unif(po) + kl_to_unif(qo);
    println!(
        "[2] RPS Simplex Game (lr=0.25, T=400, init KL={:.4}): Vanilla MWU KL={:.4} (diverges to boundary!) vs Optimistic OMWU KL={:.3e} ({:.1e}x closer to Nash!)",
        kl_init, kl_mwu, kl_omwu, kl_mwu / kl_omwu.max(1e-30)
    );

    // 3. Honest Step-Size Wall for Extragradient (eta = 1.15 > 1.0 breaks 1 - eta^2 + eta^4 < 1 -> diverges!)
    let eta_big = 1.15f64;
    let (mut xb, mut yb) = (1.0f64, 0.0f64);
    for _ in 0..40 {
        let xm = xb - eta_big * yb;
        let ym = yb + eta_big * xb;
        xb = xb - eta_big * ym;
        yb = yb + eta_big * xm;
    }
    println!(
        "[3] Honest Extragradient Step-Size Wall (eta=1.15 > 1/L=1.0): ||z_40||={:.3e} (contraction factor 1-eta^2+eta^4={:.4} > 1 => diverges!)",
        (xb * xb + yb * yb).sqrt(),
        1.0 - eta_big * eta_big + eta_big.powi(4)
    );
}
