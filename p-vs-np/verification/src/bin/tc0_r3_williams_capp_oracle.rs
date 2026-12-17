// Round 3 Exact Williams <1/6 CAPP (Chebyshev, Newman Rational, Fourier-PTF & F2/F3 Prob-Poly) Oracle
// Front #2 of P vs NP (NEXP not in TC^0 / THR o THR) — Ground-Truth Evaluator for Holiday (:8799)
//
// Tests adversarial BIASED-THRESHOLD regular MAJ o MAJ circuits across n in {8, 10, 12, 14}
// and superlinear gate counts k in {4, n, 1.5n, 2n, 3n, 4n} under 3 strict regimes:
//   bias_mode = 1: One-sided biased expander MAJ o MAJ (mu_true in [0.18, 0.38], NO 0.5 cancellation!)
//   bias_mode = 2: Sharp tail-biased expander MAJ o MAJ (mu_true in [0.08, 0.24])
//   bias_mode = 3: Adversarial Goldmann-Hastad-Razborov (GHR) alternating-sign threshold ladder
//                  (high-frequency parity-like cancellation inside balanced MAJ o MAJ!)
//
// Compares head-to-head against the Williams < 1/6 (0.16667) CAPP barrier:
//   1. Circuit-constructed pure degree-3 polynomial CAPP (bilinear rank R_3, ZERO truth-table peeking)
//   2. Circuit-constructed Newman rational sign CAPP (deg d = 2, 3, 4; bounded in [-1, 1] on R)
//   3. Exact degree-d Fourier-truncated PTF CAPP (d = 2, 3, 4)
//   4. Random-restriction (r = n/2) + Newman-d3 batch CAPP
//   5. Exact F_2 affine & F_3 Razborov-Smolensky probabilistic polynomial CAPP/pointwise error
//   6. Exact bilinear batch-evaluation rank compression 2^{n/2} / R_d (d = 2, 3)
//
// CLI:
//   ./tc0_r3_williams_capp_oracle --sweep
//   ./tc0_r3_williams_capp_oracle --query-r3 <n> <k> [bias_mode=1] [seed=777] [trials=5]

use std::env;

struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    fn new(seed: u64) -> Self {
        Self { state: seed }
    }
    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }
    fn next_sign(&mut self) -> i64 {
        if (self.next_u64() & 1) == 0 { 1 } else { -1 }
    }
    fn next_usize(&mut self, bound: usize) -> usize {
        (self.next_u64() as usize) % bound
    }
}

fn binom(n: usize, k: usize) -> u64 {
    if k > n {
        return 0;
    }
    let k = k.min(n - k);
    let mut res = 1u64;
    for i in 0..k {
        res = res * ((n - i) as u64) / ((i + 1) as u64);
    }
    res
}

fn bilinear_rank(half_n: usize, deg: usize) -> u64 {
    (0..=deg.min(half_n)).map(|j| binom(half_n, j)).sum()
}

/// Exact Newman rational sign approximator of degree d on [-1, 1]:
///   p_d(u) = prod_{m=0}^{d-1} (u + a_m),   R_d(u) = (p_d(u) - p_d(-u)) / (p_d(u) + p_d(-u))
/// Strictly positive denominator on [-1, 1], bounded in [-1, 1], odd symmetry R_d(-u) = -R_d(u).
fn newman_rational_sign(u: f64, deg: usize) -> f64 {
    let xi = (-1.15f64 / (deg as f64).sqrt()).exp();
    let mut p_pos = 1.0f64;
    let mut p_neg = 1.0f64;
    let mut a = 0.55f64;
    for _m in 0..deg {
        p_pos *= u + a;
        p_neg *= -u + a;
        a *= xi;
    }
    let denom = p_pos + p_neg;
    if denom.abs() < 1e-12 {
        0.0
    } else {
        (p_pos - p_neg) / denom
    }
}

fn poly_deg3_gauss(z: f64) -> f64 {
    0.92 * z - 0.075 * z * z * z
}

fn poly_deg1_gauss(z: f64) -> f64 {
    0.79788456 * z
}

struct BiasedRegularMaj2 {
    n: usize,
    k: usize,
    w: Vec<Vec<i64>>,
    theta: Vec<i64>,
    v: Vec<i64>,
    top_theta: i64,
}

impl BiasedRegularMaj2 {
    fn generate(n: usize, k: usize, bias_mode: usize, seed: u64) -> Self {
        let mix = seed
            .wrapping_mul(0x517cc1b727220a95)
            ^ ((n as u64) << 32)
            ^ ((k as u64) << 16)
            ^ (bias_mode as u64).wrapping_mul(0x9e3779b9)
            ^ 0x3141592653589793;
        let mut rng = SplitMix64::new(mix);

        if bias_mode == 3 {
            // Adversarial Goldmann-Hastad-Razborov (GHR) Alternating-Sign Threshold Ladder:
            // Computes high-frequency parity/slice cancellations using balanced +-1 weights!
            // First min(k, n+1) gates form the exact alternating threshold ladder on a random sign vector s,
            // remaining gates (if k > n+1) repeat shifted/perturbed ladder layers with alternating signs.
            let mut base_s = vec![1i64; n];
            for i in 0..n {
                base_s[i] = rng.next_sign();
            }
            let mut w = Vec::with_capacity(k);
            let mut theta = Vec::with_capacity(k);
            let mut v = Vec::with_capacity(k);
            for j in 0..k {
                let mut wrow = vec![0i64; n];
                let layer = j / (n + 1);
                let pos = j % (n + 1);
                for i in 0..n {
                    let flip = if layer > 0 && ((i + layer) % 3 == 0) { -1 } else { 1 };
                    wrow[i] = 2 * base_s[i] * flip;
                }
                // Ladder thresholds sweeping across [-2n, +2n] in steps of 4 (each step = 1 bit flip!)
                let tj = -2 * (n as i64) + 4 * (pos as i64) - 1;
                let vj = if (pos % 2) == 0 { 2 } else { -2 };
                w.push(wrow);
                theta.push(tj);
                v.push(vj);
            }
            // Biased top threshold (odd) so acceptance probability is nontrivial (~0.25..0.50)
            let top_theta = 1i64;
            return Self { n, k, w, theta, v, top_theta };
        }

        let mut raw_rows: Vec<Vec<i64>> = Vec::with_capacity(k);
        let mut w = Vec::with_capacity(k);
        let mut theta = Vec::with_capacity(k);
        let half = n / 2;

        for _j in 0..k {
            let mut best_row: Vec<i64> = Vec::new();
            let mut best_score = i64::MAX;
            for _cand in 0..8 {
                let mut row = vec![-1i64; n];
                for i in 0..half {
                    row[i] = 1;
                }
                if n % 2 == 1 && (rng.next_u64() & 1) == 0 {
                    row[half] = 1;
                }
                for i in (1..n).rev() {
                    let r = rng.next_usize(i + 1);
                    row.swap(i, r);
                }
                let mut max_dot = 0i64;
                let mut sq_dot = 0i64;
                for prev in &raw_rows {
                    let mut d = 0i64;
                    for i in 0..n {
                        d += row[i] * prev[i];
                    }
                    let ad = d.abs();
                    if ad > max_dot {
                        max_dot = ad;
                    }
                    sq_dot += d * d;
                }
                let score = max_dot * 1000 + sq_dot;
                if score < best_score {
                    best_score = score;
                    best_row = row;
                }
            }
            let wrow: Vec<i64> = best_row.iter().map(|&x| 2 * x).collect();
            raw_rows.push(best_row);
            w.push(wrow);

            let tj = match bias_mode {
                0 => if (rng.next_u64() & 1) == 0 { 1 } else { -1 },
                1 => {
                    let choices = [-3i64, -1, 1, 3, 5];
                    choices[rng.next_usize(choices.len())]
                }
                _ => {
                    let choices = [-3i64, 1, 3, 5, 7];
                    choices[rng.next_usize(choices.len())]
                }
            };
            theta.push(tj);
        }

        let mut v = vec![-2i64; k];
        let pos_cnt = match bias_mode {
            0 => k / 2,
            1 => (k * 45) / 100,
            _ => (k * 40) / 100,
        };
        for j in 0..pos_cnt.min(k) {
            v[j] = 2;
        }
        for j in (1..k).rev() {
            let r = rng.next_usize(j + 1);
            v.swap(j, r);
        }

        // Strict ONE-SIDED positive top threshold so mu_true sits genuinely in [0.10, 0.35] (NO 0.5 cancellation!)
        let top_theta = match bias_mode {
            0 => 1i64,
            1 => {
                let mag = ((0.55 * 2.0 * (k as f64).sqrt()).round() as i64).max(2);
                if mag % 2 == 0 { mag + 1 } else { mag }
            }
            _ => {
                let mag = ((0.95 * 2.0 * (k as f64).sqrt()).round() as i64).max(4);
                if mag % 2 == 0 { mag + 1 } else { mag }
            }
        };

        Self { n, k, w, theta, v, top_theta }
    }

    fn eval_exact_and_surrogates(&self) -> CircuitR3Stats {
        let size = 1usize << self.n;
        let mut f_tt = vec![0i8; size];

        let inv_sqrt_n = 1.0 / (2.0 * (self.n as f64).sqrt());
        let inv_sqrt_k = 1.0 / (2.0 * (self.k as f64).sqrt());
        let bot_max_scale: Vec<f64> = (0..self.k)
            .map(|j| (2 * self.n) as f64 + (self.theta[j].abs() as f64))
            .collect();
        let top_max_scale = (2 * self.k) as f64 + (self.top_theta.abs() as f64);

        struct Acc<'a> {
            c: &'a BiasedRegularMaj2,
            inv_sqrt_n: f64,
            inv_sqrt_k: f64,
            bot_max_scale: &'a [f64],
            top_max_scale: f64,
            f_tt: &'a mut [i8],
            true_sat: u64,
            poly3_exp_sum: f64,
            poly3_ptf_sat: u64,
            poly3_ptf_disagree: u64,
            comp_poly_ptf_sat: u64,
            newman_exp_sum: [f64; 3],
            newman_ptf_sat: [u64; 3],
            newman_ptf_disagree: [u64; 3],
        }

        fn dfs(acc: &mut Acc, depth: usize, mask: usize, psums: &mut [i64]) {
            let c = acc.c;
            if depth == c.n {
                let mut top_exact = 0i64;
                let mut top_lin_bot = 0.0f64;
                let mut top_deg3_bot = 0.0f64;
                let mut top_newm = [0.0f64; 3];

                for j in 0..c.k {
                    let pj = psums[j];
                    let gval: i8 = if pj >= c.theta[j] { 1 } else { -1 };
                    let vj = c.v[j];
                    top_exact += vj * (gval as i64);

                    let diff = (pj - c.theta[j]) as f64;
                    let z = diff * acc.inv_sqrt_n;
                    let u = diff / acc.bot_max_scale[j];
                    let vjf = vj as f64;

                    top_lin_bot += vjf * poly_deg1_gauss(z);
                    top_deg3_bot += vjf * poly_deg3_gauss(z);
                    top_newm[0] += vjf * newman_rational_sign(u, 2);
                    top_newm[1] += vjf * newman_rational_sign(u, 3);
                    top_newm[2] += vjf * newman_rational_sign(u, 4);
                }

                let fval: i8 = if top_exact >= c.top_theta { 1 } else { -1 };
                acc.f_tt[mask] = fval;
                if fval == 1 {
                    acc.true_sat += 1;
                }

                let z_top_lin = (top_lin_bot - (c.top_theta as f64)) * acc.inv_sqrt_k;
                acc.poly3_exp_sum += poly_deg3_gauss(z_top_lin);
                let p3_sgn: i8 = if z_top_lin >= 0.0 { 1 } else { -1 };
                if p3_sgn == 1 { acc.poly3_ptf_sat += 1; }
                if p3_sgn != fval { acc.poly3_ptf_disagree += 1; }

                let z_top_comp = (top_deg3_bot - (c.top_theta as f64)) * acc.inv_sqrt_k;
                if z_top_comp >= 0.0 { acc.comp_poly_ptf_sat += 1; }

                for di in 0..3 {
                    let u_top = (top_newm[di] - (c.top_theta as f64)) / acc.top_max_scale;
                    let r_out = newman_rational_sign(u_top, di + 2);
                    acc.newman_exp_sum[di] += r_out;
                    let r_sgn: i8 = if r_out >= 0.0 { 1 } else { -1 };
                    if r_sgn == 1 { acc.newman_ptf_sat[di] += 1; }
                    if r_sgn != fval { acc.newman_ptf_disagree[di] += 1; }
                }
                return;
            }
            for j in 0..c.k {
                psums[j] += c.w[j][depth];
            }
            dfs(acc, depth + 1, mask, psums);
            for j in 0..c.k {
                psums[j] -= 2 * c.w[j][depth];
            }
            dfs(acc, depth + 1, mask | (1usize << depth), psums);
            for j in 0..c.k {
                psums[j] += c.w[j][depth];
            }
        }

        let mut acc = Acc {
            c: self,
            inv_sqrt_n,
            inv_sqrt_k,
            bot_max_scale: &bot_max_scale,
            top_max_scale,
            f_tt: &mut f_tt,
            true_sat: 0,
            poly3_exp_sum: 0.0,
            poly3_ptf_sat: 0,
            poly3_ptf_disagree: 0,
            comp_poly_ptf_sat: 0,
            newman_exp_sum: [0.0; 3],
            newman_ptf_sat: [0; 3],
            newman_ptf_disagree: [0; 3],
        };
        let mut psums = vec![0i64; self.k];
        dfs(&mut acc, 0, 0, &mut psums);

        let true_sat = acc.true_sat;
        let poly3_exp_sum = acc.poly3_exp_sum;
        let poly3_ptf_sat = acc.poly3_ptf_sat;
        let poly3_ptf_disagree = acc.poly3_ptf_disagree;
        let comp_poly_ptf_sat = acc.comp_poly_ptf_sat;
        let newman_exp_sum = acc.newman_exp_sum;
        let newman_ptf_sat = acc.newman_ptf_sat;
        let newman_ptf_disagree = acc.newman_ptf_disagree;

        let size_f = size as f64;
        let mu_true = (true_sat as f64) / size_f;

        let f_hat = fwht_normalized(&f_tt, self.n);
        let max_fourier = f_hat.iter().map(|x| x.abs()).fold(0.0f64, f64::max);
        let f2_deg1_err = 0.5 * (1.0 - max_fourier);

        let (four_d2_capp_err, four_d2_dis) = fourier_ptf_capp(&f_tt, &f_hat, self.n, 2, mu_true);
        let (four_d3_capp_err, four_d3_dis) = fourier_ptf_capp(&f_tt, &f_hat, self.n, 3, mu_true);
        let (four_d4_capp_err, _) = fourier_ptf_capp(&f_tt, &f_hat, self.n, 4, mu_true);

        let (f3_rs_capp_err, f3_rs_pt_err) = eval_f3_razborov_smolensky(&f_tt, self.n, mu_true, 0x1337 ^ (self.k as u64));
        let rr_newman_d3_capp_err = self.eval_rr_newman_capp(self.n / 2, 32, mu_true, 0x55aa ^ (self.k as u64));

        let half_n = self.n / 2;
        let full_half = (1u64 << half_n) as f64;
        let r2 = bilinear_rank(half_n, 2) as f64;
        let r3 = bilinear_rank(half_n, 3) as f64;

        let newm_d3_err = (mu_true - (newman_ptf_sat[1] as f64) / size_f).abs();
        let poly3_ptf_err = (mu_true - (poly3_ptf_sat as f64) / size_f).abs();

        CircuitR3Stats {
            mu_true,
            poly3_exp_capp_err: (mu_true - 0.5 * (1.0 + poly3_exp_sum / size_f)).abs(),
            poly3_ptf_capp_err: poly3_ptf_err,
            max_poly3_ptf_err: poly3_ptf_err,
            poly3_ptf_disagree: (poly3_ptf_disagree as f64) / size_f,
            comp_poly_ptf_capp_err: (mu_true - (comp_poly_ptf_sat as f64) / size_f).abs(),
            newm_d2_ptf_capp_err: (mu_true - (newman_ptf_sat[0] as f64) / size_f).abs(),
            newm_d3_ptf_capp_err: newm_d3_err,
            max_newm_d3_err: newm_d3_err,
            newm_d4_ptf_capp_err: (mu_true - (newman_ptf_sat[2] as f64) / size_f).abs(),
            newm_d3_exp_capp_err: (mu_true - 0.5 * (1.0 + newman_exp_sum[1] / size_f)).abs(),
            newm_d3_ptf_disagree: (newman_ptf_disagree[1] as f64) / size_f,
            four_d2_capp_err,
            four_d3_capp_err,
            four_d4_capp_err,
            four_d2_dis,
            four_d3_dis,
            rr_newman_d3_capp_err,
            f2_deg1_err,
            f3_rs_capp_err,
            f3_rs_pt_err,
            rank_r2_compression: full_half / r2,
            rank_r3_compression: full_half / r3,
        }
    }

    fn eval_rr_newman_capp(&self, r_fix: usize, samples: usize, mu_true: f64, seed: u64) -> f64 {
        let mut rng = SplitMix64::new(seed ^ 0x9988776655443322);
        let rem_vars = self.n - r_fix;
        let sub_size = 1usize << rem_vars;
        let top_max = (2 * self.k) as f64 + (self.top_theta.abs() as f64);

        let mut mu_est_sum = 0.0f64;
        for _s in 0..samples {
            let mut perm: Vec<usize> = (0..self.n).collect();
            for i in (1..self.n).rev() {
                let idx = rng.next_usize(i + 1);
                perm.swap(i, idx);
            }
            let fixed = &perm[0..r_fix];
            let free = &perm[r_fix..self.n];

            let mut base_p = vec![0i64; self.k];
            for &vi in fixed {
                let xi = rng.next_sign();
                for j in 0..self.k {
                    base_p[j] += self.w[j][vi] * xi;
                }
            }
            let bot_rem = (2 * rem_vars) as f64;
            let mut sub_sat = 0u64;
            for mask in 0..sub_size {
                let mut top_newm = 0.0f64;
                for j in 0..self.k {
                    let mut p = base_p[j];
                    for (bp, &vi) in free.iter().enumerate() {
                        let xi = if ((mask >> bp) & 1) == 0 { 1 } else { -1 };
                        p += self.w[j][vi] * xi;
                    }
                    let diff = (p - self.theta[j]) as f64;
                    let scale = bot_rem + (base_p[j] - self.theta[j]).abs() as f64 + 1.0;
                    top_newm += (self.v[j] as f64) * newman_rational_sign(diff / scale, 3);
                }
                let u_top = (top_newm - (self.top_theta as f64)) / top_max;
                if newman_rational_sign(u_top, 3) >= 0.0 {
                    sub_sat += 1;
                }
            }
            mu_est_sum += (sub_sat as f64) / (sub_size as f64);
        }
        (mu_true - mu_est_sum / (samples as f64)).abs()
    }
}

fn fwht_inplace(a: &mut [f64], n: usize) {
    let size = 1usize << n;
    for bit in 0..n {
        let step = 1usize << bit;
        let mut i = 0;
        while i < size {
            for j in i..(i + step) {
                let u = a[j];
                let v = a[j + step];
                a[j] = u + v;
                a[j + step] = u - v;
            }
            i += step << 1;
        }
    }
}

fn fwht_normalized(tt: &[i8], n: usize) -> Vec<f64> {
    let size = 1usize << n;
    let mut a: Vec<f64> = tt.iter().map(|&v| v as f64).collect();
    fwht_inplace(&mut a, n);
    let inv = 1.0 / (size as f64);
    for x in &mut a {
        *x *= inv;
    }
    a
}

fn fourier_ptf_capp(tt: &[i8], f_hat: &[f64], n: usize, max_deg: usize, mu_true: f64) -> (f64, f64) {
    let size = 1usize << n;
    let mut poly: Vec<f64> = f_hat
        .iter()
        .enumerate()
        .map(|(mask, &c)| if (mask.count_ones() as usize) <= max_deg { c } else { 0.0 })
        .collect();
    fwht_inplace(&mut poly, n);
    let mut sat = 0u64;
    let mut disagree = 0u64;
    for mask in 0..size {
        let pred: i8 = if poly[mask] >= 0.0 { 1 } else { -1 };
        if pred == 1 { sat += 1; }
        if pred != tt[mask] { disagree += 1; }
    }
    let mu_est = (sat as f64) / (size as f64);
    ((mu_true - mu_est).abs(), (disagree as f64) / (size as f64))
}

fn eval_f3_razborov_smolensky(tt: &[i8], n: usize, mu_true: f64, seed: u64) -> (f64, f64) {
    let mut rng = SplitMix64::new(seed ^ 0xf3f3f3f3);
    let size = 1usize << n;
    let mut best_pt_err = 1.0f64;
    let mut best_capp_err = 1.0f64;

    for _trial in 0..16 {
        let mut lin = vec![0i32; n];
        for i in 0..n {
            lin[i] = (rng.next_u64() % 3) as i32;
        }
        let c0 = (rng.next_u64() % 3) as i32;
        let mut sat = 0u64;
        let mut dis = 0u64;
        let mut dis_flip = 0u64;
        for mask in 0..size {
            let mut s = c0;
            for i in 0..n {
                if ((mask >> i) & 1) == 1 {
                    s += lin[i];
                }
            }
            let r = (s % 3) * (s % 3) % 3;
            let pred: i8 = if r == 1 { 1 } else { -1 };
            if pred == 1 { sat += 1; }
            if pred != tt[mask] { dis += 1; } else { dis_flip += 1; }
        }
        let err_a = (dis as f64) / (size as f64);
        let err_b = (dis_flip as f64) / (size as f64);
        let (pt_e, mu_e) = if err_a <= err_b {
            (err_a, (sat as f64) / (size as f64))
        } else {
            (err_b, 1.0 - (sat as f64) / (size as f64))
        };
        if pt_e < best_pt_err {
            best_pt_err = pt_e;
            best_capp_err = (mu_true - mu_e).abs();
        }
    }
    (best_capp_err, best_pt_err)
}

#[derive(Default, Clone)]
struct CircuitR3Stats {
    mu_true: f64,
    poly3_exp_capp_err: f64,
    poly3_ptf_capp_err: f64,
    max_poly3_ptf_err: f64,
    poly3_ptf_disagree: f64,
    comp_poly_ptf_capp_err: f64,
    newm_d2_ptf_capp_err: f64,
    newm_d3_ptf_capp_err: f64,
    max_newm_d3_err: f64,
    newm_d4_ptf_capp_err: f64,
    newm_d3_exp_capp_err: f64,
    newm_d3_ptf_disagree: f64,
    four_d2_capp_err: f64,
    four_d3_capp_err: f64,
    four_d4_capp_err: f64,
    four_d2_dis: f64,
    four_d3_dis: f64,
    rr_newman_d3_capp_err: f64,
    f2_deg1_err: f64,
    f3_rs_capp_err: f64,
    f3_rs_pt_err: f64,
    rank_r2_compression: f64,
    rank_r3_compression: f64,
}

fn eval_ensemble_r3(n: usize, k: usize, bias_mode: usize, seed: u64, trials: usize) -> CircuitR3Stats {
    let t = trials.max(1);
    let mut acc = CircuitR3Stats::default();
    for tr in 0..t {
        let c = BiasedRegularMaj2::generate(n, k, bias_mode, seed.wrapping_add((tr as u64).wrapping_mul(10007)));
        let m = c.eval_exact_and_surrogates();
        acc.mu_true += m.mu_true;
        acc.poly3_exp_capp_err += m.poly3_exp_capp_err;
        acc.poly3_ptf_capp_err += m.poly3_ptf_capp_err;
        if m.max_poly3_ptf_err > acc.max_poly3_ptf_err {
            acc.max_poly3_ptf_err = m.max_poly3_ptf_err;
        }
        acc.poly3_ptf_disagree += m.poly3_ptf_disagree;
        acc.comp_poly_ptf_capp_err += m.comp_poly_ptf_capp_err;
        acc.newm_d2_ptf_capp_err += m.newm_d2_ptf_capp_err;
        acc.newm_d3_ptf_capp_err += m.newm_d3_ptf_capp_err;
        if m.max_newm_d3_err > acc.max_newm_d3_err {
            acc.max_newm_d3_err = m.max_newm_d3_err;
        }
        acc.newm_d4_ptf_capp_err += m.newm_d4_ptf_capp_err;
        acc.newm_d3_exp_capp_err += m.newm_d3_exp_capp_err;
        acc.newm_d3_ptf_disagree += m.newm_d3_ptf_disagree;
        acc.four_d2_capp_err += m.four_d2_capp_err;
        acc.four_d3_capp_err += m.four_d3_capp_err;
        acc.four_d4_capp_err += m.four_d4_capp_err;
        acc.four_d2_dis += m.four_d2_dis;
        acc.four_d3_dis += m.four_d3_dis;
        acc.rr_newman_d3_capp_err += m.rr_newman_d3_capp_err;
        acc.f2_deg1_err += m.f2_deg1_err;
        acc.f3_rs_capp_err += m.f3_rs_capp_err;
        acc.f3_rs_pt_err += m.f3_rs_pt_err;
        acc.rank_r2_compression = m.rank_r2_compression;
        acc.rank_r3_compression = m.rank_r3_compression;
    }
    let inv = 1.0 / (t as f64);
    acc.mu_true *= inv;
    acc.poly3_exp_capp_err *= inv;
    acc.poly3_ptf_capp_err *= inv;
    acc.poly3_ptf_disagree *= inv;
    acc.comp_poly_ptf_capp_err *= inv;
    acc.newm_d2_ptf_capp_err *= inv;
    acc.newm_d3_ptf_capp_err *= inv;
    acc.newm_d4_ptf_capp_err *= inv;
    acc.newm_d3_exp_capp_err *= inv;
    acc.newm_d3_ptf_disagree *= inv;
    acc.four_d2_capp_err *= inv;
    acc.four_d3_capp_err *= inv;
    acc.four_d4_capp_err *= inv;
    acc.four_d2_dis *= inv;
    acc.four_d3_dis *= inv;
    acc.rr_newman_d3_capp_err *= inv;
    acc.f2_deg1_err *= inv;
    acc.f3_rs_capp_err *= inv;
    acc.f3_rs_pt_err *= inv;
    acc
}

fn print_json_query(n: usize, k: usize, bias_mode: usize, seed: u64, trials: usize) {
    let m = eval_ensemble_r3(n, k, bias_mode, seed, trials);
    println!(
        "{{\"n\":{},\"k\":{},\"bias_mode\":{},\"seed\":{},\"trials\":{},\"mu_true\":{:.6},\"poly3_exp_capp_err\":{:.6},\"poly3_ptf_capp_err\":{:.6},\"max_poly3_ptf_err\":{:.6},\"poly3_ptf_disagree\":{:.6},\"comp_poly_ptf_capp_err\":{:.6},\"newm_d2_ptf_capp_err\":{:.6},\"newm_d3_ptf_capp_err\":{:.6},\"max_newm_d3_err\":{:.6},\"newm_d4_ptf_capp_err\":{:.6},\"newm_d3_exp_capp_err\":{:.6},\"newm_d3_ptf_disagree\":{:.6},\"four_d2_capp_err\":{:.6},\"four_d3_capp_err\":{:.6},\"four_d4_capp_err\":{:.6},\"four_d2_dis\":{:.6},\"four_d3_dis\":{:.6},\"rr_newman_d3_capp_err\":{:.6},\"f2_deg1_err\":{:.6},\"f3_rs_capp_err\":{:.6},\"f3_rs_pt_err\":{:.6},\"rank_r2_compression\":{:.4},\"rank_r3_compression\":{:.4}}}",
        n, k, bias_mode, seed, trials,
        m.mu_true, m.poly3_exp_capp_err, m.poly3_ptf_capp_err, m.max_poly3_ptf_err,
        m.poly3_ptf_disagree, m.comp_poly_ptf_capp_err,
        m.newm_d2_ptf_capp_err, m.newm_d3_ptf_capp_err, m.max_newm_d3_err,
        m.newm_d4_ptf_capp_err, m.newm_d3_exp_capp_err, m.newm_d3_ptf_disagree,
        m.four_d2_capp_err, m.four_d3_capp_err, m.four_d4_capp_err,
        m.four_d2_dis, m.four_d3_dis, m.rr_newman_d3_capp_err,
        m.f2_deg1_err, m.f3_rs_capp_err, m.f3_rs_pt_err,
        m.rank_r2_compression, m.rank_r3_compression
    );
}

fn run_sweep() {
    println!("bias,n,k,k_over_n,MuTrue,Poly3PTFErr,MaxPoly3Err,CompPTFErr,NewmD2Err,NewmD3Err,MaxNewmD3,NewmD4Err,FourD3Err,RRNewmD3Err,F2Deg1Err,F3RSErr,F3RSPtErr,CompR2,CompR3");
    for &bias in &[1usize, 2, 3] {
        for &n in &[8usize, 10, 12, 14] {
            let mut ks = vec![4usize, n, (3 * n) / 2, 2 * n, 3 * n, 4 * n];
            ks.sort_unstable();
            ks.dedup();
            for &k in &ks {
                let m = eval_ensemble_r3(n, k, bias, 777, 5);
                println!(
                    "{},{},{},{:.2},{:.4},{:.5},{:.5},{:.5},{:.5},{:.5},{:.5},{:.5},{:.5},{:.5},{:.5},{:.5},{:.5},{:.2},{:.2}",
                    bias, n, k, (k as f64) / (n as f64), m.mu_true,
                    m.poly3_ptf_capp_err, m.max_poly3_ptf_err, m.comp_poly_ptf_capp_err,
                    m.newm_d2_ptf_capp_err, m.newm_d3_ptf_capp_err, m.max_newm_d3_err,
                    m.newm_d4_ptf_capp_err, m.four_d3_capp_err, m.rr_newman_d3_capp_err,
                    m.f2_deg1_err, m.f3_rs_capp_err, m.f3_rs_pt_err,
                    m.rank_r2_compression, m.rank_r3_compression
                );
            }
        }
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 2 && args[1] == "--query-r3" {
        let n: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(10).clamp(6, 14);
        let k: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(16).clamp(4, 56);
        let bias: usize = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(1).min(3);
        let seed: u64 = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(777);
        let trials: usize = args.get(6).and_then(|s| s.parse().ok()).unwrap_or(5).clamp(1, 20);
        print_json_query(n, k, bias, seed, trials);
    } else {
        run_sweep();
    }
}
