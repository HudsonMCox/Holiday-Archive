// Pure-Rust Numerical Oracle: Continued Fractions, Pell's Equation x^2 - D y^2 = 1 & Hurwitz Approximation
// Zero external crates, exact u128 / i128 integer arithmetic + IEEE-754 double precision verification.

fn cf_sqrt(d: u128) -> (u128, Vec<u128>) {
    let a0 = (d as f64).sqrt().floor() as u128;
    let mut m: u128 = 0;
    let mut den: u128 = 1;
    let mut a: u128 = a0;
    let mut period = Vec::new();
    loop {
        m = den * a - m;
        den = (d - m * m) / den;
        a = (a0 + m) / den;
        period.push(a);
        if a == 2 * a0 {
            break;
        }
    }
    (a0, period)
}

fn solve_pell(d: u128) -> (u128, u128, usize) {
    let (a0, period) = cf_sqrt(d);
    let plen = period.len();
    let mut p_prev2: u128 = 0;
    let mut p_prev1: u128 = 1;
    let mut q_prev2: u128 = 1;
    let mut q_prev1: u128 = 0;

    let mut step = 0usize;
    loop {
        let a = if step == 0 { a0 } else { period[(step - 1) % plen] };
        let p = a * p_prev1 + p_prev2;
        let q = a * q_prev1 + q_prev2;
        if p * p == d * q * q + 1 {
            return (p, q, plen);
        }
        p_prev2 = p_prev1;
        p_prev1 = p;
        q_prev2 = q_prev1;
        q_prev1 = q;
        step += 1;
    }
}

fn main() {
    println!("=== WAVE-6 #5 ORACLE: CONTINUED FRACTIONS, PELL EQUATION & HURWITZ DIOPHANTINE BOUND ===");
    // 1. Famous non-trivial Pell solutions: D = 61 (Bhaskara/Fermat challenge!), D = 13, D = 19, D = 29
    let (x61, y61, per61) = solve_pell(61);
    let res61 = (x61 as i128) * (x61 as i128) - 61i128 * (y61 as i128) * (y61 as i128);
    let (x13, y13, per13) = solve_pell(13);
    let res13 = (x13 as i128) * (x13 as i128) - 13i128 * (y13 as i128) * (y13 as i128);
    let (x29, y29, per29) = solve_pell(29);
    let res29 = (x29 as i128) * (x29 as i128) - 29i128 * (y29 as i128) * (y29 as i128);
    println!(
        "[1] Exact Fundamental Pell Solutions (x^2 - D y^2 = 1): D=61 (period={}) -> x={}, y={} (res={}) | D=13 (period={}) -> ({}, {}, res={}) | D=29 (period={}) -> ({}, {}, res={})",
        per61, x61, y61, res61, per13, x13, y13, res13, per29, x29, y29, res29
    );

    // 2. Hurwitz Theorem sharp constant sqrt(5): Fibonacci convergents to phi = (1+sqrt(5))/2 vs sqrt(2)
    let phi = (1.0f64 + 5.0f64.sqrt()) * 0.5;
    let sqrt5 = 5.0f64.sqrt();
    let mut f0: u64 = 1;
    let mut f1: u64 = 1;
    let mut max_phi_q2_err = 0.0f64;
    let mut min_phi_q2_err = 1e9f64;
    let mut hurwitz_hits = 0usize;
    for _ in 0..25 {
        let p = (f0 + f1) as f64;
        let q = f1 as f64;
        let scaled = q * q * (phi - p / q).abs();
        if scaled < 1.0 / sqrt5 {
            hurwitz_hits += 1;
        }
        if scaled > max_phi_q2_err {
            max_phi_q2_err = scaled;
        }
        if scaled < min_phi_q2_err {
            min_phi_q2_err = scaled;
        }
        let next = f0 + f1;
        f0 = f1;
        f1 = next;
    }
    // Compare with rational grid search denominator q <= 1000 for sqrt(61) vs convergent x61/y61
    let cf_err61 = (61.0f64.sqrt() - (x61 as f64) / (y61 as f64)).abs();
    let mut best_naive_err = 1e9f64;
    for q in 1..=1000u64 {
        let p = ((q as f64) * 61.0f64.sqrt()).round();
        let e = (61.0f64.sqrt() - p / (q as f64)).abs();
        if e < best_naive_err {
            best_naive_err = e;
        }
    }
    println!(
        "[2] Hurwitz Sharp Constant (1/sqrt(5)={:.8}): phi convergents q^2|phi-p/q| in [{:.8}, {:.8}] (hits < 1/sqrt(5): {}/25) | sqrt(61) CF err={:.3e} vs best q<=1000 naive={:.3e}",
        1.0 / sqrt5, min_phi_q2_err, max_phi_q2_err, hurwitz_hits, cf_err61, best_naive_err
    );

    // 3. Honest Perfect-Square & Negative-Pell Wall:
    // D = 9 = 3^2 has ZERO non-trivial solutions to x^2 - 9 y^2 = 1 for y >= 1 (since (x-3y)(x+3y)=1 => y=0),
    // and x^2 - 3 y^2 = -1 has ZERO integer solutions (mod 3 wall: x^2 == 2 mod 3 impossible!).
    let mut sq_sols = 0usize;
    for y in 1..=10000i64 {
        let rhs = 9 * y * y + 1;
        let x = (rhs as f64).sqrt().round() as i64;
        if x * x == rhs {
            sq_sols += 1;
        }
    }
    let mut neg_pell3_sols = 0usize;
    for y in 0..=10000i64 {
        let rhs = 3 * y * y - 1;
        if rhs >= 0 {
            let x = (rhs as f64).sqrt().round() as i64;
            if x * x == rhs {
                neg_pell3_sols += 1;
            }
        }
    }
    println!(
        "[3] Honest Degenerate & Mod-3 Obstruction Walls: square D=9 non-trivial Pell sols (y<=10000)={} | negative Pell x^2 - 3 y^2 = -1 sols (y<=10000)={} (x^2 == 2 mod 3 impossible!)",
        sq_sols, neg_pell3_sols
    );
}
