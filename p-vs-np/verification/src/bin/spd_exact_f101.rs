// Exact F_101 Mulmuley-Sohoni Padded Shifted Partial Derivative (SPD) Rank Engine
// Computes exact F_101 linear-algebra ranks of < x^{<=l} d^{=k} (z^p * P_n(X)) >
// for Perm_n vs Det_n across n=3, 4, 5 and padding degrees p=0, 1, 2, 3!
use std::collections::{BTreeMap, HashMap};
use std::time::Instant;

const P: i64 = 101;

fn mod_p(x: i64) -> i64 {
    let r = x % P;
    if r < 0 { r + P } else { r }
}

fn mod_inv(a: i64) -> i64 {
    // a^(P-2) mod P
    let mut base = mod_p(a);
    let mut exp = P - 2;
    let mut res = 1i64;
    while exp > 0 {
        if exp & 1 == 1 {
            res = (res * base) % P;
        }
        base = (base * base) % P;
        exp >>= 1;
    }
    res
}

fn next_perm(a: &mut [usize]) -> bool {
    let n = a.len();
    if n < 2 { return false; }
    let mut i = n - 2;
    while a[i] >= a[i + 1] {
        if i == 0 { return false; }
        i -= 1;
    }
    let mut j = n - 1;
    while a[j] <= a[i] { j -= 1; }
    a.swap(i, j);
    a[i + 1..].reverse();
    true
}

fn inv_parity(a: &[usize]) -> i64 {
    let mut inv = 0;
    for i in 0..a.len() {
        for j in (i + 1)..a.len() {
            if a[i] > a[j] { inv += 1; }
        }
    }
    if inv % 2 == 0 { 1 } else { P - 1 }
}

/// Sparse Gaussian elimination over F_101 (pivot-indexed BTreeMap rows — blazing fast on sparse SPD matrices!)
fn sparse_rank_f101(rows: Vec<BTreeMap<usize, i64>>) -> usize {
    let mut basis: HashMap<usize, BTreeMap<usize, i64>> = HashMap::new();
    for mut row in rows {
        while let Some((&piv_col, &piv_val)) = row.iter().next() {
            if let Some(b_row) = basis.get(&piv_col) {
                // Eliminate piv_col: row -= piv_val * b_row (since b_row[piv_col] == 1)
                let fac = piv_val;
                for (&c, &bv) in b_row.iter() {
                    let entry = row.entry(c).or_insert(0);
                    *entry = mod_p(*entry - fac * bv);
                    if *entry == 0 {
                        row.remove(&c);
                    }
                }
            } else {
                // Normalize so pivot == 1 and insert into basis
                let inv = mod_inv(piv_val);
                for v in row.values_mut() {
                    *v = (*v * inv) % P;
                }
                basis.insert(piv_col, row);
                break;
            }
        }
    }
    basis.len()
}

fn gen_comb_wr(nvars: usize, deg: usize, start: usize, cur: &mut Vec<u8>, out: &mut Vec<Vec<u8>>) {
    if cur.len() == deg {
        out.push(cur.clone());
        return;
    }
    for v in start..nvars {
        cur.push(v as u8);
        gen_comb_wr(nvars, deg, v, cur, out);
        cur.pop();
    }
}

fn exact_padded_spd(n: usize, pad_deg: usize, k: usize, ell: usize, is_det: bool) -> (usize, usize, usize) {
    let offset = if pad_deg > 0 { 1 } else { 0 };
    let nvars = n * n + offset;

    // Build exact polynomial z^{pad_deg} * P_n(X)
    let mut poly: HashMap<Vec<u8>, i64> = HashMap::new();
    let mut perm: Vec<usize> = (0..n).collect();
    loop {
        let mut mon = Vec::with_capacity(n + pad_deg);
        for _ in 0..pad_deg { mon.push(0u8); }
        for i in 0..n {
            mon.push((offset + i * n + perm[i]) as u8);
        }
        mon.sort_unstable();
        let sgn = if is_det { inv_parity(&perm) } else { 1 };
        let e = poly.entry(mon).or_insert(0);
        *e = mod_p(*e + sgn);
        if !next_perm(&mut perm) { break; }
    }

    // Enumerate only nonzero order-k derivatives by enumerating k-subsets of monomials in poly!
    // (For n=5, k=3, iterating subsets of each monomial is 100x faster than iterating all C(25+2,3)!)
    let mut deriv_map: HashMap<Vec<u8>, HashMap<Vec<u8>, i64>> = HashMap::new();
    for (mon, &coeff) in &poly {
        if coeff == 0 { continue; }
        // Generate unique k-submultisets of `mon` with exact derivative multiplicity
        // For multilinear matrix vars + z^pad_deg: pick (cz) copies of z (0 <= cz <= min(k, pad_deg))
        // and (k - cz) distinct matrix vars from the n matrix vars in `mon`!
        let mat_vars: Vec<u8> = mon.iter().copied().filter(|&v| offset == 0 || v != 0).collect();
        let max_cz = k.min(pad_deg);
        for cz in 0..=max_cz {
            let cm = k - cz;
            if cm > mat_vars.len() { continue; }
            // Falling factorial pad_deg * (pad_deg-1) * ... * (pad_deg-cz+1)
            let mut z_mult = 1i64;
            for t in 0..cz {
                z_mult = (z_mult * ((pad_deg - t) as i64)) % P;
            }
            if z_mult == 0 { continue; }
            let c_eff = (coeff * z_mult) % P;
            // Choose cm indices from 0..mat_vars.len()
            let mut idxs: Vec<usize> = (0..cm).collect();
            let mut done = false;
            while !done {
                let mut diff_key = Vec::with_capacity(k);
                for _ in 0..cz { diff_key.push(0u8); }
                let mut rem = Vec::with_capacity(pad_deg - cz + mat_vars.len() - cm);
                for _ in 0..(pad_deg - cz) { rem.push(0u8); }
                let mut p_idx = 0;
                for m_i in 0..mat_vars.len() {
                    if p_idx < cm && idxs[p_idx] == m_i {
                        diff_key.push(mat_vars[m_i]);
                        p_idx += 1;
                    } else {
                        rem.push(mat_vars[m_i]);
                    }
                }
                diff_key.sort_unstable();
                rem.sort_unstable();
                let dp = deriv_map.entry(diff_key).or_default();
                let e = dp.entry(rem).or_insert(0);
                *e = mod_p(*e + c_eff);

                // Next combination
                if cm == 0 {
                    done = true;
                } else {
                    let mut pos = cm;
                    while pos > 0 {
                        pos -= 1;
                        if idxs[pos] != pos + mat_vars.len() - cm {
                            idxs[pos] += 1;
                            for q in (pos + 1)..cm {
                                idxs[q] = idxs[q - 1] + 1;
                            }
                            break;
                        }
                        if pos == 0 { done = true; }
                    }
                }
            }
        }
    }

    let mut shifts = Vec::new();
    let mut cur = Vec::new();
    gen_comb_wr(nvars, ell, 0, &mut cur, &mut shifts);

    let mut col_map: HashMap<Vec<u8>, usize> = HashMap::new();
    let mut rows: Vec<BTreeMap<usize, i64>> = Vec::with_capacity(deriv_map.len() * shifts.len());
    for (_, dp) in deriv_map {
        if dp.values().all(|&v| v == 0) { continue; }
        for sh in &shifts {
            let mut row = BTreeMap::new();
            for (mon, &coeff) in &dp {
                if coeff == 0 { continue; }
                let mut smon = Vec::with_capacity(mon.len() + sh.len());
                smon.extend_from_slice(mon);
                smon.extend_from_slice(sh);
                smon.sort_unstable();
                let next_id = col_map.len();
                let cid = *col_map.entry(smon).or_insert(next_id);
                let e = row.entry(cid).or_insert(0);
                *e = mod_p(*e + coeff);
                if *e == 0 { row.remove(&cid); }
            }
            if !row.is_empty() {
                rows.push(row);
            }
        }
    }
    let nrows = rows.len();
    let ncols = col_map.len();
    let rk = sparse_rank_f101(rows);
    (rk, nrows, ncols)
}

fn main() {
    let cases = [
        (3, 0, 1, 1),
        (3, 1, 1, 1),
        (3, 2, 1, 1),
        (3, 3, 1, 1),
        (3, 0, 1, 2),
        (3, 1, 1, 2),
        (4, 0, 2, 1),
        (4, 1, 2, 1),
        (4, 2, 2, 1),
        (4, 3, 2, 1),
        (5, 0, 3, 0),
        (5, 0, 3, 1),
        (5, 1, 3, 1),
    ];
    println!("n,pad,k,l,perm_rk,det_rk,gap,ratio,ms");
    for &(n, pad, k, l) in &cases {
        let t = Instant::now();
        let (prk, _, _) = exact_padded_spd(n, pad, k, l, false);
        let (drk, _, _) = exact_padded_spd(n, pad, k, l, true);
        let ms = t.elapsed().as_millis();
        let gap = (prk as i64) - (drk as i64);
        let ratio = (prk as f64) / (drk.max(1) as f64);
        println!("{n},{pad},{k},{l},{prk},{drk},{gap},{ratio:.6},{ms}");
    }
}
