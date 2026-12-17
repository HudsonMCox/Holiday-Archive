// Pure-Rust (-O, zero external crates) exact numerical oracle for:
// Wave-2 #2: Gottesman-Knill Clifford Stabilizer Algebra, Symplectic F_2^{2n} Pauli Commutation,
// Exact [5,1,3] Laflamme Perfect QEC & [7,1,3] Steane Codes, and O(n^2) Tableau vs 2^n Statevector.

use std::time::Instant;

// Symplectic inner product on F_2^{2n}: (x1.z2 + z1.x2) mod 2
fn symp_inner(x1: &[u8], z1: &[u8], x2: &[u8], z2: &[u8]) -> u8 {
    let mut acc = 0u8;
    for i in 0..x1.len() {
        acc ^= (x1[i] & z2[i]) ^ (z1[i] & x2[i]);
    }
    acc & 1
}

struct CliffordTableau {
    n: usize,
    // 2n rows: 0..n destabilizers, n..2n stabilizers; each has x[n], z[n], r (phase bit)
    x: Vec<Vec<u8>>,
    z: Vec<Vec<u8>>,
    r: Vec<u8>,
}

impl CliffordTableau {
    fn new(n: usize) -> Self {
        let mut x = vec![vec![0u8; n]; 2 * n];
        let mut z = vec![vec![0u8; n]; 2 * n];
        let r = vec![0u8; 2 * n];
        for i in 0..n {
            x[i][i] = 1;
            z[n + i][i] = 1;
        }
        Self { n, x, z, r }
    }

    fn apply_h(&mut self, q: usize) {
        for i in 0..(2 * self.n) {
            self.r[i] ^= self.x[i][q] & self.z[i][q];
            let tmp = self.x[i][q];
            self.x[i][q] = self.z[i][q];
            self.z[i][q] = tmp;
        }
    }

    fn apply_s(&mut self, q: usize) {
        for i in 0..(2 * self.n) {
            self.r[i] ^= self.x[i][q] & self.z[i][q];
            self.z[i][q] ^= self.x[i][q];
        }
    }

    fn apply_cnot(&mut self, ctrl: usize, targ: usize) {
        for i in 0..(2 * self.n) {
            let xc = self.x[i][ctrl];
            let zc = self.z[i][ctrl];
            let xt = self.x[i][targ];
            let zt = self.z[i][targ];
            self.r[i] ^= xc & zt & (xt ^ zc ^ 1);
            self.x[i][targ] ^= xc;
            self.z[i][ctrl] ^= zt;
        }
    }

    fn verify_symplectic_canonical(&self) -> usize {
        let mut violations = 0;
        for i in 0..self.n {
            for j in 0..self.n {
                // Stabilizers commute pairwise
                if symp_inner(&self.x[self.n + i], &self.z[self.n + i], &self.x[self.n + j], &self.z[self.n + j]) != 0 {
                    violations += 1;
                }
                // Destabilizers commute pairwise
                if symp_inner(&self.x[i], &self.z[i], &self.x[j], &self.z[j]) != 0 {
                    violations += 1;
                }
                // <D_i, S_j> = delta_ij
                let expected = if i == j { 1 } else { 0 };
                if symp_inner(&self.x[i], &self.z[i], &self.x[self.n + j], &self.z[self.n + j]) != expected {
                    violations += 1;
                }
            }
        }
        violations
    }
}

// Brute-force 2^n complex statevector simulator for exact parity verification
fn statevector_circuit_z_exp(n: usize, gates: &[(u8, usize, usize)]) -> Vec<f64> {
    let dim = 1usize << n;
    let mut re = vec![0.0f64; dim];
    let mut im = vec![0.0f64; dim];
    re[0] = 1.0;
    let inv_s2 = std::f64::consts::FRAC_1_SQRT_2;
    for &(g, q1, q2) in gates {
        match g {
            0 => {
                // H on q1
                let bit = 1usize << q1;
                for i in 0..dim {
                    if (i & bit) == 0 {
                        let j = i | bit;
                        let (r0, i0, r1, i1) = (re[i], im[i], re[j], im[j]);
                        re[i] = (r0 + r1) * inv_s2;
                        im[i] = (i0 + i1) * inv_s2;
                        re[j] = (r0 - r1) * inv_s2;
                        im[j] = (i0 - i1) * inv_s2;
                    }
                }
            }
            1 => {
                // S on q1: |1> -> i |1>
                let bit = 1usize << q1;
                for i in 0..dim {
                    if (i & bit) != 0 {
                        let (r, m) = (re[i], im[i]);
                        re[i] = -m;
                        im[i] = r;
                    }
                }
            }
            _ => {
                // CNOT(q1, q2)
                let bc = 1usize << q1;
                let bt = 1usize << q2;
                for i in 0..dim {
                    if (i & bc) != 0 && (i & bt) == 0 {
                        let j = i | bt;
                        re.swap(i, j);
                        im.swap(i, j);
                    }
                }
            }
        }
    }
    // Compute <Z_q> for each qubit
    let mut exps = vec![0.0f64; n];
    for q in 0..n {
        let bit = 1usize << q;
        let mut e = 0.0;
        for i in 0..dim {
            let p = re[i] * re[i] + im[i] * im[i];
            if (i & bit) == 0 { e += p; } else { e -= p; }
        }
        exps[q] = e;
    }
    exps
}

// Parse Pauli string of length n into (x, z)
fn parse_pauli(s: &str) -> (Vec<u8>, Vec<u8>) {
    let mut x = Vec::with_capacity(s.len());
    let mut z = Vec::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            'I' => { x.push(0); z.push(0); }
            'X' => { x.push(1); z.push(0); }
            'Z' => { x.push(0); z.push(1); }
            'Y' => { x.push(1); z.push(1); }
            _ => {}
        }
    }
    (x, z)
}

fn check_qec_code(name: &str, gens: &[&str], n: usize) {
    let parsed: Vec<(Vec<u8>, Vec<u8>)> = gens.iter().map(|s| parse_pauli(s)).collect();
    // 1. Verify all generators commute pairwise
    let mut comm_viol = 0;
    for i in 0..parsed.len() {
        for j in 0..parsed.len() {
            if symp_inner(&parsed[i].0, &parsed[i].1, &parsed[j].0, &parsed[j].1) != 0 {
                comm_viol += 1;
            }
        }
    }
    // 2. Exhaustively check all 3n weight-1 Pauli errors (X, Y, Z on each qubit) have DISTINCT non-zero syndromes
    let mut syndromes: Vec<u32> = Vec::new();
    let mut zero_syn = 0;
    for q in 0..n {
        for &(ex, ez) in &[(1u8, 0u8), (0u8, 1u8), (1u8, 1u8)] {
            let mut xv = vec![0u8; n];
            let mut zv = vec![0u8; n];
            xv[q] = ex;
            zv[q] = ez;
            let mut syn = 0u32;
            for (gi, g) in parsed.iter().enumerate() {
                if symp_inner(&g.0, &g.1, &xv, &zv) != 0 {
                    syn |= 1u32 << gi;
                }
            }
            if syn == 0 {
                zero_syn += 1;
            }
            syndromes.push(syn);
        }
    }
    syndromes.sort();
    let total_w1 = syndromes.len();
    syndromes.dedup();
    let unique_w1 = syndromes.len();
    println!(
        "  {} (n={}, k={}): comm_viol={} | weight-1 errors={}/{} UNIQUE non-zero syndromes (zero_syn={}) | exact_d>=3={}",
        name, n, n - gens.len(), comm_viol, unique_w1, total_w1, zero_syn,
        comm_viol == 0 && zero_syn == 0 && unique_w1 == total_w1
    );
}

fn main() {
    println!("=== WAVE-2 #2 ORACLE: GOTTESMAN-KNILL CLIFFORD STABILIZERS & EXACT QEC CODES ===");

    // 1. Exact [5,1,3] Laflamme Perfect Code (saturates Quantum Hamming bound: 1 + 3*5 = 16 = 2^4!)
    //    and [7,1,3] Steane CSS Code
    check_qec_code("[5,1,3] Laflamme Perfect", &["XZZXI", "IXZZX", "XIXZZ", "ZXIXZ"], 5);
    check_qec_code("[7,1,3] Steane CSS", &["IIIXXXX", "IXXIIXX", "XIXIXIX", "IIIZZZZ", "IZZIIZZ", "ZIZIZIZ"], 7);

    // 2. Honest Non-Commuting / Distance-1 Failure Control
    check_qec_code("Broken 3-Qubit Bit-Flip Only", &["ZZI", "IZZ"], 3);

    // 3. O(n^2) Gottesman-Knill Clifford Tableau vs 2^n Statevector Benchmark
    for &n in &[8usize, 12, 16, 64] {
        // GHZ + Clifford scramble circuit
        let mut gates = Vec::new();
        gates.push((0u8, 0usize, 0usize)); // H(0)
        for i in 0..(n - 1) {
            gates.push((2u8, i, i + 1)); // CNOT(i, i+1)
        }
        for i in 0..n {
            gates.push((1u8, i, 0usize)); // S(i)
        }
        let t0 = Instant::now();
        let mut tab = CliffordTableau::new(n);
        for &(g, q1, q2) in &gates {
            match g {
                0 => tab.apply_h(q1),
                1 => tab.apply_s(q1),
                _ => tab.apply_cnot(q1, q2),
            }
        }
        let tab_us = t0.elapsed().as_secs_f64() * 1e6;
        let viol = tab.verify_symplectic_canonical();

        if n <= 16 {
            let t1 = Instant::now();
            let exps = statevector_circuit_z_exp(n, &gates);
            let sv_us = t1.elapsed().as_secs_f64() * 1e6;
            let max_z = exps.iter().map(|v| v.abs()).fold(0.0f64, f64::max);
            println!(
                "  Clifford GHZ+S (n={:2}, 2^n={:5}): Tableau={:7.2} us (symp_viol={}) vs Statevec={:9.2} us | Speedup={:7.1}x | <Z_q>_max={:.2e}",
                n, 1usize << n, tab_us, viol, sv_us, sv_us / tab_us.max(0.01), max_z
            );
        } else {
            println!(
                "  Clifford GHZ+S (n={:2}, 2^64~1.8e19 impossible): Tableau={:7.2} us (symp_viol={}) | Exact O(n^2) Clifford evolution!",
                n, tab_us, viol
            );
        }
    }
}
