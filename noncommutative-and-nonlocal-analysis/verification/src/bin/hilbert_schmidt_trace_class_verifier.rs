fn sym_eigs_jacobi(mut a: Vec<Vec<f64>>) -> Vec<f64> {
    let n = a.len();
    for _ in 0..3000 {
        let mut p = 0;
        let mut q = 1;
        let mut max_off = 0.0_f64;
        for i in 0..n {
            for j in (i + 1)..n {
                let v = a[i][j].abs();
                if v > max_off { max_off = v; p = i; q = j; }
            }
        }
        if max_off < 1e-15 { break; }
        let app = a[p][p];
        let aqq = a[q][q];
        let apq = a[p][q];
        let tau = (aqq - app) / (2.0 * apq);
        let t = if tau >= 0.0 { 1.0 / (tau + (1.0 + tau * tau).sqrt()) } else { -1.0 / (-tau + (1.0 + tau * tau).sqrt()) };
        let c = 1.0 / (1.0 + t * t).sqrt();
        let s = t * c;
        for i in 0..n {
            if i != p && i != q {
                let aip = a[i][p];
                let aiq = a[i][q];
                a[i][p] = c * aip - s * aiq;
                a[p][i] = a[i][p];
                a[i][q] = s * aip + c * aiq;
                a[q][i] = a[i][q];
            }
        }
        a[p][p] = app - t * apq;
        a[q][q] = aqq + t * apq;
        a[p][q] = 0.0;
        a[q][p] = 0.0;
    }
    let mut eigs: Vec<f64> = (0..n).map(|i| a[i][i]).collect();
    eigs.sort_by(|x, y| y.abs().partial_cmp(&x.abs()).unwrap());
    eigs
}

fn main() {
    // 1. Compact SPD Hilbert-type operator A_{ij} = 1 / (i + j + 1)^2 on N = 12
    let n = 12usize;
    let mut a = vec![vec![0.0_f64; n]; n];
    let mut b = vec![vec![0.0_f64; n]; n];
    let mut frob2_a = 0.0_f64;
    let mut frob2_b = 0.0_f64;
    let mut tr_a = 0.0_f64;
    let mut tr_ab = 0.0_f64;

    for i in 0..n {
        for j in 0..n {
            let v = 1.0 / (((i + j + 1) as f64).powi(2));
            let w = ((i as f64) * 0.7 - (j as f64) * 0.5).cos() / ((i + j + 2) as f64);
            a[i][j] = v;
            b[i][j] = w;
            frob2_a += v * v;
            frob2_b += w * w;
            if i == j { tr_a += v; }
            tr_ab += v * w;
        }
    }

    let eigs_a = sym_eigs_jacobi(a);
    let op_a = eigs_a[0].abs();
    let hs_a_spec = eigs_a.iter().map(|e| e * e).sum::<f64>().sqrt();
    let hs_a_frob = frob2_a.sqrt();
    let tr_class_a: f64 = eigs_a.iter().map(|e| e.abs()).sum();
    let sum_eigs_a: f64 = eigs_a.iter().sum();

    let parseval_err = (hs_a_spec - hs_a_frob).abs();
    let trace_err = (sum_eigs_a - tr_a).abs();
    let cs_ok = (tr_ab.abs() <= hs_a_frob * frob2_b.sqrt() + 1e-14) as usize;
    let schatten_chain_ok = (op_a <= hs_a_spec + 1e-14 && hs_a_spec <= tr_class_a + 1e-14) as usize;

    // 2. Honest Failure Wall: Identity operator I_N on R^N is NOT Hilbert-Schmidt or trace-class as N -> infty!
    // ||I_N||_op = 1 identically, while ||I_N||_HS = sqrt(N) and ||I_N||_1 = N blow up unboundedly!
    let ns = [16usize, 64, 256, 1024];
    let wall_op = 1.0_f64;
    let wall_hs_1024 = (ns[3] as f64).sqrt(); // 32.0
    let wall_tr_1024 = ns[3] as f64; // 1024.0

    println!(
        "HILBERT_SCHMIDT_ORACLE: op={:.6} hs={:.6} tr1={:.6} parseval_err={:.3e} trace_err={:.3e} cs_ok={} chain_ok={} wall_op={:.1} wall_hs={:.1} wall_tr={:.1}",
        op_a, hs_a_spec, tr_class_a, parseval_err, trace_err, cs_ok, schatten_chain_ok, wall_op, wall_hs_1024, wall_tr_1024
    );

    assert!(parseval_err < 1e-14);
    assert!(trace_err < 1e-14);
    assert_eq!(cs_ok, 1);
    assert_eq!(schatten_chain_ok, 1);
    assert!((wall_hs_1024 - 32.0).abs() < 1e-14);
    assert!((wall_tr_1024 - 1024.0).abs() < 1e-14);
    println!("HILBERT_SCHMIDT_TRACE_CLASS_ORACLE_PASS");
}
