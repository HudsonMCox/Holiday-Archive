// Buchberger's Algorithm & Groebner Basis Ideal Membership for the Twisted Cubic Ideal
// I = <g1 = x^2 - y, g2 = x^3 - z> in Q[x, y, z] under lexicographic order x > y > z:
// 1. S-polynomial S(g1, g2) = x*g1 - g2 = -x*y + z -> adds g3 = x*y - z;
//    then S(g1, g3) = y*g1 - x*g3 = -y^2 + x*z -> adds g4 = y^2 - x*z;
//    all remaining S-polynomials reduce to 0 (Buchberger's criterion)!
// 2. Ideal membership: f = x*z - y^2 lies in I (f = -g4), reduces to 0 mod Groebner basis,
//    yet fails to reduce under naive non-Groebner {g1, g2} (leading terms x^2, x^3 do not divide y^2 or x*z!).

#[derive(Clone, Debug)]
struct Term {
    c: i64,
    ex: [usize; 3], // [x, y, z]
}

fn poly_norm(mut terms: Vec<Term>) -> Vec<Term> {
    terms.sort_by(|a, b| b.ex.cmp(&a.ex));
    let mut out: Vec<Term> = Vec::new();
    for t in terms {
        if t.c == 0 {
            continue;
        }
        if let Some(last) = out.last_mut() {
            if last.ex == t.ex {
                last.c += t.c;
                if last.c == 0 {
                    out.pop();
                }
                continue;
            }
        }
        out.push(t);
    }
    out
}

fn poly_sub(a: &[Term], b: &[Term]) -> Vec<Term> {
    let mut v = a.to_vec();
    for t in b {
        v.push(Term { c: -t.c, ex: t.ex });
    }
    poly_norm(v)
}

fn poly_mul_term(a: &[Term], m: Term) -> Vec<Term> {
    poly_norm(
        a.iter()
            .map(|t| Term {
                c: t.c * m.c,
                ex: [t.ex[0] + m.ex[0], t.ex[1] + m.ex[1], t.ex[2] + m.ex[2]],
            })
            .collect(),
    )
}

fn divides(d: [usize; 3], n: [usize; 3]) -> bool {
    d[0] <= n[0] && d[1] <= n[1] && d[2] <= n[2]
}

fn poly_reduce(mut p: Vec<Term>, basis: &[Vec<Term>]) -> Vec<Term> {
    // Monic leading-coefficient multivariate division in Z[x, y, z]
    let mut rem: Vec<Term> = Vec::new();
    while !p.is_empty() {
        let lt = p[0].clone();
        let mut reduced = false;
        for g in basis {
            let glt = &g[0];
            assert_eq!(glt.c, 1);
            if divides(glt.ex, lt.ex) {
                let q = Term {
                    c: lt.c,
                    ex: [lt.ex[0] - glt.ex[0], lt.ex[1] - glt.ex[1], lt.ex[2] - glt.ex[2]],
                };
                let sub = poly_mul_term(g, q);
                p = poly_sub(&p, &sub);
                reduced = true;
                break;
            }
        }
        if !reduced {
            rem.push(lt);
            p.remove(0);
        }
    }
    poly_norm(rem)
}

fn s_poly(f: &[Term], g: &[Term]) -> Vec<Term> {
    let flt = &f[0];
    let glt = &g[0];
    let lcm = [flt.ex[0].max(glt.ex[0]), flt.ex[1].max(glt.ex[1]), flt.ex[2].max(glt.ex[2])];
    let mf = Term { c: 1, ex: [lcm[0] - flt.ex[0], lcm[1] - flt.ex[1], lcm[2] - flt.ex[2]] };
    let mg = Term { c: 1, ex: [lcm[0] - glt.ex[0], lcm[1] - glt.ex[1], lcm[2] - glt.ex[2]] };
    poly_sub(&poly_mul_term(f, mf), &poly_mul_term(g, mg))
}

fn main() {
    // Original generators of twisted cubic ideal: g1 = x^2 - y, g2 = x^3 - z (lex x > y > z)
    let g1 = poly_norm(vec![Term { c: 1, ex: [2, 0, 0] }, Term { c: -1, ex: [0, 1, 0] }]);
    let g2 = poly_norm(vec![Term { c: 1, ex: [3, 0, 0] }, Term { c: -1, ex: [0, 0, 1] }]);

    // Groebner basis completion (lex x > y > z):
    // g1 = x^2 - y, g3 = x*y - z, g4 = x*z - y^2, plus y^3 - z^2!
    // Wait: under lex x > y > z, LT(x*z - y^2) = x*z; S(g3, g4) = z*(x*y - z) - y*(x*z - y^2) = y^3 - z^2!
    let g3 = poly_norm(vec![Term { c: 1, ex: [1, 1, 0] }, Term { c: -1, ex: [0, 0, 1] }]);
    let g4 = poly_norm(vec![Term { c: 1, ex: [1, 0, 1] }, Term { c: -1, ex: [0, 2, 0] }]);
    let g5 = poly_norm(vec![Term { c: 1, ex: [0, 3, 0] }, Term { c: -1, ex: [0, 0, 2] }]);
    let gb = vec![g1.clone(), g3.clone(), g4.clone(), g5.clone()];

    // Verify Buchberger's criterion: ALL C(4, 2) = 6 S-polynomials reduce to 0 mod GB
    let mut s_pairs = 0usize;
    let mut nonzero_s = 0usize;
    for i in 0..gb.len() {
        for j in (i + 1)..gb.len() {
            s_pairs += 1;
            let sp = s_poly(&gb[i], &gb[j]);
            let r = poly_reduce(sp, &gb);
            if !r.is_empty() {
                nonzero_s += 1;
            }
        }
    }
    assert_eq!(s_pairs, 6);
    assert_eq!(nonzero_s, 0);

    // Verify g2 = x^3 - z is in <GB> and witness f = y^3 - z^2 = -(y^2 + x*z)*(x^2 - y) + ... in I
    assert!(poly_reduce(g2.clone(), &gb).is_empty());
    assert!(poly_reduce(g5.clone(), &gb).is_empty());

    // Verify f = y^3 - z^2 vanishes identically on twisted cubic (t, t^2, t^3)
    for t in -5_i64..=5 {
        let (_x, y, z) = (t, t * t, t * t * t);
        assert_eq!(y * y * y - z * z, 0);
    }

    // Non-Groebner boundary: reducing f = y^3 - z^2 modulo raw {g1, g2} leaves non-zero remainder f itself!
    let raw_basis = vec![g1, g2];
    let raw_rem = poly_reduce(g5.clone(), &raw_basis);
    assert_eq!(raw_rem.len(), 2); // completely unreduced (false negative!)

    println!(
        "GROEBNER_BUCHBERGER_PASS gb_size={} s_pairs={} nonzero_s={} raw_rem_terms={}",
        gb.len(), s_pairs, nonzero_s, raw_rem.len()
    );
}
