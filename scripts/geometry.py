#!/usr/bin/env python3
"""Inner-product geometry of revdot, and its consequences for folding.

Checks every computational claim of paper.md, Sections 2.4 and 6:

 1. revdot(a, b) = <a, J b> with J the reversal; J is a symmetric orthogonal
    involution, and the coordinate basis is a hyperbolic (Witt) basis:
    revdot(e_i, e_j) = 1 iff i + j = L - 1.
 2. Over R: revdot(a, a) = |a_+|^2 - |a_-|^2 with a_+- = (a +- J a)/2, so the
    form has split signature (ceil(L/2), floor(L/2)). Checked over Z (scaled
    by 4 to stay integral).
 3. Over the Pallas field (p = 1 mod 4): T = ((1+i) I + (1-i) J)/2, i^2 = -1,
    satisfies T = T^t and T^2 = J, hence revdot(a, b) = <T a, T b>.
 4. Adjoint of the dilation D_z (Ragu's r(zX)): revdot(D_z a, b) =
    revdot(a, z^{L-1} D_{1/z} b).
 5. Ragu's structured vector r = c || rev(a) || b || rev(d): revdot(r, r) =
    2<a, b> + 2<c, d>, i.e. two hyperbolic pairings of Lagrangian blocks.
 6. Known Gram entries cost nothing: k claims with pairwise revdot-orthogonal
    supports fold with zero cross terms; claims sharing a vector merge for
    free (the trick Ragu uses for bonding claims).
 7. Weight varieties: dim(V.V) for one- and two-parameter weight families,
    against the Castelnuovo-type bound C(k+1,2) - C(k-r,2) (r = dimension of
    the weight variety).
 8. Equality in Lemma 5.4 for univariate weights, exhaustively over small
    prime fields: dim(V.V) = 2k - 1 iff V = g * span{s^i t^(k-1-i)}.

Run: python3 -I geometry.py   (about one minute; standard library only)
"""

import itertools
import random

P = 0x40000000000000000000000000000000224698FC0994A8DD8C46EB2100000001
rng = random.Random(11)


def revdot(a, b, p=None):
    s = sum(x * y for x, y in zip(a, reversed(b)))
    return s % p if p else s


def dot(a, b, p=None):
    s = sum(x * y for x, y in zip(a, b))
    return s % p if p else s


def sqrt_minus_one(p):
    # p = 1 mod 4: c^((p-1)/4) for a non-residue c is a square root of -1
    for c in range(2, 1000):
        if pow(c, (p - 1) // 2, p) == p - 1:
            i = pow(c, (p - 1) // 4, p)
            assert i * i % p == p - 1
            return i
    raise ValueError


def check_hyperbolic(L):
    for i in range(L):
        for j in range(L):
            ei = [int(t == i) for t in range(L)]
            ej = [int(t == j) for t in range(L)]
            assert revdot(ei, ej) == int(i + j == L - 1)
    return True


def check_signature(L, trials=200):
    for _ in range(trials):
        a = [rng.randrange(-50, 51) for _ in range(L)]
        ja = a[::-1]
        ap = [x + y for x, y in zip(a, ja)]  # 2 a_+
        am = [x - y for x, y in zip(a, ja)]  # 2 a_-
        assert 4 * revdot(a, a) == dot(ap, ap) - dot(am, am)
    return (L + 1) // 2, L // 2


def check_T(L, trials=50):
    i = sqrt_minus_one(P)
    half = pow(2, P - 2, P)
    alpha = (1 + i) * half % P
    beta = (1 - i) * half % P

    def T(a):  # T a = alpha a + beta J a
        return [(alpha * x + beta * y) % P for x, y in zip(a, a[::-1])]

    for _ in range(trials):
        a = [rng.randrange(P) for _ in range(L)]
        b = [rng.randrange(P) for _ in range(L)]
        assert T(T(a)) == a[::-1]  # T^2 = J
        assert dot(T(a), b, P) == dot(a, T(b), P)  # T symmetric
        assert revdot(a, b, P) == dot(T(a), T(b), P)
    iso = [1, i]  # a nonzero vector of square length 0 for the dot product
    assert dot(iso, iso, P) == 0
    return True


def check_adjoint(L, trials=50):
    for _ in range(trials):
        z = rng.randrange(1, P)
        zi = pow(z, P - 2, P)
        a = [rng.randrange(P) for _ in range(L)]
        b = [rng.randrange(P) for _ in range(L)]
        dza = [x * pow(z, t, P) % P for t, x in enumerate(a)]
        adj = [pow(z, L - 1, P) * x * pow(zi, t, P) % P
               for t, x in enumerate(b)]
        assert revdot(dza, b, P) == revdot(a, adj, P)
    return True


def check_structured(n, trials=50):
    for _ in range(trials):
        a, b, c, d = ([rng.randrange(P) for _ in range(n)] for _ in range(4))
        r = c + a[::-1] + b + d[::-1]
        assert revdot(r, r, P) == (2 * dot(a, b) + 2 * dot(c, d)) % P
    return True


def check_known_entries(k, blk):
    """k claims with disjoint mirrored supports fold with no cross term;
    claims sharing the left vector merge by linearity."""
    L = 2 * k * blk
    claims = []
    for i in range(k):
        a = [0] * L
        b = [0] * L
        for t in range(blk):
            a[i * blk + t] = rng.randrange(P)
            b[L - 1 - (i * blk + t)] = rng.randrange(P)  # mirror of block i
        claims.append((a, b, revdot(a, b, P)))
    for i, (ai, _, _) in enumerate(claims):  # Gram matrix is diagonal
        for j, (_, bj, _) in enumerate(claims):
            if i != j:
                assert revdot(ai, bj, P) == 0
    w = [rng.randrange(P) for _ in range(k)]
    A = [sum(wi * c[0][t] for wi, c in zip(w, claims)) % P for t in range(L)]
    B = [sum(wi * c[1][t] for wi, c in zip(w, claims)) % P for t in range(L)]
    cstar = sum(wi * wi * c[2] for wi, c in zip(w, claims)) % P
    assert revdot(A, B, P) == cstar  # zero cross terms
    # shared left vector: (a, b1, c1), (a, b2, c2) -> (a, b1 + beta b2, ...)
    a = [rng.randrange(P) for _ in range(L)]
    b1 = [rng.randrange(P) for _ in range(L)]
    b2 = [rng.randrange(P) for _ in range(L)]
    beta = rng.randrange(P)
    bm = [(x + beta * y) % P for x, y in zip(b1, b2)]
    assert revdot(a, bm, P) == (revdot(a, b1, P) + beta * revdot(a, b2, P)) % P
    return True


# ---- polynomials in several variables, over a prime field p --------------

def pmul(f, g, p):
    h = {}
    for e1, c1 in f.items():
        for e2, c2 in g.items():
            e = tuple(x + y for x, y in zip(e1, e2))
            h[e] = (h.get(e, 0) + c1 * c2) % p
    return {e: c for e, c in h.items() if c}


def rank(vectors, p):
    """Rank of a list of sparse dict-vectors over F_p."""
    rows = [dict(v) for v in vectors if v]
    r = 0
    pivots = {}
    for v in rows:
        v = dict(v)
        while v:
            lead = max(v)
            if lead in pivots:
                pv = pivots[lead]
                f = v[lead] * pow(pv[lead], p - 2, p) % p
                for e, c in pv.items():
                    nv = (v.get(e, 0) - f * c) % p
                    if nv:
                        v[e] = nv
                    else:
                        v.pop(e, None)
            else:
                pivots[lead] = v
                r += 1
                break
    return r


def dim_square(V, p):
    return rank([pmul(V[i], V[j], p) for i in range(len(V))
                 for j in range(i, len(V))], p)


def binom2(m):
    return m * (m - 1) // 2 if m >= 2 else 0


def weight_varieties(p=P):
    """dim(V.V) for some weight families, against the bound."""
    rows = []
    for k in [4, 7, 19]:
        lag = [{(i, 0): 1} for i in range(k)]  # span = F[x]_{<k}: curve
        rows.append(("rational normal curve (Lagrange, any basis)", k, 1,
                     dim_square(lag, p)))
        # Ragu-like two-challenge symmetric weights mu^i nu^{i^2}
        sym = [{(i, i * i): 1} for i in range(k)]
        rows.append(("symmetric two-challenge mu^i nu^(i^2)", k, 2,
                     dim_square(sym, p)))
        # a rational normal scroll: {x^a} u {y x^b}, a 2-dimensional family
        h = k // 2
        scroll = [{(a, 0): 1} for a in range(k - h)] + \
                 [{(b, 1): 1} for b in range(h)]
        rows.append(("rational normal scroll S(k-h-1, h-1)", k, 2,
                     dim_square(scroll, p)))
        # generic 2-parameter weights: random polynomials of the least
        # degree deg with enough monomials, (deg+1)(deg+2)/2 >= k
        deg = next(d for d in range(k) if (d + 1) * (d + 2) // 2 >= k)
        gen = []
        for _ in range(k):
            f = {}
            for a in range(deg + 1):
                for b in range(deg + 1 - a):
                    f[(a, b)] = rng.randrange(p)
            gen.append(f)
        rows.append((f"random bivariate weights, degree <= {deg}", k, 2,
                     dim_square(gen, p)))
    return rows


# ---- exhaustive equality classification over small fields ----------------

def rref_key(polys, p, D):
    """Canonical key of span(polys) inside F_p[x]_{<=D}."""
    m = [[f.get((e,), 0) % p for e in range(D + 1)] for f in polys]
    rows = []
    col = 0
    for col in range(D + 1):
        piv = next((r for r in range(len(rows), len(m)) if m[r][col]), None)
        if piv is None:
            continue
        r0 = len(rows)
        m[r0], m[piv] = m[piv], m[r0]
        s = pow(m[r0][col], p - 2, p)
        m[r0] = [v * s % p for v in m[r0]]
        for r in range(len(m)):
            if r != r0 and m[r][col]:
                f = m[r][col]
                m[r] = [(v - f * w) % p for v, w in zip(m[r], m[r0])]
        rows.append(r0)
    nz = [tuple(row) for row in m if any(row)]
    return tuple(sorted(nz)), len(nz)


def all_subspaces(k, D, p):
    """Yield bases (lists of univariate dict-polys) of all k-dim subspaces
    of F_p[x]_{<=D}, one per subspace, via RREF with pivot columns."""
    n = D + 1
    for pivots in itertools.combinations(range(n), k):
        free = [(r, c) for r in range(k) for c in range(n)
                if c > pivots[r] and c not in pivots]
        for vals in itertools.product(range(p), repeat=len(free)):
            m = [[0] * n for _ in range(k)]
            for r, c in enumerate(pivots):
                m[r][c] = 1
            for (r, c), v in zip(free, vals):
                m[r][c] = v
            yield [{(e,): row[e] for e in range(n) if row[e]} for row in m]


def univ(coeffs):
    return {(e,): c for e, c in enumerate(coeffs) if c}


def lagrange_type(k, D, p):
    """All spans g * span{s^i t^(k-1-i)} inside F_p[x]_{<=D}."""
    keys = set()
    for e in range(1, D // (k - 1) + 1):
        polys_e = list(itertools.product(range(p), repeat=e + 1))
        dg = D - (k - 1) * e
        gs = [g for g in itertools.product(range(p), repeat=dg + 1) if any(g)]
        for s, t in itertools.combinations(polys_e, 2):
            S, T = univ(s), univ(t)
            if rank([S, T], p) < 2:  # s, t must be independent
                continue
            powers = []
            for i in range(k):
                f = {(0,): 1}
                for _ in range(i):
                    f = pmul(f, S, p)
                for _ in range(k - 1 - i):
                    f = pmul(f, T, p)
                powers.append(f)
            for g in gs:
                G = univ(g)
                basis = [pmul(G, f, p) for f in powers]
                key, d = rref_key(basis, p, D)
                if d == k:
                    keys.add(key)
    return keys


def classify(k, D, p):
    lag = lagrange_type(k, D, p)
    total = optimal = 0
    mismatch = 0
    for V in all_subspaces(k, D, p):
        total += 1
        dv = dim_square(V, p)
        assert dv >= 2 * k - 1  # Lemma 5.4
        if dv == 2 * k - 1:
            optimal += 1
            key, _ = rref_key(V, p, D)
            if key not in lag:
                mismatch += 1
    return total, optimal, len(lag), mismatch


def main():
    print("1. hyperbolic basis, L = 1..9:",
          all(check_hyperbolic(L) for L in range(1, 10)))
    print("2. revdot(a,a) = |a+|^2 - |a-|^2; signature (p, q) for L=8, 9:",
          check_signature(8), check_signature(9))
    print("3. Pallas: T^2 = J, T symmetric, revdot(a,b) = <Ta,Tb>:",
          all(check_T(L) for L in [1, 2, 7, 8, 64]))
    print("4. adjoint of D_z is z^(L-1) D_(1/z):",
          all(check_adjoint(L) for L in [1, 5, 16]))
    print("5. revdot(r, r) = 2<a,b> + 2<c,d> for r = c|rev a|b|rev d:",
          check_structured(16))
    print("6. orthogonal claims fold with 0 cross terms; shared vectors merge:",
          check_known_entries(5, 3))
    print()
    print("7. weight varieties: dim(V.V) vs bound C(k+1,2) - C(k-r,2)")
    print(f"   {'family':46s} {'k':>3s} {'r':>2s} {'dimVV':>6s} "
          f"{'bound':>6s} {'dimVV-k':>7s}")
    for name, k, r, d in weight_varieties():
        bound = binom2(k + 1) - binom2(k - r)
        assert d >= bound
        print(f"   {name:46s} {k:3d} {r:2d} {d:6d} {bound:6d} {d - k:7d}")
    print()
    print("8. equality in Lemma 5.4, exhaustive (V in F_p[x]_{<=D}, dim k)")
    print("   p  k  D  subspaces  dim(V.V)=2k-1  g*span{s^i t^(k-1-i)}  "
          "optimal-but-not-of-that-form")
    for p, k, D in [(5, 3, 4), (7, 3, 4), (3, 4, 5), (2, 3, 5)]:
        total, opt, lag, mis = classify(k, D, p)
        print(f"   {p}  {k}  {D}  {total:9d}  {opt:13d}  {lag:21d}  {mis}")


if __name__ == "__main__":
    main()
