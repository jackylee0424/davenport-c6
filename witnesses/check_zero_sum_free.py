#!/usr/bin/env python3
"""Check that a sequence over Z/m1 x ... x Z/mk is zero-sum-free (Python 3 standard library).

    python3 check_zero_sum_free.py FILE.json

FILE.json: {"claim": "zero-sum-free", "moduli": [m1, ..., mk], "sequence": [[...], ...]}.
Exact method: R = set of sums of nonempty subsets of the prefix, updated term by term
(R <- R ∪ (R + g) ∪ {g}); the sequence is zero-sum-free iff 0 never enters R.
Prints the invariant-factor form of G and D*(G) = 1 + sum(n_i - 1); a zero-sum-free
sequence of length L shows D(G) >= L + 1.
"""
import json
import sys


def invariant_factors(mods):
    """Invariant factors n_1 | n_2 | ... of Z/m1 x ... x Z/mk."""
    by_p = {}
    for m in mods:
        q, p = m, 2
        while q > 1:
            if q % p == 0:
                e = 1
                while q % p == 0:
                    q //= p; e *= p
                by_p.setdefault(p, []).append(e)
            p += 1
    k = max(len(v) for v in by_p.values())
    fac = [1] * k
    for p, es in by_p.items():
        es = sorted(es, reverse=True)
        for i, e in enumerate(es):
            fac[k - 1 - i] *= e
    return fac


def main(path):
    d = json.load(open(path))
    mods, seq = d["moduli"], d["sequence"]
    assert d.get("claim") == "zero-sum-free"
    assert all(type(m) is int and m >= 2 for m in mods)
    assert all(len(v) == len(mods) and all(type(x) is int for x in v) for v in seq)
    zero = tuple(0 for _ in mods)
    R = set()
    for i, g in enumerate(seq):
        g = tuple(x % m for x, m in zip(g, mods))
        new = {tuple((a + b) % m for a, b, m in zip(s, g, mods)) for s in R}
        new.add(g)
        if zero in new:
            print(f"HAS_ZERO_SUM (a zero sum ends at index {i})")
            return 1
        R |= new
    inv = invariant_factors(mods)
    dstar = 1 + sum(n - 1 for n in inv)
    print(f"ZERO_SUM_FREE length={len(seq)} G=" + "+".join(f"C{n}" for n in inv) + f" D*(G)={dstar}"
          + (f"  => D(G) >= {len(seq) + 1}" ))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1]))
