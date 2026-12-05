"""Independent checker for a degree-d parity certificate (Opus referee).

Certificate claim: for the ternary sequence t_1..t_n (points of F_3^4,
base-3 integers, least significant digit first) there is a set W of
nonempty ternary-zero selections (bitmasks over positions) such that
  * |W| is odd, and
  * for every nonempty position set S with |S| <= d, the number of z in W
    with S a subset of z is even.
Then no multilinear F_2 polynomial P of degree <= d has P(0) = 1 and
P(z) = 0 for all z in W (sum of P over W equals the constant term times |W|
plus even multiples), hence no binary kernel of codimension <= d avoids
all nonempty ternary zeros: the sequence has no zero-sum-free binary
completion in C_2^d.

Usage: python paritycheck.py CERT [expected atom as 22 integers]
Format read (inferred from the file, treated as data): first line "d q n",
second line n ternary integers, remaining tokens are the masks.
"""
import sys
from itertools import combinations
from collections import Counter


def tsum(points):
    acc = [0, 0, 0, 0]
    for x in points:
        for k in range(4):
            acc[k] = (acc[k] + (x // 3 ** k) % 3) % 3
    return acc


def main():
    path = sys.argv[1]
    tok = open(path).read().split()
    d, q, n = int(tok[0]), int(tok[1]), int(tok[2])
    seq = [int(x) for x in tok[3:3 + n]]
    masks = [int(x) for x in tok[3 + n:]]
    print(f"header d={d} q={q} n={n}; sequence={seq}; {len(masks)} masks")
    assert q == 4 and all(0 < x < 81 for x in seq)
    ok = True
    if len(set(masks)) != len(masks):
        print("FAIL: repeated masks"); ok = False
    for z in masks:
        if not (0 < z < (1 << n)):
            print("FAIL: mask out of range", z); ok = False; break
        pts = [seq[i] for i in range(n) if (z >> i) & 1]
        if tsum(pts) != [0, 0, 0, 0]:
            print("FAIL: mask not ternary zero", z); ok = False; break
    if len(masks) % 2 != 1:
        print("FAIL: |W| even"); ok = False
    cnt = Counter()
    for z in masks:
        pos = [i for i in range(n) if (z >> i) & 1]
        for k in range(1, d + 1):
            for S in combinations(pos, k):
                cnt[S] ^= 1
    odd = [S for S, v in cnt.items() if v]
    if odd:
        print(f"FAIL: {len(odd)} monomials with odd incidence, e.g. {odd[:5]}"); ok = False
    print(f"monomials of degree 1..{d} touched: {len(cnt)}; odd incidences: {len(odd)}")
    if len(sys.argv) > 2:
        atom = sorted(int(x) for x in sys.argv[2:])
        rest = Counter(atom) - Counter(seq)
        extra = Counter(seq) - Counter(atom)
        print(f"expected atom (len {len(atom)}), total {tsum(atom)}; atom minus sequence = {dict(rest)}; sequence minus atom = {dict(extra)}")
        if sum(rest.values()) != 1 or extra:
            print("FAIL: sequence is not a one-term deletion of the expected atom"); ok = False
    print("CERTIFICATE VALID" if ok else "CERTIFICATE INVALID")


if __name__ == "__main__":
    main()
