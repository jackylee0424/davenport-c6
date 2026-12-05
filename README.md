# D(C₆⁴) = 21: the van Emde Boas–Kruyswijk formula holds at rank 4 for n = 6

**Theorem (computer-assisted).** Every sequence of 21 elements of
(Z/6)⁴ has a nonempty subsequence summing to zero. Together with the
zero-sum-free sequence e₁⁵e₂⁵e₃⁵e₄⁵ this gives

> **D(C₆⁴) = 21**, and along the way **D(C₃² ⊕ C₆²) = 15** and
> **D(C₃ ⊕ C₆³) = 18**.

**What D is.** The Davenport constant D(G) of a finite abelian group G is
the least ℓ such that every sequence of ℓ elements of G has a nonempty
zero-sum subsequence.

**Context.**
- **The conjecture:** van Emde Boas and Kruyswijk (1969) conjectured
  D(C_n^r) = r(n − 1) + 1.
- **Already known:**
  - true for prime powers n and for r ≤ 2;
  - true for C₆³ (Pop–Rad–Ţurcaş, arXiv:2611.20197);
  - false for every non-prime-power n at large rank (Gao–Geroldinger–Wang–
    Zeng, arXiv:2611.24775, Nov 2026). For n = 6 their explicit
    constructions start at rank 15.
- **Status of rank 4:** the value of D(C₆⁴) is described as unknown in
  that paper (v5, 3 Dec 2026, citing Girard 2018).
- **Rank ≥ 4 in general:** Girard (J. Éc. polytech. Math. 5 (2018)) notes
  that D(C_n^r) was unknown for every pair with n not a prime power and
  r ≥ 4. GGWZ prove the formula for every fixed r ≥ 3 and all sufficiently
  large n, but give no explicit threshold.
  - To our knowledge, D(C₆⁴) = 21 is the first exact determination for an
    explicitly specified pair (n, r) with n not a prime power and r ≥ 4.
    This is a literature assessment, not a proof that none exists.
  - We searched on 2026-12-04: arXiv, the Han–Mayle database, recent
    zero-sum papers and AI-math announcements. Pointers to earlier work
    are welcome.
- **This result:** the formula holds for n = 6 at rank 4, so the least failing rank
  for n = 6 is at least 5.
  - It is at most 13 by explicit witnesses: the smallest we know of is in
    a public GitHub repo by A. Canli, Nov 2026.
  - It is at most 9 by GGWZ v5's claimed bound, whose construction is
    omitted.
- **Equality cases:** all three values equal the trivial lower bound D*(G).
  C₃² ⊕ C₆² is listed with an unknown D(G) in the Han–Mayle Davenport
  constant database (Aug 2026).

## Check it

**Requirements:** Linux or WSL, g++ (C++17 with OpenMP) and Python 3.
Implementation 2 also needs numpy.

```sh
python3 witnesses/check_zero_sum_free.py witnesses/C6^4-length20.json      # lower bound, instant
bash implementation-referee/run.sh 8    # upper bounds: 15 min on 8 threads, 230 MB
bash implementation-astra/run.sh        # second, independent implementation: 15 min, 190 MB
```

Each script compiles its own sources, recomputes everything from scratch,
and ends in `PASS` (or an assertion error).

| Directory | What |
|---|---|
| `PROOF.md` | the reduction lemmas (contraction to smaller groups, the cap structure) and what the computation checks |
| `implementation-referee/` | independent re-implementation: cap census with a symmetry-free completeness check, exact catalogues, contraction plus polynomial filters, exact label search |
| `implementation-astra/` | original implementation: cap census, contraction routing, Walsh/factor searches, parity certificates |
| `certificate/12-2794-2043.cert` | degree-4 parity certificate excluding the single 22-term pattern that survives contraction; checked by `implementation-referee/paritycheck.py` |
| `witnesses/` | the lower-bound sequences (lengths 14, 17, 20) and a stdlib checker |

**The key numbers** (both implementations agree):
- 2,203,688 zero-total weighted caps for a 22-term atom in C₆⁴;
- all but one are excluded by contraction to C₃ ⊕ C₆³;
- the last one is excluded by the parity certificate, and independently by
  an exact search.

## How it was found, and what was checked

- **Provenance.** As reported by this project; the certificate cannot
  authenticate who produced it.
  - **Found** by an AI search lane: OpenAI Codex, model gpt-6.2-astra.
  - **Independently re-implemented** by a second lane, Claude Opus 5.5.
    - It had no access to the first lane's source code and wrote its own
      from the mathematical write-up.
    - It did read the write-up, the claimed counts and the final
      certificate (as data), so it was not blind to the claimed result or
      the proof strategy. The two implementations share the strategy, not
      the code.
    - It reproduced every count it could check and found no gap. Its
      report is in `implementation-referee/REVIEW.md`.
  - **Directed by** a human, who chose the problem and the checks.
- **Not formalised in Lean.**
- **Not peer reviewed.** Corrections are welcome as issues.

## Credits

- **The problem and its recent history:** Gao, Geroldinger, Wang and Zeng
  (arXiv:2611.24775).
- **Base cases used:**
  - D(C₆³) = 16 (Pop, Rad and Ţurcaş, arXiv:2611.20197);
  - D(C₃⁴) = 9 (Olson's theorem for p-groups).
- **The open entry:** the Han–Mayle database
  (github.com/jessicajhan/DavenportConstantDB).
