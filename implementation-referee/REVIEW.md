> **Note for this public copy.** This is the referee's report as written in the
> research repository. Paths such as `search/astra/...` and
> `review-rank4/opus/...` refer to that repository. Their public
> counterparts are `implementation-astra/` and `implementation-referee/`.

# Referee report: the claim D(C₆⁴) = 21 (Opus lane, blind)

Referee: Claude Opus (independent lane), 2026-12-04. Brief: `../BRIEF-referee.md`.

**Blindness.** I did not open any `*.cpp`, `*.py`, `*.sh` or `run-python`
file under `search/astra/`, nor `search/opus/`, `search/gpu/`,
`certify-r13/`, `lead-check/`, nor `review-rank4/replay*`. I read
`RANK4.md`, `MIXED.md`, `SPEC.md`, grep hits in `LOG.md` for claimed
numbers, and the certificate `final-upper-certificates/12-2794-2043.cert`
as data. Every program here was written from the mathematics. The frozen
verifiers were called only as black boxes on witnesses.

**Method in one paragraph.** I re-proved the whole chain by my own route,
which is mostly different in algorithm from Astra's main routes. It runs on
minimal zero-sum sequences ("atoms") at every level
H(p,4) = C₂ᵖ ⊕ C₃⁴, p = 0,…,4. The steps are:

- a pointed-cap orbit census under GL₄(F₃), with its own canonical form;
- a completeness check of that census against a symmetry-free brute-force
  count;
- exact catalogues of which ternary multisets admit atom labelings;
- exact canonical-form lookups for contractions, in place of signatures;
- degree-p polynomial relaxations;
- an exact label search, done two ways that agree with each other. One is
  a plain reachability DFS. The other is guided by the polynomial affine
  space.

Lean status: **nothing here is formalised in Lean.** All results are
computational plus pen-and-paper logic.

## Verdict table

| # | Item | Verdict |
|---|---|---|
| 1a | D(C₃⁴) = 9 | **CONFIRMED** (Olson; plus own census: no 10-atom) |
| 1b | D(C₆³) = 16 | **CONFIRMED** (Pop–Rad–Ţurcaş arXiv:2611.20197 formula with m=2, p=3, a=b=c=1; plus my own computation, see §1) |
| 1c | "five copies of one vector saturate a cyclic summand" | **CONFIRMED** (logic; not on the critical path) |
| 2 | Logic of the general reductions | **CONFIRMED**, with wording remarks, none of them fatal (§2) |
| 3 | D(H(2,4)) = 15 | **CONFIRMED** (own exhaustive atom method; Astra's 407,938 count reproduced) |
| 4 | D(H(3,4)) = 18 | **CONFIRMED** (own atom route; census and 19-atom counts reproduced exactly; MIXED table stages: see §4) |
| 5 | D(H(4,4)) = 21 | **CONFIRMED** (2,203,688 reproduced; same unique contraction survivor; certificate valid; that atom also excluded by a second, certificate-free argument) |
| 6 | Holes | **none found** (§6) |

**Overall verdict: CONFIRMED.** The remaining caveats are not gaps in the
logic. My code is one more lane that knew Astra's documents, though not its
code. There is no Lean proof. Some Astra side computations (binary-profile
restrictions) were not reproduced, and the conclusion does not depend on
them. Details are in §7.

## 0. Common machinery and its validation

**Pointed-cap census.** The program is `census.cpp`. A pointed cap is a set
S of nonzero points of F₃⁴ such that S ∪ {0} has no three collinear points.
The census grows these sets level by level, at all ranks. The canonical
form is the minimum image over an equivariant family of ordered bases
drawn from S. The bases are pruned by point invariants: sums and
differences inside S, and 4-term zero counts. |Stab| is the number of
minimising bases.

| support size | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| orbits (mine) | 1,969 | 6,201 | 14,970 | 26,240 | 31,422 | 23,781 | 9,936 | 1,743 | 105 | 2 | 1 |
| claimed (LOG.md) | 1,969 | 6,201 | 14,970 | 26,240 | 31,422 | 23,781 | 9,936 | 1,743 | 105 | 2 | 1 |

Lower sizes, which I also need: rank 3 has 1, 4, 5, 6, 4, 1 orbits at
sizes 3 to 8. Rank 4 has 1, 7, 28, 119, 518 orbits at sizes 4 to 8.
Run time: 0.9 s on 8 threads.

**Completeness check** (`capcount.cpp`, `capcount.log`). For each rank r
and size s I compared two numbers:

- Σ over orbits of nb(S)/|Stab(S)|, where nb is the number of ordered
  bases inside S. This is the number of caps in the orbit that contain
  e₁..e_r.
- A brute-force DFS count, with no symmetry, of pointed caps containing
  e₁..e_r.

All 25 (rank, size) cells agree. For example, rank 4 size 13 gives
370,309,110 both ways, and rank 4 size 19 gives 456. Run time: 17.2 s. A
missing or duplicated orbit, or a wrong stabiliser, would break this
equality.

**Weighted canonical form** (`wcanon.h`, `canontest.cpp`). I tested
invariance under 20,000 random GL₄(F₃) images of random weighted caps, and
idempotence. There were 0 failures.

**Atom classifier** (`atoms.cpp`). An L-atom is a minimal zero-sum
sequence of length L. A ternary multiset T with total 0 carries an atom of
H(p,4) iff T minus one term has a zero-sum-free p-bit labeling. The last
label is forced, and minimality follows. Every exclusion is sound:

- **Contraction.** Every 4-term ternary-zero block A gives an
  (L−4)-atom of H(p−1,4) on T∖A. I check this by exact canonical-form
  lookup in a lower catalogue, and the catalogue contains every true atom.
- **Polynomial relaxation.** A degree-≤p F₂ polynomial with P(0)=1 and
  P(z)=0 on all nonempty ternary zeros must exist. I test this by Gaussian
  elimination, and the test is exact for p = 1.
- **Exact search.** This uses GL_p(F₂) normal form and non-decreasing
  labels on equal ternary terms. This symmetry breaking is valid because
  the lexicographically least labeling satisfies both conditions. Every
  positive is re-verified by brute force.

**Cross-validations of the classifier.**

- At p = 1 the code aborts if poly1 and the DFS ever disagree. They never
  did.
- At L = 14 and 15, p = 2, the plain-DFS and guided-DFS catalogues are
  byte-identical.
- The witnesses I constructed pass both frozen verifiers (§1, §3).

## 1. Base facts

- **D(C₃⁴) = 9.** This is Olson's theorem. It is also recomputed: all 633
  zero-total 10-term pointed-cap presentations have a proper zero-sum, so
  there is no 10-atom (`logs/L10_p0.log`). A 10-atom has no proper zero-sum
  at all, so it is necessarily a pointed cap with multiplicities ≤ 2, and
  the census covers it.
- **D(C₆³) = 16.** SPEC cites Pop–Rad–Ţurcaş, arXiv:2611.20197. Its
  abstract formula D(C_{mpᵃ} ⊕ C_{mpᵇ} ⊕ C_{mpᶜ}) = m(pᵃ+pᵇ+pᶜ) − 2
  gives 16 at m=2, p=3. I also recomputed it independently with the same
  chain at q = 3 (ternary rank ≤ 3):
  - no 8-atom in C₃³ (`L8_p0_r3.log`);
  - no 11-atom in C₃²⊕C₆ (`L11_p1_r3.log`: 13 candidates, all excluded);
  - no 14-atom in C₃⊕C₆² (`L14_p2_r3.log`: there are 0 zero-total
    candidates);
  - a 17-atom in C₆³ would be a rank-≤3 pointed cap with multiplicities
    ≤ 2, so its length is ≤ 16. Contradiction.

  The basis sequence gives the lower bound.
- **Rank-3 reduction.** Suppose g occurs ≥ 5 times in a zero-sum-free
  sequence over C₆⁴. Then ord g = 6, and ⟨g⟩ is a direct summand
  (exponent 6), so G = ⟨g⟩ ⊕ H with H ≅ C₆³. Take a subset T of the
  remaining 16 terms whose sum projects to 0 in H. Its sum is kg, and
  adding 6−k ≤ 5 copies of g gives a zero-sum. So the remaining 16 terms
  are zero-sum-free in C₆³, which contradicts D(C₆³) = 16. CONFIRMED. This
  is used only in Astra's binary-profile section, not in the cap route.
- **Side result used in my chain: D(C₂⊕C₃⁴) = D(C₃³⊕C₆) = 13.**
  - Upper bound: all 75,573 zero-total 14-term caps fail the exact
    degree-1 test (`L14_p1.log`). A 14-atom has no ternary zero of size
    ≤ 4 by D(C₃⁴) = 9, so it is a cap.
  - Lower bound: there are exactly 4 ternary types of 13-atoms
    (`L13_p1.log`). One yields the 12-term witness
    `witnesses/h14-12.json`, and both frozen verifiers return
    ZERO_SUM_FREE (|G| = 162).
  - Astra's "21 orbits" of 12-term H(1,4) stocks is reproduced exactly by
    `h14stocks.py`: 6+5+5+5 orbits under GL₄(F₃) (`logs/h14stocks.log`).

## 2. Logic of the general reductions

All of the following were re-derived and checked. Notation: S is
zero-sum-free and M = S·(−σ(S)).

- **Contraction.** Let A be a ternary-zero block. Its binary sum b is
  nonzero, otherwise A would be a zero-sum. Suppose T ⊂ S∖A has image 0
  mod ⟨(b,0)⟩. Then σ(T) ∈ {0,(b,0)}, so either T or T∪A is a zero-sum.
  Hence |S|−|A| ≤ D(H(p−1,q))−1. For atoms, the projected complement of a
  proper block is again an atom: T proper in M∖A implies T∪A ≠ M. This
  holds for every block size, which I use in §5 with 5-blocks.
- **p+1 disjoint ternary-zero blocks.** p+1 vectors in F₂ᵖ are dependent,
  so the union of a dependent subfamily is a zero-sum. Correct.
- **Minimal zero-sum extension.** σ(S) ≠ 0, so the appended term is
  nonzero. Suppose a proper zero-sum of M contains the appended term. Then
  its complement is a nonempty zero-sum inside S. Correct. Every deletion
  of M is zero-sum-free.
- **Cap and multiplicity ≤ 2.**
  - A short block of M (size ≤ 3 < |M|) lies in some deletion. So with
    D(H(3,4)) = 18 (for M of length 22) or D(H(2,4)) = 15 (for length 19),
    M has no ternary zero of size ≤ 3.
  - x+x+z = 0 forces z = x, so triples of a repeated point are the only
    multiplicity issue. A point of multiplicity 3 is itself a 3-zero.
  - Lines through 0 are pairs ±x. So the support ∪ {0} is a cap.
  - A rank-3 cap has ≤ 8 nonzero points, so 2·8 < 18 forces rank 4.

  Correct.
- **The H(2,4) subtlety.** D(H(1,4)) = 13, not 12, so a 15-term H(2,4)
  stock can only be shown to have no ternary zeros of size 1 or 2. MIXED.md
  states this correctly and treats size-3 blocks separately. I handle it
  separately too (§3).
- **"Each zero bundle" arguments.** Replacing disjoint binary-zero bundles
  by their ternary sums gives a zero-sum-free sequence in C₃⁴, hence ≤ 8
  bundles. Correct as a necessary condition. The exchange argument for the
  maximum count is plausible, but I did not audit it, because it only
  feeds the binary-profile section (not the proof).
- **Covering radius ≤ 2q.**
  - Liu, arXiv:2610.38447, Thm 3.1 (checked on arXiv HTML), says: for H a
    finite abelian p-group with p odd and S zero-sum-free over H ⊕ F₂ʳ,
    ρ(C(S)) ≤ D(H) − 1. With H = C₃^q this is 2q. The claim matches.
  - My own proof works with F₃-valued functions on the kernel K. The
    indicator Π_k(1 − ℓ_k(x)²) has degree 2q in the x_i. Each x_i equals
    (1 − (−1)^{x_i})/2 over F₃, which needs 2 invertible, so the Fourier
    support lies in weights ≤ 2q. δ₀ on K has every coefficient equal to
    |K|⁻¹ ≠ 0. So every coset of C contains a word of weight ≤ 2q.
  - Remark: RANK4.md step 2 phrases this as a real Fourier statement.
    Over ℝ it would be false, because the ternary indicator is not a
    degree-2 real polynomial. It is correct over F₃, which is what Liu
    does.
  - This is not on the critical path.
- **Degree-p kernel polynomial.** 1[Bx=0] = Π_j(1+f_j·x) is multilinear
  of degree ≤ p, with value 1 at 0 and 0 on the nonempty ternary zeros.
  Correct, and it also holds if rank B < p.
- **Parity certificate.** Suppose W is a set of zero masks with |W| odd
  and every monomial of degree 1..p having even incidence. Then
  Σ_{z∈W} P(z) = c_∅|W| = P(0) = 1, while P vanishes on W. Contradiction.
  Correct.
- **Quantifiers.**
  - Subsequences are position sets. The census uses multisets, and both
    the atom property and all tests depend only on the ternary multiset.
  - The empty selection is excluded everywhere it must be.
  - The minimal completion of a lower-rank binary labeling is fine, since
    adding rows only shrinks the kernel.
  - The WLOG normalisations act on ternary parts only (GL₄(F₃)). The
    binary normal form (GL_p(F₂)) is applied separately, inside the label
    search, and the two act on different components, so they commute.
  - The lex-min argument for combining GL_p(F₂) with permutations of equal
    ternary terms is valid.

## 3. D(H(2,4)) = 15: own exhaustive program

The method differs from MIXED's main column-growing search. It looks for a
16-atom, which must be one of two kinds.

**(a) A pointed cap, multiplicities ≤ 2.** Size-1/2 blocks are excluded by
D(H(1,4)) = 13, and there is no 3-block in this case.

| quantity | mine | Astra |
|---|---|---|
| zero-total presentations, all ranks | 407,939 | — |
| of which full rank | 407,938 | 407,938 |
| of which rank 3 | 1 presentation | 18 "basis-containing cases" |

The rank-3 rows agree. My one rank-3 presentation is the 8-point rank-3
cap, all doubled, and capcount gives exactly 18 labelled copies of it that
contain e₁,e₂,e₃.

Exclusions:

- 384,426 by 4-block contraction, checked against the exact catalogue of
  12-atoms of H(1,4): 3,322 forms.
- 23,507 by degree-2 polynomial.
- 6 by exact search (35,730 nodes).

0 atoms (`logs/L16_p2.log`, 0.8 s).

**(b) Containing a ternary-zero 3-block A.** Then M∖A is a 13-term
pointed-cap atom of H(1,4), so it is one of the 4 exact types. I combined
those 4 types with all 1,120 three-term zero multisets. That gives 3,216
candidates without 1- or 2-zeros. Each was excluded by one of:

- every 3-block remainder must be a K13 cap;
- degree 2;
- exact search (88).

0 atoms (`logs/L16_p2_triple.log`).

**Lower bound.** `witnesses/h24-basis.json` (14 terms) gives ZERO_SUM_FREE
from both verifiers.

Astra's node counts (4,813,212,126 and 33,229,772,269) belong to a
different algorithm. They are not comparable and were not reproduced. Mine
totals 35,730 exact-search nodes plus the polynomial and lookup screens.

## 4. D(H(3,4)) = 18

**Census and weighted templates.** These are length-18 caps, any total,
which is MIXED's "weighted templates" column. Mine come from `L18_p3.log`.

| support | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | total |
|---|---|---|---|---|---|---|---|---|---|---|---|
| mine | 1,969 | 279,045 | 4,940,100 | 24,245,760 | 40,440,114 | 23,804,781 | 4,520,880 | 209,160 | 1,785 | 2 | 98,443,596 |
| MIXED | 1,969 | 279,045 | 4,940,100 | 24,245,760 | 40,440,114 | 23,804,781 | 4,520,880 | 209,160 | 1,785 | 2 | 98,443,596 |

**Proof by my route: there is no 19-atom** (`logs/L19_p3.log`, 13.5 s
wall).

| quantity | mine | Astra |
|---|---|---|
| presentations | 139,396,891 | 139,396,891 |
| zero-total | 1,695,893 | 1,695,893 |
| left after 4-block contraction | 20,870 | 37,218 |
| final atoms | 0 | 0 |

My contraction lookup goes into the exact catalogue of 15-atoms of H(2,4),
which I built myself (`L15_p2.log`):

| quantity | mine | Astra |
|---|---|---|
| 15-term zero-total caps tested | 186,598 | 186,598 |
| true 15-atoms | 46,488 | 46,488 |

My contraction screen leaves fewer survivors (20,870 vs 37,218) because my
catalogue covers all ranks. Astra admitted lower-rank remainders
conservatively. After contraction:

- the degree-3 polynomial excluded 20,869;
- exact search excluded the last one.

**Lower bound.** The 17-term basis witness `witnesses/h34-basis.json`
gives ZERO_SUM_FREE from both verifiers.

**MIXED table stages (packing, contraction to 14, degree 3, actual).** I
recomputed every column with my own code (`STOCK=1` mode,
`logs/stock18_p3.log`). The run took 2,837 s wall and 20,027 s CPU on 8
threads. The stages are:

- **Packing.** The template contains 4 pairwise disjoint nonempty ternary
  zeros. The search branches on the lowest undecided position.
- **Contraction.** Each 4-term zero leaves a 14-term multiset. Its exact
  GL-canonical form must lie in my catalogue of 14-term caps, of any total,
  that admit a zero-sum-free H(2,4) labeling. That catalogue has 807,140
  forms (874,891 of 6,199,116 presentations) and took 75 s
  (`logs/stock14_p2.log`).
- **Degree 3.** A degree-3 polynomial on all 18 terms.
- **Exact.** The guided exact search.

Each cell shows mine / MIXED:

| support | templates | after packing | after 14-contractions | after degree 3 | actual completions |
|---:|---:|---:|---:|---:|---:|
| 9 | 1,969 / 1,969 | 1,548 / 1,548 | 200 / 202 | 0 / 0 | 0 / 0 |
| 10 | 279,045 / 279,045 | 218,407 / 218,407 | 13,870 / 13,997 | 1 / 1 | 0 / 0 |
| 11 | 4,940,100 / 4,940,100 | 3,537,438 / 3,537,438 | 102,452 / 103,944 | 0 / 0 | 0 / 0 |
| 12 | 24,245,760 / 24,245,760 | 15,389,498 / 15,389,498 | 213,439 / 218,161 | 24 / 24 | 0 / 0 |
| 13 | 40,440,114 / 40,440,114 | 21,935,346 / 21,935,346 | 146,983 / 152,244 | 6 / 6 | 0 / 0 |
| 14 | 23,804,781 / 23,804,781 | 10,479,624 / 10,479,624 | 35,794 / 37,541 | 0 / 0 | 0 / 0 |
| 15 | 4,520,880 / 4,520,880 | 1,515,684 / 1,515,684 | 1,219 / 1,299 | 0 / 0 | 0 / 0 |
| 16 | 209,160 / 209,160 | 60,842 / 60,842 | 0 / 0 | 0 / 0 | 0 / 0 |
| 17 | 1,785 / 1,785 | 206 / 206 | 0 / 0 | 0 / 0 | 0 / 0 |
| 18 | 2 / 2 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| **Total** | **98,443,596 / 98,443,596** | **53,138,593 / 53,138,593** | **513,957 / 527,388** | **31 / 31** | **0 / 0** |

Every deterministic column matches exactly: templates, packing, degree 3
(per support) and actual completions. The contraction column is smaller in
mine everywhere, by 13,431 in total. That is the direction Astra's
documents predict: signature collisions, and conservative admission of
lower-rank remainders, both only retain extra cases. The 31 degree-3
survivors are then excluded by my exact search (1,586 nodes in total).
So the MIXED route to D(H(3,4)) = 18 is reproduced stage by stage,
independently of my own 19-atom route.

## 5. D(H(4,4)) = 21

**Catalogue of 18-atoms of H(3,4)** (`L18_p3.log`, 559 s wall, 4,463 s
CPU, guided exact search, 0 unresolved). 18-term zero-total caps:

| quantity | mine | Astra |
|---|---|---|
| zero-total 18-term caps | 1,226,008 | 1,226,008 |
| true atoms | 19,496 presentations (18,803 GL-classes) | 19,496 presentations |

Exclusion breakdown:

- 404,393 by contraction into my 14-atom catalogue;
- 305,196 by degree 3;
- 496,923 by exact search.

The catalogue of 14-atoms of H(2,4): 69,938 of 75,573. Astra: 69,938 of
75,573.

**Census of 22-term atoms** (`L22_p4.log`, 18.8 s wall). Zero-total counts
by support size:

| support | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | total |
|---|---|---|---|---|---|---|---|---|---|---|
| mine | 231 | 21,045 | 283,968 | 875,010 | 849,624 | 165,309 | 8,411 | 69 | 21 | 2,203,688 |
| RANK4 | 231 | 21,045 | 283,968 | 875,010 | 849,624 | 165,309 | 8,411 | 69 | 21 | 2,203,688 |
| survivors of all 4-block contractions (mine) | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| survivors (RANK4) | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |

All presentations, any total: 174,180,816. RANK4: 174,180,816.

**The survivor.** It is the claimed atom: support
{1,3,4,9,10,12,13,27,28,30,31,40}, with 4 and 40 single and the other ten
doubled. I checked that it passes all 52 of its 4-block contractions,
which are all true 18-atoms (`logs/final-atom-blocks.log`). It is then
excluded twice, independently.

1. **Degree-4 obstruction.**
   - My own Gaussian elimination on 7,546 monomials finds no degree-≤4
     polynomial. I tested four different deletions (of 40, 1, 4 and 31),
     each in 0.3–1.2 s (`logs/final-atom-poly4.log`).
   - My own parity checker `paritycheck.py` accepts Astra's certificate
     `12-2794-2043.cert`. It has 3,409 masks, |W| odd, and all 7,546
     monomials of degree 1..4 have even incidence. The sequence is the
     deletion of one copy of 31 from the stated atom, with total 0
     (`logs/paritycheck-final.log`).
   - Negative controls (two masks dropped, or a term altered) are
     rejected.
2. **Direct exclusion without any degree-4 argument** (`blocks` mode).
   - Of its 309 five-term ternary-zero blocks, 65 leave a 17-term
     remainder that is **not** an atom of H(3,4). For example, the block
     1,1,3,3,4 leaves 9²10²12²13²27²28²30²31²40.
   - Exhaustive label search shows that 16-term deletion has no
     zero-sum-free 3-bit labeling. The guided search takes 1,423 nodes.
     The plain reachability DFS takes 572,295 nodes, 0.53 s
     (`logs/final-atom-rem5.log`).
   - By the contraction lemma (valid for any block size), the 22-term
     multiset therefore carries no atom.

**Lower bound.** `witnesses/h44-basis.json` (20 terms) gives ZERO_SUM_FREE
from both verifiers.

Conclusion: no zero-sum-free 21-term sequence exists in C₆⁴, and
D(C₆⁴) = 21, conditional on the correctness of my code. It reproduces every
checkable Astra count exactly.

## 6. Holes looked for

- **Lower-rank ternary supports.**
  - My census includes all ranks, and the completeness check covers ranks
    1–4.
  - Lengths ≥ 17 force rank 4.
  - At lengths 14–16, the rank-3 cases are present in my catalogues.
  - Astra admits lower-rank remainders conservatively, which is safe.
- **Stabiliser duplicates.** Presentations enumerate all double-sets per
  representative, so duplicates are redundant, never missing. Both lanes
  count the same way, which is why the counts match exactly.
- **Signature collisions and routing hints.** My route uses exact
  canonical forms and tests every 4-block. It finds the same single
  survivor, so collisions or hints cannot have hidden a case in the final
  conclusion.
- **Indexed sequences vs multisets.** Handled (§2).
- **H(1,4) line-stock census.** The 21 orbits are reproduced. My H(2,4)
  proof does not depend on it.
- **Empty selection; zero terms.** Zero ternary terms are excluded by the
  short-zero lemma, and zero full terms by zero-sum-freeness.
- **What I could not exclude by construction:** a bug common to my
  canonical form and my label search. This is mitigated by:
  - the brute-force completeness count;
  - the random-GL test;
  - exact agreement with about ten independent Astra counts;
  - two different exact search algorithms giving identical catalogues;
  - the frozen-verifier checks of positives.
- **Screen-soundness audit** (`logs/audits.log`, `AUDIT=1 NOGUIDE=1`).
  Every exclusion by contraction lookup or polynomial was re-tested by the
  plain exhaustive DFS. None was completable:

  | level | exclusions re-tested |
  |---|---|
  | L=12, p=1 | 5,178 |
  | L=13, p=1 | 26,949 |
  | L=14, p=1 | 75,573 |
  | L=14, p=2 | 1,334 |
  | L=15, p=2 | 100,474 |
  | L=16, p=2 | 407,933 |

  At p=3, the plain DFS on L=18, supports 9–10 gives the same stage counts
  as the guided search: 2,545 exact exclusions and 400 atoms.

## Runtimes

All runs used 8 threads on the WSL host.

| run | wall | CPU |
|---|---|---|
| census (sizes 0–19) | 0.9 s | |
| capcount | 17.2 s | |
| L ≤ 14 at p ≤ 1 | < 0.5 s each | |
| L=14 p=2 | 2.5 s | |
| L=15 p=2 | 4.0 s | |
| L=16 p=2 | 0.8 s | |
| triple | 0.1 s | |
| L=19 p=3 | 13.5–16.5 s | 101 s |
| L=18 p=3 | 559 s | 4,463 s |
| L=22 p=4 | 18.8 s | 141 s |
| final atom: degree 4 | 0.3–1.2 s per deletion | |
| final atom: blocks | 1.2 s | |
| STOCK L=14 | 75 s | 603 s |
| STOCK L=18 (MIXED table) | 2,837 s | 20,027 s |
| audits | ≈ 9 min in total | |

The guided search reduced exact-search nodes at L=15 from 4.7·10⁸ to
1.9·10⁶, with identical output.

## 7. Gaps and caveats (none affects the verdict)

1. **Not reproduced: Astra's binary-profile restrictions.** These are the
   44 profiles, 540 odd supports (120 + 420), 127,908 allocations, 1,859
   orbits, 100 and 56 profiles, the nine atom orbits, and "t ≥ 13/14".
   Astra itself says the cap route does not need them, and I confirm the
   proof stands without them.
2. **Not reproduced: Astra's direct H(2,4) node counts and timings, and the
   Walsh-search runs** (236,453 remainders in 3 shards; 31 + 37,218
   templates). A different exact method replaced them.
3. **Not independent at the idea level.** My lane read Astra's proof
   documents, so it shares the strategy: caps, contraction, polynomial
   relaxation. It does not share code. It is a separate implementation by
   a different model family, with different canonical forms, exact
   lookups and different searches.
4. **No Lean formalisation** of any step.

## Reproduction

Run inside WSL from `review-rank4/opus/` with OMP_NUM_THREADS=8:

```
g++ -std=c++17 -O3 -march=native -fopenmp census.cpp -o bin/census
g++ -std=c++17 -O3 -march=native -fopenmp capcount.cpp -o bin/capcount
g++ -std=c++17 -O3 -march=native canontest.cpp -o bin/canontest
g++ -std=c++17 -O3 -march=native -fopenmp atoms.cpp -o bin/atoms
bin/census 19 4 data && bin/capcount data && bin/canontest
bin/atoms cap 10 0 4 data cat/K10_0.bin            # D(C3^4)<=9
for L in 10 11 12 13 14; do bin/atoms cap $L 1 4 data cat/K${L}_1.bin; done
bin/atoms cap 14 2 4 data cat/K14_2.bin cat/K10_1.bin
bin/atoms cap 15 2 4 data cat/K15_2.bin cat/K11_1.bin
bin/atoms cap 16 2 4 data cat/K16_2.bin cat/K12_1.bin
bin/atoms triple cat/K13_1.bin -
bin/atoms cap 19 3 4 data cat/K19_3.bin cat/K15_2.bin
bin/atoms cap 18 3 4 data cat/K18_3.bin cat/K14_2.bin 200000000
bin/atoms cap 22 4 4 data cat/K22_4.bin cat/K18_3.bin 200000000
bin/atoms list 22 4 final_atom_deletions.txt cat/K18_3.bin 1
NOSORT=1 bin/atoms list 22 4 final_atom_deletions.txt - 1
bin/atoms blocks 22 4 final_atom.txt 4 6
NOGUIDE=1 bin/atoms list 17 3 final_atom_rem5.txt -
# q=3 chain for D(C6^3): cap 8 0 3, cap 11 1 3, cap 14 2 3 (lowcat K10_1)
python -I paritycheck.py ../../search/astra/final-upper-certificates/12-2794-2043.cert 1 1 3 3 4 9 9 10 10 12 12 13 13 27 27 28 28 30 30 31 31 40
python -I h14stocks.py
PY=$PY bash run_verifiers.sh   # from repo root
```

Environment switches: `NOGUIDE=1` (plain DFS), `AUDIT=1` (re-test every
screened exclusion by exact search), `STOCK=1` (zero-sum-free stocks, any
total, with the packing screen), `NOSURV=1`.
