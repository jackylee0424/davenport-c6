# Proof outline: D(C₆⁴) = 21

## Notation

- **Groups.** By the Chinese remainder theorem, Z/6 ≅ Z/2 × Z/3, so
  C₆⁴ ≅ C₂⁴ ⊕ C₃⁴. Write H(p) = C₂ᵖ ⊕ C₃⁴. Then:
  - H(4) = C₆⁴;
  - H(3) ≅ C₃ ⊕ C₆³;
  - H(2) ≅ C₃² ⊕ C₆²;
  - H(1) ≅ C₃³ ⊕ C₆;
  - H(0) = C₃⁴.
- **Parts of an element.** Every element has a binary part in F₂ᵖ and a
  ternary part in F₃⁴.
- **Sequences.** A sequence is an indexed list, so repeated elements are
  allowed. A *zero-sum-free* sequence has no nonempty subsequence summing
  to 0. An *atom* (minimal zero-sum sequence) sums to 0, and none of its
  proper nonempty subsequences does.
- **D\*.** D*(G) = 1 + Σ(nᵢ − 1) over the invariant factors. It is always
  a lower bound for D(G): the basis witnesses in `witnesses/` attain
  D*(G) − 1.

## Lemma 1 (atoms)

There is no atom of length L in G iff D(G) ≤ L − 1.

*Proof.*
- If S is zero-sum-free of length L − 1, then S·(−σ(S)) is an atom of
  length L.
- Conversely, deleting one term of an atom leaves a zero-sum-free
  sequence.
- Every subsequence of a zero-sum-free sequence is zero-sum-free. ∎

So the three upper bounds become: no atom of length 16 in H(2), of
length 19 in H(3), or of length 22 in H(4).

## Lemma 2 (contraction)

Let M be an atom in H(p) and A a proper nonempty subsequence whose ternary
parts sum to 0. Then the binary sum b of A is nonzero. The image of M∖A in
H(p)/⟨b⟩ ≅ H(p − 1) is an atom of length |M| − |A|.

*Proof.*
- **b ≠ 0:** if b = 0, then A would be a proper zero-sum subsequence of M.
- **The image sums to zero:** σ(M∖A) = −σ(A) = (b, 0), and that is 0 in
  the quotient.
- **No proper zero sum survives.** Let B be a proper nonempty subsequence
  of M∖A whose image sums to 0. Then σ(B) is 0 or (b, 0).
  - If σ(B) = 0, B is a proper zero sum of M.
  - If σ(B) = (b, 0), then B·A sums to 2b = 0. B·A ≠ M because B is
    proper in M∖A, so B·A is again a proper zero sum of M.

  Both cases contradict M being an atom. ∎

## Consequence: no short ternary zeros

- **Bound on block length.** Every block A has |M| − |A| ≤ D(H(p − 1)),
  because the contracted atom in H(p − 1) can be no longer than that. For
  an atom of length L in H(p), every ternary-zero block A therefore has
  |A| ≥ L − D(H(p − 1)).
- **Applied at the top two levels:**
  - in H(4), with L = 22 and D(H(3)) = 18, every ternary-zero block has at
    least 4 terms;
  - in H(3), with L = 19 and D(H(2)) = 15, likewise.
- **What this forces on the ternary multiset of M:**
  - no term has ternary part 0, since that is a 1-term block;
  - no point occurs three times;
  - no point occurs together with its negative;
  - no three terms sum to 0.

  Together: the support together with the origin is a cap in F₃⁴ (no three
  collinear points), and every point has multiplicity at most 2.

## The lowest mixed level, H(2), is different

- **Shorter blocks are possible.** D(H(1)) = D(C₃³ ⊕ C₆) = 13 (known;
  Schmid 2011). For a 16-atom in H(2) the bound therefore gives only
  |A| ≥ 16 − 13 = 3.
- **So 3-term zero blocks are not excluded there,** and the cap structure
  is not immediate. Atoms whose ternary multiset contains a 3-term zero
  block are handled by a separate computation (`atoms triple`, log
  `L16_p2_triple.log` in the referee replay). It contracts such a block
  and looks the remainder up in the 13-term catalogue of H(1).
- **Only the cap-structured case** goes through the enumeration below.

## The computation (H(3) and H(4); H(2) as above, plus the triple case)

1. **Enumerate ternary candidates.** List every weighted pointed cap in F₃⁴
   (multiplicity ≤ 2, total weight L, ternary sum 0) up to GL₄(F₃).
   - GL₄(F₃) acts on the ternary component alone. Every candidate atom is
     equivalent to one with a listed ternary multiset.
   - Completeness is checked against a symmetry-free brute-force count.
2. **Contraction filter.** For each 4-term (and, where needed, longer)
   ternary-zero block A, contract it. By Lemma 2, the remainder's ternary
   multiset must be the ternary part of an atom in H(p − 1). That is
   checked by exact lookup in the catalogue computed one level down.
   Candidates with a failing block are excluded.
3. **Polynomial filter.** A survivor needs binary labels in F₂ᵖ. The
   indicator of "binary part sums to 0" over index subsets is a product of
   p affine forms over F₂, so a polynomial of degree ≤ p. It equals 1 on
   the empty selection and 0 on every nonempty ternary-zero selection of a
   one-term deletion. If no such polynomial exists (exact linear algebra
   over F₂), the candidate is excluded.
4. **Exact label search.** For what remains, search for actual binary
   labels.

## Results

| Level | Candidates (zero-total) | Survivors after all filters | Consequence |
|---|---:|---:|---|
| H(2), L = 16 | 407,939 (referee) / 407,938 (Astra) | 0 | D(C₃² ⊕ C₆²) = 15 |
| H(3), L = 19 | 1,695,893 | 0 | D(C₃ ⊕ C₆³) = 18 |
| H(4), L = 22 | 2,203,688 | 1 after contractions, 0 after the polynomial / parity test | D(C₆⁴) = 21 |

**The H(2) count.** The two implementations count one rank-3 boundary
case differently; both report zero atoms.

**The H(4) survivor.** The single contraction survivor has ternary support
{1,3,4,9,10,12,13,27,28,30,31,40} (points of F₃⁴ written in base 3), with 4
and 40 single and the rest doubled. It is excluded three ways:
- `certificate/12-2794-2043.cert`, a degree-4 parity certificate: an odd
  number of ternary-zero masks in which every nonconstant monomial (degree
  1 to 4) has
  even incidence. That contradicts constant term 1;
- the referee's own degree-4 elimination, run on four different deletions;
- a certificate-free exact search after removing a 5-term zero block
  (572,295 nodes).

## What is computer-checked and what is by hand

- **By hand:** Lemmas 1–2 and the cap consequence.
- **By computer, in two independent implementations** (separate code,
  different model families, the same overall strategy):
  - the cap census;
  - the catalogues;
  - the contraction and polynomial filters;
  - the final exclusion.
- **Formalised in Lean** (`lean/`):
  - Lemmas 1–2, the cap consequence and the GL₄(F₃) normalisation are
    kernel-checked;
  - the computation runs as a compiled Lean checker whose soundness is
    kernel-checked (`Lean.ofReduceBool`);
  - the H(4) step in Lean uses exact 14- and 18-term catalogues and a
    verified guided search instead of the parity certificate.
