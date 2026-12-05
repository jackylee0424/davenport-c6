# Lean 4 formalisation of D(C₆⁴) = 21

This directory is a Lean 4 + Mathlib proof of the main theorem of this repository,
D(C₆⁴) = 21, and of the upper bounds D(C₃ ⊕ C₆³) ≤ 18 and D(C₃² ⊕ C₆²) ≤ 15 used on the way.

- **Proved in the kernel:**
  - the lower bounds;
  - every reduction lemma;
  - the soundness of the checker.
- **Trusted:** three finite computations. Lean's compiled code runs each one and must return
  `true` (see [Trust base](#trust-base)).
- **Independence:** the Lean checker recomputes everything from scratch. It reads no files
  and does not use the C++ outputs or `certificate/`.

> **Status:** `lake build` passed on 2026-12-05 with Lean v4.29.1 / Mathlib v4.29.1.
> The axiom output is below.

## What is proved

Here `H p` is the group `C₂ᵖ ⊕ C₃⁴`, written `(Fin p → ZMod 2) × (Fin 4 → ZMod 3)`
(`DavenportC6/Levels.lean`). The statements below are copied from the sources (namespace
`DavenportC6`).

**Main theorem** (`DavenportC6/H4.lean`):

```lean
/-- **D(C₆⁴) ≤ 21.** -/
theorem davenport_C6_4_upper :
    ∀ s : Fin 21 → (Fin 4 → ZMod 6), ∃ T : Finset (Fin 21), T.Nonempty ∧ ∑ i ∈ T, s i = 0

/-- **D(C₆⁴) ≥ 21.** -/
theorem davenport_C6_4_lower :
    ∃ s : Fin 20 → (Fin 4 → ZMod 6), ∀ T : Finset (Fin 20), T.Nonempty → ∑ i ∈ T, s i ≠ 0

/-- **The Davenport constant of `C₆⁴` is 21.** -/
theorem davenport_C6_4 : UpperStatement ∧ davenport (Fin 4 → ZMod 6) = 21
```

**Intermediate levels** (`H3.lean`, `LowerH3.lean`, `H2.lean`, `LowerH2.lean`):

```lean
/-- Every sequence of 18 elements of `H(3) ≅ C₃ ⊕ C₆³` has a nonempty zero-sum
subsequence. -/
theorem everyZeroSum_H3 : EveryZeroSum (H 3) 18

/-- `D(H(3)) ≥ 18`. -/
theorem lower_H3 : ∃ s : Fin 17 → H 3, ∀ T : Finset (Fin 17), T.Nonempty → ∑ i ∈ T, s i ≠ 0

/-- Every sequence of 15 elements of `H(2) ≅ C₃² ⊕ C₆²` has a nonempty zero-sum
subsequence. -/
theorem everyZeroSum_H2 : EveryZeroSum (H 2) 15

/-- `D(H(2)) ≥ 15`. -/
theorem lower_H2 : ∃ s : Fin 14 → H 2, ∀ T : Finset (Fin 14), T.Nonempty → ∑ i ∈ T, s i ≠ 0
```

**By-products** (`H2.lean`). `ZSFBound α d` means D(α) ≤ d + 1; see below.

```lean
/-- `D(C₃⁴) ≤ 9`. -/
theorem zsfBound_H0' : ZSFBound (H 0) 8

/-- `D(H(1)) = D(C₃³ ⊕ C₆) ≤ 13`. -/
theorem zsfBound_H1' : ZSFBound (H 1) 12
```

**What the intermediate results do and do not say:**
- For H(2) and H(3), the upper and lower statements together mean D(H 2) = 15 and
  D(H 3) = 18. They are not restated as `davenport (H 2) = 15`.
- The isomorphisms H 2 ≅ C₃² ⊕ C₆² and H 3 ≅ C₃ ⊕ C₆³ are not formalised; the results are
  stated for `H 2` and `H 3`.
- The only CRT map formalised is the injection C₆⁴ → H 4 (`crtHom`, `crtHom_injective` in
  `Levels.lean`), which is what the main theorem needs.
- For H(0) and H(1), only the upper bounds are proved.

## Definitions, and why they match D(G)

From `DavenportC6/Statement.lean` (imports only Mathlib; this is the file to audit):

```lean
/-- Every sequence of length `n` in `α` has a nonempty zero-sum subsequence. -/
def EveryZeroSum (α : Type*) [AddCommMonoid α] (n : ℕ) : Prop :=
  ∀ s : Fin n → α, ∃ T : Finset (Fin n), T.Nonempty ∧ ∑ i ∈ T, s i = 0

/-- The Davenport constant `D(α)`: the least `n` such that every sequence of length `n` has a
nonempty zero-sum subsequence (`sInf ∅ = 0` for groups where no such `n` exists). -/
noncomputable def davenport (α : Type*) [AddCommMonoid α] : ℕ :=
  sInf {n | EveryZeroSum α n}

/-- The upper bound `D(C₆⁴) ≤ 21`, spelled out. -/
def UpperStatement : Prop :=
  ∀ s : Fin 21 → (Fin 4 → ZMod 6), ∃ T : Finset (Fin 21), T.Nonempty ∧ ∑ i ∈ T, s i = 0

/-- The lower bound `D(C₆⁴) ≥ 21`, spelled out. -/
def LowerStatement : Prop :=
  ∃ s : Fin 20 → (Fin 4 → ZMod 6), ∀ T : Finset (Fin 20), T.Nonempty → ∑ i ∈ T, s i ≠ 0
```

**Why these match the mathematical definition.** The main README defines D(G) as the least ℓ
such that every sequence of ℓ elements of G has a nonempty zero-sum subsequence.
- **The group.** `Fin 4 → ZMod 6`, with pointwise addition, is C₆⁴.
- **Sequences.** A sequence of length n is a function `Fin n → G`, so repeated terms are
  allowed.
- **Subsequences.** A subsequence is a set `T` of indices; "nonempty zero-sum" is
  `T.Nonempty ∧ ∑ i ∈ T, s i = 0`.
- **Least length.** `davenport` is the infimum of the set of good lengths. That set is upward
  closed (`EveryZeroSum.mono`, `Glue.lean`), so its least element is the threshold D(G).
  For C₆⁴ the set contains 21, so the convention `sInf ∅ = 0` plays no role.
- **The equality.** `davenport_eq_21_of` (`Glue.lean`) derives
  `davenport (Fin 4 → ZMod 6) = 21` from `UpperStatement` and `LowerStatement`.

**Internal notions** (not part of the statement):
- `ZSF M`: the multiset `M` has no nonempty zero-sum sub-multiset.
- `IsAtom M`: a minimal zero-sum multiset (`Atoms.lean`).
- `ZSFBound α d`: every multiset with more than `d` terms is not zero-sum-free, that is,
  D(α) ≤ d + 1.
- `AtomT p T`: the multiset `T ⊆ F₃⁴` is the ternary part of an atom of `H p`
  (`Levels.lean`).
- `everyZeroSum_of_zsfBound`: the bridge from `ZSFBound` back to the indexed statement
  `EveryZeroSum`.

**Known cosmetic issue.** The module docstring of `Statement.lean` says the proofs are in
`DavenportC6/Main.lean`. No such file exists; the final theorems are in
`DavenportC6/H4.lean`. Editing `Statement.lean` would invalidate the whole build, so the
docstring is left as built.

## Trust base

**Axioms.** `#print axioms` (output recorded below) lists:

- **`propext`, `Classical.choice`, `Quot.sound`:** the standard axioms of Lean and Mathlib.
  They are the only axioms of `davenport_C6_4_lower`, `lower_H3` and `lower_H2`, which are
  pure kernel proofs with no computation.
- **`Lean.ofReduceBool`:** the Lean core axiom
  `ofReduceBool (a b : Bool) (h : Lean.reduceBool a = b) : a = b`.
  - To type-check `h`, the kernel does not reduce `a` symbolically. It runs the compiled
    native code of `a` and compares the result with `b`.
  - Using this axiom means trusting that the compiled code computed the right Boolean:
    the Lean compiler, the C compiler, and the runtime. The runtime includes `Nat`/GMP
    arithmetic, `Array`, `Std.HashSet` and the `Task` thread pool.
- **`Lean.trustCompiler`:** a marker axiom `trustCompiler : True`. In this Lean version
  `Lean.ofReduceBool` depends on it, so `#print axioms` lists both. Together they stand for
  one trust assumption: "the compiled code returned `true`".

**The trusted computations.** There are exactly three, each a closed Boolean constant
evaluated once by the compiled checker:

| Theorem | Statement | Module | Notes |
|---|---|---|---|
| `checkH2Val_eq_true` | `checkH2Val = true` (`checkH2Val := checkH2 20`) | `H2.lean` | written as `Lean.ofReduceBool checkH2Val true rfl`, so the elaborator and the kernel each evaluate it once |
| `checkH3Val_eq_true` | `checkH3Val = true` (`checkH3Val := checkH3 20`) | `H3.lean` | `native_theorem` |
| `checkH4Val_eq_true` | `checkH4Val = true` (`checkH4Val := checkH4 20`) | `H4.lean` | `native_theorem` |

**What `native_theorem` does.** It is a small command defined in `DavenportC6/Native.lean`.
- It adds `thm : c = true` with proof term
  `Lean.ofReduceBool c true (Eq.refl true)`, sent directly to the kernel. The kernel checks
  the declaration as usual; only the elaborator's separate evaluation is skipped.
- It is not `native_decide`. In Lean 4.29, `native_decide` adds a fresh auxiliary axiom per
  use instead of `Lean.ofReduceBool`.
- `#print axioms` shows that `native_theorem` introduces no other axiom.

**What is proved in the kernel.** Everything else, in particular one soundness theorem per
level, of the form "check returns `true` → mathematical statement":

```lean
theorem zsfBound_H3_of (h : checkH3 20 = true) : ZSFBound (H 3) 17          -- H3Sound.lean
theorem davenport_C6_4_of_check (h4 : checkH4 20 = true) :
    UpperStatement ∧ davenport (Fin 4 → ZMod 6) = 21                         -- H4Sound.lean
```

The H(2) step works the same way, through `checkH2_facts` and `zsfBound_H0/H1/H2` in
`H2.lean` and `ChainSound.lean`. So the only unverified step is "the compiled code computed
`true`". If the checker had a logic bug, the kernel would reject these soundness proofs. A
bug that only made a check return `false` would make the build fail, not prove anything
false.

**Untrusted helpers inside the checker.** The checker contains producers whose output is
re-verified by trusted code. The soundness proofs assume nothing about these outputs, so
the helpers cannot make a false check pass. They are:
- canonical forms under GL₄(F₃);
- searches for parity certificates (Gaussian elimination);
- presentation lookups;
- term orderings;
- the selection of zero masks.

They are marked "untrusted" in the source comments.

**Checked by grep over the staged sources** (`stage.sh` fails otherwise):
- no `sorry` or `admit`;
- no `axiom` declarations;
- no `@[implemented_by]` or `@[extern]`;
- no `native_decide`;
- no `partial` or `unsafe` definitions.

The parallel helpers (`DCheck4/Par.lean`) use `Task.spawn`. Logically `Task.spawn f` is
`⟨f ()⟩`, so `ParSound.lean` proves each helper equal to its sequential version by `rfl`.
Only the compiled code runs threads, which is covered by the trust in the compiler above.

**Build settings.** The checker libraries `DCheck` and `DCheck4` import only the Lean core
and are compiled with `precompileModules = true`. `H3.lean` and `H4.lean` set
`set_option Elab.async false` so that the kernel can see the compiled code.

## How the checker relates to PROOF.md

The Lean development follows `../PROOF.md`, with the differences noted below.

| PROOF.md | Lean |
|---|---|
| Lemma 1 (atoms ⇔ D bound) | `Atoms.lean`: `ZSF.isAtom_cons`, `IsAtom.zsf_erase`, `zsfBound_of_noAtom`, `noAtom_of_zsfBound` |
| CRT, H(4) = C₆⁴ | `Levels.lean`: `crtHom`, `crtHom_injective`; `ZSFBound.of_injective` transports the bound |
| Lemma 2 (contraction) | `Levels.lean`: `contraction`, `AtomT.contract` (the quotient H(p)/⟨b⟩ ≅ H(p−1) is the explicit map `proj`) |
| Consequence: blocks ≥ 4 terms, cap support, multiplicity ≤ 2 | `AtomT.block_card`, `AtomT.noShortZero` (`Levels.lean`); `noShort_pcap` (`CensusSound.lean`) |
| Step 1: weighted pointed caps up to GL₄(F₃) | `DCheck/Gen.lean` generates orbit representatives (sizes 0–20, none of size 20), porting the canonical form of `implementation-referee/census.cpp`. **Completeness is proved differently from PROOF.md** (see below). `presentations_sound`: every candidate is GL₄(F₃)-equivalent to a listed `R ++ D` (`D` = doubled points) that the leaf test accepts. |
| Step 2: contraction filter | `exclLower` over 4-term zero blocks (`exclLower_sound`, `LeafSound.lean`); remainders tested one level down (details below) |
| Step 3: polynomial filter | parity certificates (details below) |
| Step 4: exact label search | `exactExcl` and the guided search (details below) |
| H(2): the 3-term-block case | `leaf13` (`DCheck/Chain.lean`): every candidate 13-term presentation of H(1), extended by every zero triple |

**Step 1, completeness.** PROOF.md checks completeness against a brute-force count. Lean
uses `closureOK`, a closure certificate, and `orbit_complete`:
- For every representative and every admissible extension point, an untrusted canonical
  form gives an image and a matrix.
- The checker verifies that the matrix is injective, maps the image into the extended cap,
  and that the image is a listed representative of the next size.
- So completeness does not depend on the canonical form being correct.

**Step 2, where the remainders are tested:**
- **H(1):** by recomputing `leaf1`.
- **H(2) and H(3):** by lookup in a catalogue (`DCheck4/Catalog.lean`, `CatalogSound.lean`).
  - The catalogue is defined functionally as the list of presentations the lower-level
    test does not exclude, so it is complete by construction.
  - A lookup is verified with an explicit invertible map and multiset equality, by counting
    codes.
  - A catalogue only has to be a superset of the true atoms. The 15-term catalogue used for
    H(3) uses no exact search at level 2.

**Step 3, parity certificates** (`parityOK`, `parityOK2`, `parityFast`):
- A certificate is an odd family of zero masks of a one-term deletion, with even incidence
  on every monomial of degree 1..p. It contradicts the degree-≤p indicator ∏ⱼ(1 + ℓⱼ).
- Proved in `parity_claim` / `parity_main` (`LeafSound.lean`) and `parityOK2_sound`
  (`FastSound.lean`).
- Certificates are found by untrusted elimination and checked by counting.

**Step 4, exact label search:**
- **H(2):** `exactExcl`, a DFS over subset-sum tables; `dfs_complete` (`ExactSound.lean`).
- **H(3) and H(4):** the polynomial-guided search `guidedExcl` / `guidedExclG`
  (`DCheck4/Guided.lean`).
  - **Elimination invariant:** every row of the F₂ elimination is an XOR of incidence
    vectors of verified zero masks (`GuidedSpan.lean`).
  - **Row values:** on a zero-sum-free labelling every row has value 0, by Möbius inversion
    (`Mobius.lean`, `GuidedValue.lean`).
  - **Symmetry break:** the GL_p(F₂) normal form (`SymBreak.lean`).
  - **Completeness:** `dfsG_complete`, `guidedExcl_sound` (`GuidedDfs*.lean`,
    `GuidedSound.lean`).
  - In short, the elimination is run as trusted code, and what it computes is proved.

**The levels in Lean:**

| Level | Check | What it does |
|---|---|---|
| H(0), H(1), H(2) | `checkH2 20` (`DCheck/Chain.lean`) | Proves D(C₃⁴) ≤ 9 and D(C₃³ ⊕ C₆) ≤ 13 itself, then D(H 2) ≤ 15. The literature values (Olson; Schmid 2011) and D(C₆³) = 16 are not used. |
| H(3) | `checkH3 20` (`DCheck4/ChainH3.lean`) | Builds the 15-term catalogue of H(2), then excludes every 19-term candidate by contraction, degree-3 parity or guided search. |
| H(4) | `checkH4 20` (`DCheck4/ChainH4.lean`) | Builds an exact 14-term catalogue of H(2) and an exact 18-term catalogue of H(3), then excludes every 22-term candidate by contraction into the 18-term catalogue or by guided search, which includes the degree-4 parity test at the root. |

**The H(4) route differs from PROOF.md.** PROOF.md excludes the single contraction survivor
with `certificate/12-2794-2043.cert`. Lean does not use that file.

**Counts.** The proof returns only a Boolean, so the build itself prints no counts. In
separate benchmark runs of the same checker code, the H(3) counts equal those of
`implementation-referee`:
- 1,695,893 zero-total candidates;
- 1,581,924 excluded by contraction;
- 113,944 excluded by degree 3;
- 25 settled by exact search.

## Build

**Versions:**
- Lean `v4.29.1` (`lean-toolchain`: `leanprover/lean4:v4.29.1`).
- Mathlib `v4.29.1` (`lake-manifest.json`: mathlib4 rev `5e932f97dd25535344f80f9dd8da3aab83df0fe6`).

**Requirements:**
- Linux, or WSL on Windows.
- `elan` on the `PATH`.
- Peak RAM was not recorded. The reference machine had about 54 GB available to the build.
- Native Windows and macOS were not tested.

```sh
cd lean
lake exe cache get            # downloads the prebuilt Mathlib (otherwise Mathlib builds from source)
ulimit -s unlimited           # the reference build ran with an unlimited stack
LEAN_NUM_THREADS=8 lake build 2>&1 | tee build.log
```

**Settings of the reference build:**
- `lakefile.toml` passes `--tstack=4000000` to the `DavenportC6` modules.
- The reference build pinned Lean to 8 cores (`taskset -c 0-7`) with `LEAN_NUM_THREADS=8`.
- The H(3) and H(4) checks spawn one task per cap representative, so they use as many
  worker threads as the runtime provides.

**Expected time on 8 cores** (Mathlib from the cache):

| Module | What runs | Expected | Measured |
|---|---|---|---|
| `DavenportC6.H2` | `checkH2 20`, single-threaded, evaluated twice | ~26 min | ~26 min (from an earlier build; cached in the reference run) |
| `DavenportC6.H3` | `checkH3 20`, 8 threads, once | ~35 min | 2,318 s (38.6 min) |
| `DavenportC6.H4` | `checkH4 20`, 8 threads, once | ~3.6 h (estimate) | 11,315 s (3.14 h) |
| everything else | kernel proofs | a few minutes | included in the total |
| **total** (wall clock) | | **~4.5–5 h** | 211.5 min with H2 cached, so about 4 h from scratch |

**Recorded output.** The build prints the `#print axioms` lines placed at the end of `H2.lean`,
`H3.lean`, `H4Sound.lean` and `H4.lean`. Recorded output:

```text
'DavenportC6.davenport_C6_4' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Lean.trustCompiler, Quot.sound]
'DavenportC6.davenport_C6_4_upper' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Lean.trustCompiler, Quot.sound]
'DavenportC6.davenport_C6_4_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'DavenportC6.everyZeroSum_H3' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Lean.trustCompiler, Quot.sound]
'DavenportC6.lower_H3' depends on axioms: [propext, Classical.choice, Quot.sound]
'DavenportC6.everyZeroSum_H2' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Lean.trustCompiler, Quot.sound]
'DavenportC6.lower_H2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Re-checking the axioms after a build.** Importing the built `.olean` files does not
re-run the checks:

```sh
cd lean
cat > Axioms.lean <<'EOF'      # scratch file, not part of the library
import DavenportC6.H4
#print axioms DavenportC6.davenport_C6_4
#print axioms DavenportC6.davenport_C6_4_lower
#print axioms DavenportC6.everyZeroSum_H3
#print axioms DavenportC6.everyZeroSum_H2
EOF
lake env lean Axioms.lean && rm Axioms.lean
```

Do not run `lake env lean DavenportC6/H4.lean`. It would re-run the 3.6-hour H(4) evaluation.

## Files

| Path | Contents |
|---|---|
| `DavenportC6/Statement.lean` | the definitions and statements (audit this) |
| `DavenportC6/H4.lean` | the final theorems; the trusted fact `checkH4Val_eq_true` |
| `DavenportC6/H3.lean`, `H2.lean` | the H(3) and H(2) levels; the trusted facts `checkH3Val_eq_true`, `checkH2Val_eq_true` |
| `DavenportC6/Lower*.lean` | the lower-bound witnesses (kernel only) |
| `DavenportC6/Atoms.lean`, `Levels.lean`, `Glue.lean` | Lemma 1, Lemma 2, CRT, glue |
| `DavenportC6/Decode.lean`, `CensusSound.lean` | point codes ↔ F₃⁴; census soundness and the GL₄(F₃) normalisation |
| `DavenportC6/LeafSound.lean`, `ExactSound.lean`, `ChainSound.lean`, `FastSound.lean` | soundness of contraction, parity and exact-search tests |
| `DavenportC6/CatalogSound.lean`, `ParSound.lean` | catalogue lookups, parallel helpers |
| `DavenportC6/Mobius.lean`, `SymBreak.lean`, `Guided*.lean` | soundness of the guided search |
| `DavenportC6/H3Sound.lean`, `H4Sound.lean` | the reduction from the Boolean checks to the bounds |
| `DavenportC6/Native.lean` | the `native_theorem` command |
| `DCheck/`, `DCheck4/` | the checker (core Lean only, compiled) |

Licence: MIT, as for the rest of this repository (see `../LICENSE`). The Lean files carry
no per-file headers.
