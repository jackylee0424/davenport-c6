import Mathlib

/-!
# The Davenport constant of `C₆⁴`

Statement only; meant to be audited on its own. The proofs are in `DavenportC6/Main.lean`.

* `davenport_C6_4_upper`: every sequence of 21 elements of `(ℤ/6)⁴` has a nonempty
  zero-sum subsequence;
* `davenport_C6_4_lower`: some sequence of 20 elements has none;
* together: `davenport (Fin 4 → ZMod 6) = 21`.

A *sequence* of length `n` is a function `Fin n → G` (repetitions allowed); a subsequence is a
subset of the index set.
-/

namespace DavenportC6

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

end DavenportC6
