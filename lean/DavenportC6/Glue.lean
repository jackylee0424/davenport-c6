import DavenportC6.Lower
import DavenportC6.Levels

/-!
# Glue: from "no 22-atom in `H(4)`" to `D(C₆⁴) = 21`

Kernel proofs. The remaining input is the census fact `NoAtom22`, i.e. that no ternary
multiset of length 22 carries an atom of `H(4) = C₂⁴ ⊕ C₃⁴`.
-/

namespace DavenportC6

/-- No atom of length 22 in `H(4) ≅ C₆⁴`, phrased on ternary parts. -/
def NoAtom22 : Prop := ∀ T : Multiset V, T.card = 22 → ¬ AtomT 4 T

theorem upperStatement_of_noAtom22 (h : NoAtom22) : UpperStatement := by
  have hb : ZSFBound (H 4) 20 := zsfBound_of_noAtomT h
  exact everyZeroSum_of_zsfBound (hb.of_injective crtHom_injective)

/-- `EveryZeroSum` is upward closed. -/
theorem EveryZeroSum.succ {α : Type*} [AddCommMonoid α] {n : ℕ} (h : EveryZeroSum α n) :
    EveryZeroSum α (n + 1) := by
  intro s
  obtain ⟨T, hT, hs⟩ := h (fun i => s i.castSucc)
  refine ⟨T.map Fin.castSuccEmb, by simpa using hT, ?_⟩
  simpa using hs

theorem EveryZeroSum.mono {α : Type*} [AddCommMonoid α] {n m : ℕ} (h : EveryZeroSum α n)
    (hnm : n ≤ m) : EveryZeroSum α m := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact ih.succ

theorem davenport_eq_21_of (hu : UpperStatement) (hl : LowerStatement) :
    davenport (Fin 4 → ZMod 6) = 21 := by
  have h21 : EveryZeroSum (Fin 4 → ZMod 6) 21 := hu
  have hn20 : ¬ EveryZeroSum (Fin 4 → ZMod 6) 20 := by
    intro h
    obtain ⟨s, hs⟩ := hl
    obtain ⟨T, hT, hsum⟩ := h s
    exact hs T hT hsum
  apply le_antisymm
  · exact Nat.sInf_le h21
  · apply le_csInf ⟨21, h21⟩
    intro n hn
    by_contra hlt
    exact hn20 (EveryZeroSum.mono hn (by omega))

end DavenportC6
