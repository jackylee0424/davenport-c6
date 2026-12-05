import DavenportC6.ChainSound
import DavenportC6.LowerH2
import DavenportC6.Glue

/-!
# `D(C₃⁴) = 9`, `D(C₃³ ⊕ C₆) = 13`, `D(C₃² ⊕ C₆²) ≤ 15` (upper bounds)

The only trusted computation: `checkH2Val = true`, evaluated by compiled code through
`Lean.ofReduceBool`. Everything else is kernel-checked.
-/

namespace DavenportC6

open DCheck

/-- Census (levels `0..20`, closure-checked) and the exclusions at `H(0)`, `H(1)`, `H(2)`. -/
def checkH2Val : Bool := checkH2 20

-- The native evaluation allocates, and Lean counts allocations as heartbeats.
set_option maxHeartbeats 0 in
set_option linter.deprecated false in
/-- **The trusted step**: the compiled checker returns `true`. -/
theorem checkH2Val_eq_true : checkH2Val = true :=
  Lean.ofReduceBool checkH2Val true rfl

theorem checkH2_facts : ∃ levels : Array (Array (Array ℕ)),
    closureOK levels = true ∧ levels.back? = some #[] ∧
    presentationsOK levels 10 leaf0 = true ∧ presentationsOK levels 14 leaf1 = true ∧
    presentationsOK levels 16 leaf2 = true ∧ presentationsOK levels 13 leaf13 = true := by
  have h := checkH2Val_eq_true
  simp only [checkH2Val, checkH2, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨_, h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- `D(C₃⁴) ≤ 9`. -/
theorem zsfBound_H0' : ZSFBound (H 0) 8 := by
  obtain ⟨levels, hcl, hlast, h10, -, -, -⟩ := checkH2_facts
  exact zsfBound_H0 hcl hlast h10

/-- `D(H(1)) = D(C₃³ ⊕ C₆) ≤ 13`. -/
theorem zsfBound_H1' : ZSFBound (H 1) 12 := by
  obtain ⟨levels, hcl, hlast, -, h14, -, -⟩ := checkH2_facts
  exact zsfBound_H1 hcl hlast zsfBound_H0' h14

/-- `D(H(2)) = D(C₃² ⊕ C₆²) ≤ 15`. -/
theorem zsfBound_H2' : ZSFBound (H 2) 14 := by
  obtain ⟨levels, hcl, hlast, -, -, h16, h13⟩ := checkH2_facts
  exact zsfBound_H2 hcl hlast zsfBound_H0' zsfBound_H1' h16 h13

/-- Every sequence of 15 elements of `H(2) ≅ C₃² ⊕ C₆²` has a nonempty zero-sum
subsequence. -/
theorem everyZeroSum_H2 : EveryZeroSum (H 2) 15 := everyZeroSum_of_zsfBound zsfBound_H2'

end DavenportC6

/-! Axiom report (printed at build time). -/
#print axioms DavenportC6.everyZeroSum_H2
#print axioms DavenportC6.lower_H2
#print axioms DavenportC6.upperStatement_of_noAtom22
#print axioms DavenportC6.davenport_eq_21_of
#print axioms DavenportC6.lowerStatement
