import DavenportC6.H4Sound
import DavenportC6.Native

/-!
# `D(C₆⁴) = 21`

The trusted computations are `checkH2Val = true` (`H2.lean`), `checkH3Val = true`
(`H3.lean`) and `checkH4Val = true` (here), each evaluated by the compiled checker
(`Lean.ofReduceBool`); everything else is kernel-checked.
-/

-- `native_theorem` needs the compiled code of `checkH4Val` to be available to the kernel.
set_option Elab.async false

namespace DavenportC6

open DCheck

/-- The 14-term and 18-term catalogues and the exclusion of all 22-term candidates. -/
def checkH4Val : Bool := checkH4 20

set_option maxHeartbeats 0 in
-- The trusted step (kernel native evaluation, once).
native_theorem checkH4Val_eq_true : checkH4Val

/-- **D(C₆⁴) ≤ 21.** -/
theorem davenport_C6_4_upper :
    ∀ s : Fin 21 → (Fin 4 → ZMod 6), ∃ T : Finset (Fin 21), T.Nonempty ∧ ∑ i ∈ T, s i = 0 :=
  (davenport_C6_4_of_check checkH4Val_eq_true).1

/-- **D(C₆⁴) ≥ 21.** -/
theorem davenport_C6_4_lower :
    ∃ s : Fin 20 → (Fin 4 → ZMod 6), ∀ T : Finset (Fin 20), T.Nonempty → ∑ i ∈ T, s i ≠ 0 :=
  lowerStatement

/-- **The Davenport constant of `C₆⁴` is 21.** -/
theorem davenport_C6_4 : UpperStatement ∧ davenport (Fin 4 → ZMod 6) = 21 :=
  davenport_C6_4_of_check checkH4Val_eq_true

end DavenportC6

#print axioms DavenportC6.davenport_C6_4
#print axioms DavenportC6.davenport_C6_4_upper
#print axioms DavenportC6.davenport_C6_4_lower
