import DavenportC6.H3Sound
import DavenportC6.LowerH3
import DavenportC6.Native

/-!
# `D(C₃ ⊕ C₆³) = 18`: the `H(3)` level

The only trusted computation: `checkH3Val = true`, evaluated once by the kernel with the
compiled checker (`native_theorem`, i.e. `Lean.ofReduceBool`). Everything else is
kernel-checked.
-/

-- `native_theorem` needs the compiled code of `checkH3Val` to be available to the kernel.
set_option Elab.async false

namespace DavenportC6

open DCheck

/-- Census, the 15-term catalogue of `H(2)` and the exclusion of all 19-term candidates. -/
def checkH3Val : Bool := checkH3 20

set_option maxHeartbeats 0 in
-- The trusted step (kernel native evaluation, once).
native_theorem checkH3Val_eq_true : checkH3Val

/-- `D(H(3)) ≤ 18`. -/
theorem zsfBound_H3' : ZSFBound (H 3) 17 := zsfBound_H3_of checkH3Val_eq_true

/-- Every sequence of 18 elements of `H(3) ≅ C₃ ⊕ C₆³` has a nonempty zero-sum
subsequence. -/
theorem everyZeroSum_H3 : EveryZeroSum (H 3) 18 := everyZeroSum_of_zsfBound zsfBound_H3'

end DavenportC6

#print axioms DavenportC6.everyZeroSum_H3
#print axioms DavenportC6.lower_H3
