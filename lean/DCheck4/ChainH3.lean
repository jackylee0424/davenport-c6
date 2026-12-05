import DCheck.Chain
import DCheck4.Catalog
import DCheck4.Fast
import DCheck4.Guided

/-!
# The exclusion chain for `H(3)`

* `leafA2`: level 2 for catalogue candidates (caps): contraction to level 1, degree 2 (no
  exact search: the catalogue is a superset of the true atoms, which is sound).
* `leaf3 levels K15 cm`: a 19-candidate of `H(3)`: contraction into the catalogue of 15-term
  `H(2)` presentations not excluded by `leafA2`, or degree 3, or the guided exact search.
-/

namespace DCheck

def leafA2 (P : List Nat) : Bool :=
  exclLower leaf1 P (blocks4 P) || parityFast 2 P

def leaf3 (levels : Array (Array (Array Nat))) (K15 : Array (Array (List (List Nat))))
    (cm : Array Nat) (P : List Nat) : Bool :=
  exclLower (lowerCat levels K15 15) P (blocks4 P) || parityFast 3 P || guidedExcl 3 cm P

/-- `D(H(3)) ≤ 18`, given `D(H(2)) ≤ 15`. -/
def checkH3 (n : Nat) : Bool :=
  let levels := genLevels n
  let K15 := buildCat levels 15 leafA2
  let cm := buildColMon 3 18
  closureOK levels && levels.back? == some #[] &&
    presentationsOKPar levels 19 (leaf3 levels K15 cm)

end DCheck
