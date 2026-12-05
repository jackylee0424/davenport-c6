import DCheck4.ChainH3

/-!
# The exclusion chain for `H(4)`

* `leafA2g cm2`: level 2 with the guided exact search: an exact catalogue of the 14-term atoms
  of `H(2)`.
* `leaf3c levels K14 cm`: an 18-candidate of `H(3)`: contraction into that catalogue, or the
  guided exact search (which includes the degree-3 parity test at the root): an exact
  catalogue of the 18-atoms of `H(3)`.
* `leaf4 levels K18 cm`: a 22-candidate of `H(4)`: contraction into that catalogue, or the
  guided exact search (which includes the degree-4 parity test at the root).
-/

namespace DCheck

def leafA2g (cm : Array Nat) (P : List Nat) : Bool :=
  exclLower leaf1 P (blocks4 P) || parityFast 2 P || guidedExclG 2 cm P

def leaf3c (levels : Array (Array (Array Nat))) (K14 : Array (Array (List (List Nat))))
    (cm : Array Nat) (P : List Nat) : Bool :=
  exclLower (lowerCat levels K14 14) P (blocks4 P) || guidedExclG 3 cm P

def leaf4 (levels : Array (Array (Array Nat))) (K18 : Array (Array (List (List Nat))))
    (cm : Array Nat) (P : List Nat) : Bool :=
  exclLower (lowerCat levels K18 18) P (blocks4 P) || guidedExclG 4 cm P

/-- `D(H(4)) ≤ 21`, given `D(H(3)) ≤ 18`. -/
def checkH4 (n : Nat) : Bool :=
  let levels := genLevels n
  let K14 := buildCat levels 14 (leafA2g (buildColMon 2 13))
  let K18 := buildCat levels 18 (leaf3c levels K14 (buildColMon 3 17))
  closureOK levels && levels.back? == some #[] &&
    presentationsOKPar levels 22 (leaf4 levels K18 (buildColMon 4 21))

end DCheck
