import DCheck.Leaf
import DCheck.Exact

/-!
# The exclusion chain up to `H(2) = C₂² ⊕ C₃⁴`

* `leaf0`: an atom of `C₃⁴` has no proper zero block.
* `leaf1`: level 1, using `D(C₃⁴) ≤ 9`; contraction bound, then the degree-1 parity test
  (exact at level 1).
* `leaf2`: level 2, using `D(H(1)) ≤ 13`; contraction to level 1 (`leaf1` on the remainder),
  contraction bound, degree-2 parity test, exact label search.
* `leaf13`: the 13-atoms of `H(1)` extended by every 3-term zero block (the case of an
  `H(2)` 16-atom with a ternary-zero 3-block).
-/

namespace DCheck

def leaf0 (P : List Nat) : Bool :=
  (zeroMasks P).any (blockOK P)

def leaf1 (P : List Nat) : Bool :=
  exclBound 8 P (blocks4 P) || parityExcl 1 P (zeroMasks P)

def leaf2 (P : List Nat) : Bool :=
  exclLower leaf1 P (blocks4 P) ||
    (let zm := zeroMasks P
     exclBound 12 P zm || parityExcl 2 P zm || exclLower leaf1 P zm) ||
    exactExcl 2 P

/-- `f [a, b, c]` for all codes `a ≤ b ≤ c < 81` with `a + b + c = 0`. -/
def triplesAll (f : List Nat → Bool) : Bool :=
  (List.range 81).all fun a => (List.range 81).all fun b => (List.range 81).all fun c =>
    !(decide (a ≤ b) && decide (b ≤ c) && add3 (add3 a b) c == 0) || f [a, b, c]

def leaf13 (P : List Nat) : Bool :=
  leaf1 P || triplesAll (fun A => leaf2 (P ++ A))

/-- The whole computation for `D(H(2)) = 15` (and `D(H(1)) = 13`, `D(C₃⁴) = 9`). -/
def checkH2 (n : Nat) : Bool :=
  let levels := genLevels n
  closureOK levels && levels.back? == some #[] &&
    presentationsOK levels 10 leaf0 && presentationsOK levels 14 leaf1 &&
    presentationsOK levels 16 leaf2 && presentationsOK levels 13 leaf13

end DCheck
