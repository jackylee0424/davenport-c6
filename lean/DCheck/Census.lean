import DCheck.Gen

/-!
# Trusted part of the census: closure check and presentation enumeration

`closureOK levels` certifies that the census levels are closed under one-point extension of
pointed caps up to `GL₄(F₃)`: for every representative `R` of size `s` and every point `y`
that keeps `R ∪ {y}` a pointed cap, an (untrusted) canonical form returns `(img, m)`, and we
check that `m` is invertible, that `m` maps `img` into `R ∪ {y}` with `|img| = |R| + 1`, and
that `img` is a representative of size `s + 1`.

`forSub` enumerates the doubled points of a presentation. Proofs:
`DavenportC6/CensusSound.lean`.
-/

namespace DCheck

/-- Bit mask of a list of codes. -/
def maskOf : List Nat → Nat
  | [] => 0
  | a :: l => maskOf l ||| 2 ^ a

@[inline] def memM (m c : Nat) : Bool := m.testBit c

/-- Strictly increasing list of codes `< 81`. -/
def wellFormed : List Nat → Bool
  | [] => true
  | [a] => decide (a < 81)
  | a :: b :: l => decide (a < b) && wellFormed (b :: l)

/-- Necessary condition for `R ∪ {y}` to be a pointed cap (with `mR = maskOf R`). -/
def capOK (R : List Nat) (mR : Nat) (y : Nat) : Bool :=
  y != 0 && !memM mR y && !memM mR (neg3 y) &&
    R.all (fun a => !memM mR (neg3 (add3 a y)) || neg3 (add3 a y) == a)

/-- `m` is injective, and maps every code of `img` into `y :: R`; `|img| = |R| + 1`. -/
def certOK (R : List Nat) (mR : Nat) (y : Nat) (img : List Nat) (m : Mat) : Bool :=
  (List.range 81).all (fun v => v == 0 || m.app v != 0) &&
    img.all (fun c => decide (c < 81) && (m.app c == y || memM mR (m.app c))) &&
    img.length == R.length + 1 && wellFormed img

/-- Verified lookup: the entry found by binary search equals `x`. -/
def lookupOK (arr : Array (Array Nat)) (x : Array Nat) : Bool :=
  match arr[bsearch arr x]? with
  | some r => r == x
  | none => false

/-- Closure of the census under one-point extension. -/
def closureOK (levels : Array (Array (Array Nat))) : Bool :=
  levels[0]? == some #[#[]] &&
  levels.all (fun lv => lv.all (fun R => wellFormed R.toList)) &&
  (List.range (levels.size - 1)).all fun s =>
    levels[s]!.all fun R =>
      let mR := maskOf R.toList
      (List.range 81).all fun y =>
        !capOK R.toList mR y ||
          (let cm := canon (R.push y)
           certOK R.toList mR y cm.1.toList cm.2 && lookupOK levels[s + 1]! cm.1)

/-- Run `f` on `D.reverse ++ acc` for every sublist `D` of the list with `k` elements. -/
def forSub (f : List Nat → Bool) : Nat → List Nat → List Nat → Bool
  | 0, _, acc => f acc
  | _ + 1, [], _ => true
  | k + 1, a :: R, acc => forSub f k R (a :: acc) && forSub f (k + 1) R acc

/-- All presentations of length `L`: representative `R` of size `s` with `L - s` doubled points
and total zero are passed to `leaf` as the list `R ++ D`. -/
def presentationsOK (levels : Array (Array (Array Nat))) (L : Nat) (leaf : List Nat → Bool) :
    Bool :=
  (List.range levels.size).all fun s =>
    !(decide (s ≤ L) && decide (L ≤ 2 * s)) ||
      levels[s]!.all fun R =>
        let sR := sum3 R.toList
        forSub (fun D => add3 sR (sum3 D) != 0 || leaf (R.toList ++ D)) (L - s) R.toList []

end DCheck
