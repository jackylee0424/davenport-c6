/-!
# `F₃⁴` arithmetic on point codes

A point of `F₃⁴` is a code `0 ≤ c < 81`, `c = d₀ + 3 d₁ + 9 d₂ + 27 d₃`.
Pure core Lean (no Mathlib); compiled natively. The functions in this file are part of the
trusted checker: their meaning is proved in `DavenportC6/Decode.lean`.
-/

namespace DCheck

/-- Coordinatewise sum mod 3. -/
@[inline] def add3 (a b : Nat) : Nat :=
  (a % 3 + b % 3) % 3 + 3 * ((a / 3 % 3 + b / 3 % 3) % 3) +
    9 * ((a / 9 % 3 + b / 9 % 3) % 3) + 27 * ((a / 27 % 3 + b / 27 % 3) % 3)

/-- `-x = x + x` in characteristic 3. -/
@[inline] def neg3 (a : Nat) : Nat := add3 a a

/-- A 4 × 4 matrix over `F₃`, given by its four columns (point codes). -/
structure Mat where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
deriving Inhabited, Repr

/-- `k • x` for a digit `k`. -/
@[inline] def smul3 (k x : Nat) : Nat :=
  if k = 0 then 0 else if k = 1 then x else add3 x x

/-- The matrix applied to the coordinate vector with code `v`. -/
def Mat.app (m : Mat) (v : Nat) : Nat :=
  add3 (add3 (smul3 (v % 3) m.c0) (smul3 (v / 3 % 3) m.c1))
    (add3 (smul3 (v / 9 % 3) m.c2) (smul3 (v / 27 % 3) m.c3))

/-- Sum of a list of codes. -/
def sum3 : List Nat → Nat
  | [] => 0
  | a :: l => add3 a (sum3 l)

end DCheck
