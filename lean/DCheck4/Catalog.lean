import DCheck.Leaf
import DCheck4.Par

/-!
# Catalogue lookups (for the levels H(3), H(4); M4 groundwork)

`buildCat levels L leaf` lists, for every representative `R = levels[s][i]`, the doubled-point
lists `D` (sublists of `R`, total zero) whose presentation `R ++ D` is **not** excluded by
`leaf`. By construction every other presentation is excluded.

`lowerCat levels K Q` excludes a multiset `Q` by finding (untrusted) a presentation
`(s, i, D)` with `Q = m(R ++ D)` for an invertible `m` (checked by counting codes), with
`D ∉ K[s][i]`.
-/

namespace DCheck

/-- All sublists of length `k`. -/
def subsLen : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, a :: l => (subsLen k l).map (a :: ·) ++ subsLen (k + 1) l

/-- The catalogue of non-excluded presentations of length `L`. -/
def buildCat (levels : Array (Array (Array Nat))) (L : Nat) (leaf : List Nat → Bool) :
    Array (Array (List (List Nat))) :=
  levels.mapIdx fun s lv => parMap lv fun R =>
    if s ≤ L ∧ L ≤ 2 * s then
      (subsLen (L - s) R.toList).filter fun D =>
        add3 (sum3 R.toList) (sum3 D) == 0 && !leaf (R.toList ++ D)
    else []

/-- `A` and `B` are equal as multisets of codes `< 81`. -/
def sameCodes (A B : List Nat) : Bool :=
  A.all (fun c => decide (c < 81)) && B.all (fun c => decide (c < 81)) &&
    (List.range 81).all fun c => A.count c == B.count c

/-- Untrusted: a presentation `(s, i, D, m)` for `Q`. -/
def presentOf (levels : Array (Array (Array Nat))) (Q : List Nat) :
    Nat × Nat × List Nat × Mat := Id.run do
  let supp := (Q.eraseDups.toArray.qsort (· < ·))
  let dbl := supp.toList.filter fun x => Q.count x ≥ 2
  let (img, m) := canon supp
  let s := img.size
  let lv := levels[s]!
  let i := bsearch lv img
  let R := lv[i]!
  let D := R.toList.filter fun c => dbl.contains (m.app c)
  return (s, i, D, m)

/-- Verified catalogue exclusion of `Q`, given the claimed presentation `(s, i, D, m)`. -/
def lowerCatAt (levels : Array (Array (Array Nat))) (K : Array (Array (List (List Nat))))
    (L : Nat) (Q : List Nat) (s i : Nat) (D : List Nat) (m : Mat) : Bool :=
  match levels[s]? with
  | none => false
  | some lv =>
    match lv[i]?, K[s]? with
    | some R, some Ks =>
      (List.range 81).all (fun v => v == 0 || m.app v != 0) &&
        (subsLen D.length R.toList).contains D &&
        sameCodes ((R.toList ++ D).map m.app) Q &&
        !(Ks[i]?.getD []).contains D &&
        Q.length == L && decide (s ≤ L) && decide (L ≤ 2 * s) && D.length == L - s
    | _, _ => false

/-- Catalogue exclusion of `Q` (presentation found by `presentOf`). -/
def lowerCat (levels : Array (Array (Array Nat))) (K : Array (Array (List (List Nat))))
    (L : Nat) (Q : List Nat) : Bool :=
  let r := presentOf levels Q
  lowerCatAt levels K L Q r.1 r.2.1 r.2.2.1 r.2.2.2

end DCheck
