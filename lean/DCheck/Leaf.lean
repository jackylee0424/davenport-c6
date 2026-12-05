import DCheck.Census

/-!
# Exclusion tests for one presentation

A presentation is a list `P` of point codes (the ternary parts of a candidate atom). Index
subsets are bit masks `z`; `subL P z` / `subLc P z` are the selected / unselected terms.

Trusted tests (proved sound in `DavenportC6/LeafSound.lean`):
* `blockOK P z`: `z` selects a proper nonempty block with ternary sum zero;
* `exclBound d P zs`: some block of `zs` leaves more than `d + 1` terms (impossible when
  `D(H(p-1)) ≤ d + 1`, by contraction);
* `exclLower lower P zs`: some block of `zs` leaves a remainder that `lower` excludes at
  level `p - 1`;
* `parityOK p P W`: `W` is an odd family of zero blocks in which every set of at most `p`
  indices lies in an even number of blocks (no degree-`p` polynomial, hence no labels).

Untrusted producers: `blocks4`, `zeroMasks`, `findW` (Gaussian elimination over `F₂`).
-/

namespace DCheck

/-- Terms selected by the mask `z` (bit `i` selects term `i`). -/
def subL {α : Type} : List α → Nat → List α
  | [], _ => []
  | a :: l, z => if z % 2 = 1 then a :: subL l (z / 2) else subL l (z / 2)

/-- Terms not selected by the mask `z`. -/
def subLc {α : Type} : List α → Nat → List α
  | [], _ => []
  | a :: l, z => if z % 2 = 1 then subLc l (z / 2) else a :: subLc l (z / 2)

/-- `z` selects a proper nonempty block with ternary sum zero. -/
def blockOK (P : List Nat) (z : Nat) : Bool :=
  let A := subL P z
  !A.isEmpty && decide (A.length < P.length) && sum3 A == 0

/-- Some block leaves more than `d + 1` terms. -/
def exclBound (d : Nat) (P : List Nat) (zs : List Nat) : Bool :=
  zs.any fun z => blockOK P z && decide (d + 1 < (subLc P z).length)

/-- Some block leaves a remainder excluded by `lower`. -/
def exclLower (lower : List Nat → Bool) (P : List Nat) (zs : List Nat) : Bool :=
  zs.any fun z => blockOK P z && lower (subLc P z)

/-- `f t` for every list `t ++ acc` with `t` of length `k`, entries `< n`. -/
def tuplesAll (n : Nat) (f : List Nat → Bool) : Nat → List Nat → Bool
  | 0, acc => f acc
  | k + 1, acc => (List.range n).all fun i => tuplesAll n f k (i :: acc)

/-- Degree-`p` parity certificate. -/
def parityOK (p : Nat) (P : List Nat) (W : List Nat) : Bool :=
  W.length % 2 == 1 && W.all (blockOK P) &&
    tuplesAll P.length (fun t => W.countP (fun z => t.all (fun i => z.testBit i)) % 2 == 0) p []

/-! ### Untrusted producers -/

/-- Masks of the 4-term zero blocks. -/
def blocks4 (P : List Nat) : List Nat := Id.run do
  let a := P.toArray
  let n := a.size
  let mut out : List Nat := []
  for i in [0:n] do
    for j in [i+1:n] do
      let sij := tadd a[i]! a[j]!
      for k in [j+1:n] do
        let sijk := tadd sij a[k]!
        let need := tneg sijk
        for l in [k+1:n] do
          if a[l]! == need then
            out := (2 ^ i + 2 ^ j + 2 ^ k + 2 ^ l) :: out
  return out

/-- Masks of all proper nonempty zero blocks (subset-sum table). -/
def zeroMasks (P : List Nat) : List Nat := Id.run do
  let a := P.toArray
  let n := a.size
  let full := 2 ^ n - 1
  let mut sums : Array Nat := Array.replicate (2 ^ n) 0
  let mut out : List Nat := []
  for z in [1:2 ^ n] do
    let low := z &&& (z - 1)
    let i := (z ^^^ low).log2
    let s := tadd sums[low]! a[i]!
    sums := sums.set! z s
    if s == 0 && z != full then out := z :: out
  return out

/-- Monomials of degree `≤ p` on `n` indices, as masks (constant `0` first). -/
def monomials (n p : Nat) : Array Nat := Id.run do
  let mut out : Array Nat := #[0]
  if p ≥ 1 then
    for i in [0:n] do out := out.push (2 ^ i)
  if p ≥ 2 then
    for i in [0:n] do
      for j in [i+1:n] do out := out.push (2 ^ i + 2 ^ j)
  if p ≥ 3 then
    for i in [0:n] do
      for j in [i+1:n] do
        for k in [j+1:n] do out := out.push (2 ^ i + 2 ^ j + 2 ^ k)
  if p ≥ 4 then
    for i in [0:n] do
      for j in [i+1:n] do
        for k in [j+1:n] do
          for l in [k+1:n] do out := out.push (2 ^ i + 2 ^ j + 2 ^ k + 2 ^ l)
  return out

/-- Gaussian elimination over `F₂`: rows are the monomial-incidence vectors of the masks
(bit `0` is the constant monomial). Returns a family of masks whose rows sum to the constant
vector, if one exists (then it is a parity certificate); otherwise `[]`. -/
def findW (p : Nat) (n : Nat) (masks : List Nat) : List Nat := Id.run do
  let mons := monomials n p
  let rows := masks.toArray
  let mut pivRow : Array Nat := Array.replicate mons.size 0
  let mut pivCmb : Array Nat := Array.replicate mons.size 0
  let mut pivHas : Array Bool := Array.replicate mons.size false
  for ri in [0:rows.size] do
    let z := rows[ri]!
    let mut r : Nat := 0
    for k in [0:mons.size] do
      let m := mons[k]!
      if z &&& m == m then r := r ||| (2 ^ k)
    let mut c : Nat := 2 ^ ri
    let mut done := false
    for _ in [0:mons.size + 1] do
      if !done then
        if r == 0 then done := true
        else
          let hb := r.log2
          if pivHas[hb]! then
            r := r ^^^ pivRow[hb]!
            c := c ^^^ pivCmb[hb]!
          else
            pivHas := pivHas.set! hb true
            pivRow := pivRow.set! hb r
            pivCmb := pivCmb.set! hb c
            done := true
    if pivHas[0]! then
      let cmb := pivCmb[0]!
      let mut out : List Nat := []
      for i in [0:ri + 1] do
        if cmb.testBit i then out := rows[i]! :: out
      return out
  return []

/-- Degree-`p` parity exclusion with an untrusted certificate search over `masks`. -/
def parityExcl (p : Nat) (P : List Nat) (masks : List Nat) : Bool :=
  parityOK p P (findW p P.length masks)

end DCheck
