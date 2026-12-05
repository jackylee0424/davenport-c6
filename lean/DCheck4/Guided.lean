import DCheck.Exact
import DCheck4.Fast
import DCheck4.Catalog

/-!
# Polynomial-guided exact label search (trusted part)

Monomials of degree `≤ p` in the indices `< n` are columns `0 … N-1` (block order by the
largest index; the untrusted table `colMon` gives the monomial mask of each column, and is
re-checked wherever it is used).

* `vecOf p n z`: the monomial incidence vector of the mask `z` (XOR of `2^col(S)` over the
  sublists `S` of the indices of `z` with `|S| ≤ p`).
* `elim`: Gaussian elimination over `F₂` of the vectors of the verified zero blocks; every
  stored row is a sum of such vectors.
* `dfsG`: depth-first search over binary labels in `GL_p(F₂)` normal form (a new label is
  in the span of the previous ones or is the next basis vector), with the subset-sum table
  of `dfs`, and pruning: once all monomials of a stored row only involve labelled indices,
  the row's value (XOR of the Möbius coefficients of its monomials, computed from the
  labels) must be `0`.

Soundness: `DavenportC6/GuidedSound.lean`.
-/

namespace DCheck

/-- Sublists with at most `k` elements (order kept). -/
def subsUpTo : Nat → List Nat → List (List Nat)
  | _, [] => [[]]
  | 0, _ :: _ => [[]]
  | k + 1, a :: l => (subsUpTo k l).map (a :: ·) ++ subsUpTo (k + 1) l

/-- Indices `< n` of the bits of `z`, ascending. -/
def bitsBelow (n z : Nat) : List Nat := (List.range n).filter (fun i => z.testBit i)

def maskOfList : List Nat → Nat
  | [] => 0
  | i :: l => maskOfList l ||| 2 ^ i

/-- Column of an ascending index list (block order, as in `findW3`). -/
def colOf (p : Nat) : List Nat → Nat
  | [] => 0
  | [d] => blockOff p d
  | [i, d] => blockOff p d + 1 + i
  | [i, j, d] => blockOff p d + 1 + d + j * (j - 1) / 2 + i
  | [i, j, k, d] => blockOff p d + 1 + d + d * (d - 1) / 2 + k * (k - 1) * (k - 2) / 6 +
      j * (j - 1) / 2 + i
  | _ => 0

/-- Untrusted: the monomial mask of every column. -/
def buildColMon (p n : Nat) : Array Nat := Id.run do
  let mut a : Array Nat := Array.replicate (blockOff p n) 0
  for S in subsUpTo p (List.range n) do
    a := a.setIfInBounds (colOf p S) (maskOfList S)
  return a

/-- Monomial incidence vector (specification). -/
def vecOf (p n z : Nat) : Nat :=
  (subsUpTo p (bitsBelow n z)).foldl (fun acc S => acc ^^^ (1 <<< colOf p S)) 0

/-- Little-endian 32-bit words to a number. -/
def wordsToNat (ws : List Nat) : Nat := ws.foldr (fun w acc => (acc <<< 32) ||| w) 0

/-- Toggle bit `c` in a word array. -/
@[inline] def flipW (ws : Array Nat) (c : Nat) : Array Nat :=
  ws.modify (c / 32) (· ^^^ (1 <<< (c % 32)))

/-- Flip the columns of all sublists `pre.reverse ++ S`, `S` a sublist of `l` with at most
`k` elements, without building the sublists. -/
def flipSubs (p : Nat) : Nat → List Nat → List Nat → Array Nat → Array Nat
  | _, [], pre, ws => flipW ws (colOf p pre.reverse)
  | 0, _ :: _, pre, ws => flipW ws (colOf p pre.reverse)
  | k + 1, a :: l, pre, ws => flipSubs p (k + 1) l pre (flipSubs p k l (a :: pre) ws)

/-- Monomial incidence vector, computed on 32-bit words (equal to `vecOf`, see
`vecOfW_eq`). -/
def vecOfW (p n N z : Nat) : Nat :=
  wordsToNat (flipSubs p p (bitsBelow n z) [] (Array.replicate (N / 32 + 1) 0)).toList

/-- The column table agrees on every monomial of degree `≤ p` in the indices `< n`, and the
columns `< blockOff p k` only use indices `< k` (checked once). -/
def colTableOK (p n : Nat) (colMon : Array Nat) : Bool :=
  (subsUpTo p (List.range n)).all (fun S =>
    decide (colOf p S < blockOff p n) && colMon[colOf p S]? == some (maskOfList S)) &&
  (List.range (n + 1)).all fun k =>
    (List.range (blockOff p k)).all fun c => decide (colMon.getD c 0 < 2 ^ k)

/-- Reduce a row against the pivot table. -/
def reduceRow (piv : Array Nat) : Nat → Nat → Nat
  | 0, r => r
  | f + 1, r =>
    if r = 0 then 0 else
      let q := piv.getD r.log2 0
      if q = 0 then r else reduceRow piv f (r ^^^ q)

def insertRow (fuel : Nat) (piv : Array Nat) (r : Nat) : Array Nat :=
  let r' := reduceRow piv fuel r
  if r' = 0 then piv else piv.setIfInBounds r'.log2 r'

/-- A usable row: a verified zero block of the deletion (`z < 2^n`) with a consistent
column table. -/
def rowUsable (n : Nat) (P : List Nat) (z : Nat) : Bool :=
  decide (z < 2 ^ n) && blockOK P z

/-- Elimination of the vectors of the usable masks (stops once the constant row `1` is a
pivot: the candidate is then already excluded at the root). -/
def elim (p n N : Nat) (P : List Nat) (zs : List Nat) : Array Nat :=
  zs.foldl (fun piv z =>
    if piv.getD 0 0 = 1 then piv
    else if rowUsable n P z then insertRow (N + 1) piv (vecOfW p n N z) else piv)
    (Array.replicate N 0)

/-- Clear the pivot bits of `row` below `hi` (highest first). -/
def redBelow (piv : Array Nat) : Nat → Nat → Nat → Nat
  | 0, _, row => row
  | f + 1, hi, row =>
    let low := row % 2 ^ hi
    if low = 0 then row else
      let c := low.log2
      let q := piv.getD c 0
      redBelow piv f c (if q = 0 then row else row ^^^ q)

/-- Back-substitution (reduced echelon form); stored rows stay sums of vectors. -/
def backSub (N : Nat) (piv : Array Nat) : Array Nat :=
  (List.range N).foldl (fun piv c =>
    let r := piv.getD c 0
    if r = 0 then piv else piv.setIfInBounds c (redBelow piv (c + 1) c r)) piv

/-- Set bits of `row` (descending), by repeatedly removing the top bit. -/
def bitsOf : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, row => if row = 0 then [] else row.log2 :: bitsOf f (row ^^^ 2 ^ row.log2)

/-- XOR of the labels (codes) of a list of indices. -/
def xorLabs (labs : Array Nat) (V : List Nat) : Nat := V.foldl (fun a i => a ^^^ labs.getD i 0) 0

/-- Möbius coefficient of the monomial with index list `U`, from the labels. -/
def coefU (labs : Array Nat) (U : List Nat) : Nat :=
  ((subsUpTo U.length U).countP fun V => xorLabs labs V == 0) % 2

/-- Coefficient of column `c` (monomial `colMon[c]`). -/
def coefCol (n : Nat) (colMon : Array Nat) (labs : Array Nat) (c : Nat) : Nat :=
  coefU labs (bitsBelow n (colMon.getD c 0))

/-- The row only involves columns `< thr` whose monomials only use indices `< k`. -/
def rowReady (N thr : Nat) (colMon : Array Nat) (k row : Nat) : Bool :=
  decide (row < 2 ^ thr) && (bitsOf (N + 1) row).all fun c => decide (colMon.getD c 0 < 2 ^ k)

/-- Value of a ready row from the cached coefficients. -/
def rowValC (N : Nat) (coefs : Array Nat) (row : Nat) : Nat :=
  ((bitsOf (N + 1) row).map fun c => coefs.getD c 0).sum % 2

/-- Fill the coefficients of the columns `lo ≤ c < hi`. -/
def fillCoefs (n : Nat) (colMon : Array Nat) (labs : Array Nat) (lo hi : Nat)
    (coefs : Array Nat) : Array Nat :=
  (List.range (hi - lo)).foldl (fun co i => co.setIfInBounds (lo + i) (coefCol n colMon labs (lo + i)))
    coefs

/-- Guided, symmetry-broken label search; `k` labels placed, `coefs` valid below
`blockOff p k`. `groups[k]`: rows to test at depth `k`. `true` iff some labelling survives. -/
def dfsG (p n N : Nat) (colMon : Array Nat) (groups : Array (List Nat)) :
    List Nat → Nat → Array Bool → Nat → Array Nat → Array Nat → Bool
  | ts, k, S, r, labs, coefs =>
    (groups.getD k []).all (fun row =>
      !rowReady N (blockOff p k) colMon k row || rowValC N coefs row == 0) &&
    match ts with
    | [] => true
    | t :: ts' => (List.range (2 ^ p)).any fun b =>
        decide (b ≤ 2 ^ r) && !S[negH (t + 81 * b)]! &&
          (let labs' := labs.push b
           dfsG p n N colMon groups ts' (k + 1)
            (Array.ofFn (n := 81 * 2 ^ p) fun c => S[c.val]! || S[addH c.val (negH (t + 81 * b))]!)
            (if b = 2 ^ r then r + 1 else r) labs'
            (fillCoefs n colMon labs' (blockOff p k) (blockOff p (k + 1)) coefs))

/-- Untrusted: depth at which a row becomes ready (from its top column). -/
def rowDepth (colMon : Array Nat) (row : Nat) : Nat :=
  let m := colMon.getD row.log2 0
  if m = 0 then 0 else m.log2 + 1

/-- Rows grouped by depth (each group is a filter of the pivot table). -/
def groupRows (n N : Nat) (colMon : Array Nat) (piv : Array Nat) : Array (List Nat) :=
  (Array.range (n + 1)).map fun k =>
    piv.toList.filter fun row => decide (row ≠ 0) && rowDepth colMon row == k

/-- Untrusted: a spanning subset of the zero masks of the deletion (the masks that create a
pivot in a word-level elimination with block-ordered columns, in value order). Stops at a
constant row. -/
def selectMasks (p : Nat) (P : List Nat) : List Nat := Id.run do
  let n := P.length - 1
  let N := blockOff p n
  let W := N / 32 + 1
  let rows := (zeroMasksF P).qsort (· < ·)
  let mut pivHas : Array Bool := Array.replicate N false
  let mut pivTop : Array Nat := Array.replicate N 0
  let mut pivRow : Array Nat := Array.replicate (N * W) 0
  let mut out : Array Nat := #[]
  for z in rows do
    let mut row : Array Nat := Array.replicate W 0
    let ws := flipSubs p p (bitsBelow n z) [] (Array.replicate W 0)
    row := ws
    let mut top := W - 1
    let mut done := false
    let mut fuel := N + 1
    while fuel > 0 && !done do
      fuel := fuel - 1
      while top > 0 && row[top]! == 0 do top := top - 1
      let x := row[top]!
      if x == 0 then
        done := true
      else
        let hc := top * 32 + x.log2
        if pivHas[hc]! then
          for k in [0:pivTop[hc]! + 1] do
            row := row.set! k (row[k]! ^^^ pivRow[hc * W + k]!)
        else
          pivHas := pivHas.set! hc true
          pivTop := pivTop.set! hc top
          for k in [0:top + 1] do
            pivRow := pivRow.set! (hc * W + k) row[k]!
          out := out.push z
          done := true
          if hc == 0 then return out.toList
  return out.toList

/-- Guided exact exclusion of `P` (deletion of the last term), using the masks `zs` (any list:
unusable masks are skipped by the trusted elimination). -/
def guidedExclZ (p : Nat) (colMon : Array Nat) (P : List Nat) (zs : List Nat) : Bool :=
  let n := P.length - 1
  let N := blockOff p n
  let piv := backSub N (elim p n N P zs)
  P.all (fun c => decide (c < 81)) && decide (colMon.size = N) && colTableOK p n colMon &&
    !dfsG p n N colMon (groupRows n N colMon piv) P.dropLast 0 (initS (81 * 2 ^ p)) 0 #[]
      (fillCoefs n colMon #[] 0 (blockOff p 0) (Array.replicate N 0))

/-- Guided exact exclusion with the untrusted spanning subset of masks. -/
def guidedExcl (p : Nat) (colMon : Array Nat) (P : List Nat) : Bool :=
  guidedExclZ p colMon P (selectMasks p P)

/-- Untrusted: greedy term order (each next term closes as many ternary zero selections
with the earlier terms as possible), as in the referee's search. -/
def greedyOrder (P : List Nat) : List Nat := Id.run do
  let mut cnt : Array Nat := (Array.replicate 81 0).set! 0 1
  let mut rest := P.toArray
  let mut out : Array Nat := #[]
  for _ in [0:P.length] do
    if rest.size > 0 then
      let mut bi := 0
      let mut bv := 0
      for i in [0:rest.size] do
        let v := cnt[tneg rest[i]!]!
        if v > bv then
          bv := v
          bi := i
      let t := rest[bi]!
      out := out.push t
      rest := rest.eraseIdx! bi
      let mut c2 := cnt
      for u in [0:81] do
        c2 := c2.set! u (cnt[u]! + cnt[tadd u (tneg t)]!)
      cnt := c2
  return out.toList

/-- Guided exclusion after an untrusted reordering of the terms (checked to be the same
multiset of codes). -/
def guidedExclG (p : Nat) (colMon : Array Nat) (P : List Nat) : Bool :=
  let Q := greedyOrder P
  sameCodes Q P && guidedExcl p colMon Q

end DCheck
