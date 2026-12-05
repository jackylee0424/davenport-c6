import DCheck.Leaf

/-!
# Faster parity certificates (M4)

* `parityOK2`: trusted. The same certificate condition as `parityOK`, but the incidence is
  tested only on nondecreasing index tuples (every index set of size `≤ p` is the set of
  such a tuple), about `p!` times fewer tuples.
* `zeroMasksF`, `findW2`: untrusted. Zero masks of the deletion by meet-in-the-middle;
  Gaussian elimination over `F₂` on machine words with row-combination tracking and early
  exit.
-/

namespace DCheck

/-- Nondecreasing list. -/
def sortedND : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: l => decide (a ≤ b) && sortedND (b :: l)

/-- Degree-`p` parity certificate, incidence tested on nondecreasing tuples. -/
def parityOK2 (p : Nat) (P : List Nat) (W : List Nat) : Bool :=
  W.length % 2 == 1 && W.all (blockOK P) &&
    tuplesAll P.length (fun t => !sortedND t ||
      W.countP (fun z => t.all (fun i => z.testBit i)) % 2 == 0) p []

/-! ### Untrusted producers -/

/-- Nonempty zero masks of the first `n - 1` terms (the deletion of the last term). -/
def zeroMasksF (P : List Nat) : Array Nat := Id.run do
  let a := P.toArray
  let n := a.size - 1
  let h := n / 2
  -- subset sums of the low half and of the high half
  let mut lo : Array Nat := Array.replicate (2 ^ h) 0
  for z in [1:2 ^ h] do
    let low := z &&& (z - 1)
    let i := (z ^^^ low).log2
    lo := lo.set! z (tadd lo[low]! a[i]!)
  let m := n - h
  let mut hi : Array Nat := Array.replicate (2 ^ m) 0
  for z in [1:2 ^ m] do
    let low := z &&& (z - 1)
    let i := (z ^^^ low).log2
    hi := hi.set! z (tadd hi[low]! a[h + i]!)
  -- bucket the high half by sum
  let mut bucket : Array (Array Nat) := Array.replicate 81 #[]
  for z in [0:2 ^ m] do
    bucket := bucket.modify hi[z]! (·.push z)
  let mut out : Array Nat := #[]
  for x in [0:2 ^ h] do
    for y in bucket[tneg lo[x]!]! do
      let z := x ||| (y <<< h)
      if z != 0 then out := out.push z
  return out

/-- All proper nonempty zero masks of `P` (all `n` indices). -/
def zeroMasksAll (P : List Nat) : Array Nat :=
  let n := P.length
  let a := zeroMasksF (P ++ [0])   -- deletion of the appended dummy term = all of `P`
  a.filter (· != 2 ^ n - 1)

/-- Popcount of a small mask. -/
def popc (z : Nat) : Nat := Id.run do
  let mut c := 0
  let mut x := z
  for _ in [0:64] do
    if x != 0 then
      x := x &&& (x - 1)
      c := c + 1
  return c

/-- Gaussian elimination over `F₂` for a degree-`p` parity certificate on the masks (indices
`< n`). Columns: monomials of degree `≤ p` (column `0` is the constant). Returns `[]` if
none is found. -/
def findW2 (p n : Nat) (masks : Array Nat) : List Nat := Id.run do
  -- monomial columns
  let mut col1 : Array Nat := Array.replicate n 0
  let mut col2 : Array Nat := Array.replicate (n * n) 0
  let mut col3 : Array Nat := Array.replicate (n * n * n) 0
  let mut col4 : Array Nat := if p ≥ 4 then Array.replicate (n * n * n * n) 0 else #[]
  let mut N := 1
  for i in [0:n] do
    col1 := col1.set! i N; N := N + 1
  if p ≥ 2 then
    for i in [0:n] do
      for j in [i+1:n] do
        col2 := col2.set! (i * n + j) N; N := N + 1
  if p ≥ 3 then
    for i in [0:n] do
      for j in [i+1:n] do
        for k in [j+1:n] do
          col3 := col3.set! ((i * n + j) * n + k) N; N := N + 1
  if p ≥ 4 then
    for i in [0:n] do
      for j in [i+1:n] do
        for k in [j+1:n] do
          for l in [k+1:n] do
            col4 := col4.set! (((i * n + j) * n + k) * n + l) N; N := N + 1
  let W := N / 64 + 1
  -- rows sorted by popcount
  let rows := masks.qsort (fun x y => popc x < popc y)
  let R := rows.size
  let Wc := R / 64 + 1
  let mut pivHas : Array Bool := Array.replicate N false
  let mut pivRow : Array UInt64 := Array.replicate (N * W) 0
  let mut pivCmb : Array UInt64 := Array.replicate (N * Wc) 0
  let mut row : Array UInt64 := Array.replicate W 0
  let mut cmb : Array UInt64 := Array.replicate Wc 0
  for ri in [0:R] do
    let z := rows[ri]!
    -- build the row
    row := Array.replicate W 0
    let mut bits : Array Nat := #[]
    for i in [0:n] do
      if z.testBit i then bits := bits.push i
    let setc := fun (r : Array UInt64) (c : Nat) =>
      r.modify (c / 64) (fun w => w ^^^ ((1 : UInt64) <<< (c % 64).toUInt64))
    row := setc row 0
    let nb := bits.size
    for a in [0:nb] do
      let i := bits[a]!
      row := setc row col1[i]!
      if p ≥ 2 then
        for b in [a+1:nb] do
          let j := bits[b]!
          row := setc row col2[i * n + j]!
          if p ≥ 3 then
            for c in [b+1:nb] do
              let k := bits[c]!
              row := setc row col3[(i * n + j) * n + k]!
              if p ≥ 4 then
                for d in [c+1:nb] do
                  row := setc row col4[((i * n + j) * n + k) * n + bits[d]!]!
    cmb := Array.replicate Wc 0
    cmb := setc cmb ri
    -- reduce
    let mut fuel := N + 1
    let mut done := false
    while fuel > 0 && !done do
      fuel := fuel - 1
      -- highest set column
      let mut hc : Nat := 0
      let mut found := false
      let mut w := W
      while w > 0 && !found do
        w := w - 1
        let x := row[w]!
        if x != 0 then
          found := true
          hc := w * 64 + x.toNat.log2
      if !found then
        done := true
      else if pivHas[hc]! then
        for k in [0:W] do
          row := row.set! k (row[k]! ^^^ pivRow[hc * W + k]!)
        for k in [0:Wc] do
          cmb := cmb.set! k (cmb[k]! ^^^ pivCmb[hc * Wc + k]!)
      else
        pivHas := pivHas.set! hc true
        for k in [0:W] do
          pivRow := pivRow.set! (hc * W + k) row[k]!
        for k in [0:Wc] do
          pivCmb := pivCmb.set! (hc * Wc + k) cmb[k]!
        done := true
        if hc == 0 then
          let mut out : List Nat := []
          for i in [0:ri + 1] do
            if (cmb[i / 64]! >>> (i % 64).toUInt64) &&& 1 == 1 then out := rows[i]! :: out
          return out
  return []

/-- Column of the monomial with sorted indices `i < j < k < l` (missing ones `= none`),
ordered by the largest index (blocks); column `0` is the constant. -/
@[inline] def blockOff (p d : Nat) : Nat :=
  -- number of monomials of degree 1..p with largest index < d, plus the constant
  1 + d + (if p ≥ 2 then d * (d - 1) / 2 else 0) +
    (if p ≥ 3 then d * (d - 1) * (d - 2) / 6 else 0) +
    (if p ≥ 4 then d * (d - 1) * (d - 2) * (d - 3) / 24 else 0)

/-- Gaussian elimination over `F₂` with columns grouped by the largest index and rows sorted
by value (low indices first); 32-bit words in unboxed `Nat`s; partial-word XOR. Returns a
degree-`p` parity certificate (a family of the masks) or `[]`. -/
def findW3 (p n : Nat) (masks : Array Nat) : List Nat := Id.run do
  let N := blockOff p n
  let W := N / 32 + 1
  let rows := masks.qsort (· < ·)
  let R := rows.size
  let Wc := R / 32 + 1
  let mut pivHas : Array Bool := Array.replicate N false
  let mut pivTop : Array Nat := Array.replicate N 0      -- top word of the pivot row
  let mut pivCTop : Array Nat := Array.replicate N 0     -- top word of its combination
  let mut pivRow : Array Nat := Array.replicate (N * W) 0
  let mut pivCmb : Array Nat := Array.replicate (N * Wc) 0
  for ri in [0:R] do
    let z := rows[ri]!
    let mut bits : Array Nat := #[]
    for i in [0:n] do
      if z.testBit i then bits := bits.push i
    let nb := bits.size
    let mut row : Array Nat := Array.replicate W 0
    let flip := fun (r : Array Nat) (c : Nat) => r.modify (c / 32) (· ^^^ (1 <<< (c % 32)))
    row := flip row 0
    for e in [0:nb] do
      let d := bits[e]!
      let off := blockOff p d
      row := flip row off
      if p ≥ 2 then
        for a in [0:e] do
          let i := bits[a]!
          row := flip row (off + 1 + i)
          if p ≥ 3 then
            for b in [a+1:e] do
              let j := bits[b]!
              row := flip row (off + 1 + d + j * (j - 1) / 2 + i)
              if p ≥ 4 then
                for c in [b+1:e] do
                  let k := bits[c]!
                  row := flip row (off + 1 + d + d * (d - 1) / 2 +
                    k * (k - 1) * (k - 2) / 6 + j * (j - 1) / 2 + i)
    let mut cmb : Array Nat := Array.replicate Wc 0
    cmb := flip cmb ri
    let mut top := W - 1
    let mut ctop := ri / 32
    let mut done := false
    let mut fuel := N + 1
    while fuel > 0 && !done do
      fuel := fuel - 1
      -- highest set column
      while top > 0 && row[top]! == 0 do top := top - 1
      let x := row[top]!
      if x == 0 then
        done := true
      else
        let hc := top * 32 + x.log2
        if pivHas[hc]! then
          let pt := pivTop[hc]!
          for k in [0:pt + 1] do
            row := row.set! k (row[k]! ^^^ pivRow[hc * W + k]!)
          let ct := pivCTop[hc]!
          for k in [0:ct + 1] do
            cmb := cmb.set! k (cmb[k]! ^^^ pivCmb[hc * Wc + k]!)
          if ct > ctop then ctop := ct
        else
          pivHas := pivHas.set! hc true
          pivTop := pivTop.set! hc top
          pivCTop := pivCTop.set! hc ctop
          for k in [0:top + 1] do
            pivRow := pivRow.set! (hc * W + k) row[k]!
          for k in [0:ctop + 1] do
            pivCmb := pivCmb.set! (hc * Wc + k) cmb[k]!
          done := true
          if hc == 0 then
            let mut out : List Nat := []
            for i in [0:ri + 1] do
              if (cmb[i / 32]! >>> (i % 32)) &&& 1 == 1 then out := rows[i]! :: out
            return out
  return []

/-- Degree-`p` parity exclusion with the fast producers and the fast trusted check. -/
def parityFast (p : Nat) (P : List Nat) : Bool :=
  parityOK2 p P (findW3 p (P.length - 1) (zeroMasksF P))

end DCheck

namespace DCheck

/-- Degree-`p` parity exclusion using every proper zero block (not only the deletion). -/
def parityFastAll (p : Nat) (P : List Nat) : Bool :=
  parityOK2 p P (findW3 p P.length (zeroMasksAll P))

end DCheck
