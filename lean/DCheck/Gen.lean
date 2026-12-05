import DCheck.F3
import Std.Data.HashSet

/-!
# Untrusted helpers: canonical forms of pointed caps, census generation

Nothing in this file needs to be correct for soundness. The verifier (`DCheck/Census.lean`)
re-checks every output: each claimed equivalence comes with a matrix that is checked to be
invertible and to map the image onto the original set, and every lookup is re-checked by
equality. A wrong canonical form can only make the verifier fail (or the census larger).

The canonical form follows the referee's `census.cpp`: the minimum image of the set under
`b_i ↦ e_i` over an invariant-pruned family of ordered bases `(b_i)` drawn from the set.
-/

namespace DCheck

/-- Addition table (fast path for untrusted code only). -/
def addTab : Array Nat := Id.run do
  let mut t : Array Nat := Array.mkEmpty 6561
  for a in [0:81] do
    for b in [0:81] do
      t := t.push (add3 a b)
  return t

@[inline] def tadd (a b : Nat) : Nat := addTab[a * 81 + b]!
@[inline] def tneg (a : Nat) : Nat := tadd a a
@[inline] def tsub (a b : Nat) : Nat := tadd a (tneg b)

def spanAdd (span : Array Bool) (b : Nat) : Array Bool := Id.run do
  let mut ns := span
  for y in [0:81] do
    if span[y]! then
      let y1 := tadd y b
      ns := ns.set! y1 true
      ns := ns.set! (tadd y1 b) true
  return ns

structure Best where
  ok : Bool := false
  hi : UInt64 := 0
  lo : UInt64 := 0
  basis : Array Nat := #[]

@[inline] def codeK (inS : Array Bool) (x b : Nat) : Nat :=
  (if inS[tadd x b]! then 1 else 0) + (if inS[tsub x b]! then 2 else 0) +
    (if inS[tsub b x]! then 4 else 0)

def evalBasis (pts : Array Nat) (chosen : Array Nat) (best : Best) : Best := Id.run do
  let k := chosen.size
  let mut vals : Array Nat := #[0]
  let mut coef : Array Nat := #[0]
  let mut pw := 1
  for i in [0:k] do
    let b := chosen[i]!
    let n := vals.size
    let mut nv := vals
    let mut nc := coef
    for j in [0:n] do
      nv := nv.push (tadd vals[j]! b)
      nc := nc.push (coef[j]! + pw)
    for j in [0:n] do
      nv := nv.push (tadd (tadd vals[j]! b) b)
      nc := nc.push (coef[j]! + 2 * pw)
    vals := nv
    coef := nc
    pw := 3 * pw
  let mut pos : Array Nat := Array.replicate 81 0
  for j in [0:vals.size] do
    pos := pos.set! vals[j]! coef[j]!
  let mut hi : UInt64 := 0
  let mut lo : UInt64 := 0
  for x in pts do
    let q := pos[x]!
    if q < 64 then lo := lo ||| ((1 : UInt64) <<< q.toUInt64)
    else hi := hi ||| ((1 : UInt64) <<< (q - 64).toUInt64)
  if !best.ok || hi < best.hi || (hi == best.hi && lo < best.lo) then
    return { ok := true, hi := hi, lo := lo, basis := chosen }
  else
    return best

def searchB (pts : Array Nat) (inS : Array Bool) (inv : Array Nat) (r : Nat) :
    Nat → Nat → Array Bool → Array Nat → Best → Best
  | 0, _, _, _, best => best
  | fuel + 1, k, span, chosen, best =>
    if k == r then evalBasis pts chosen best
    else Id.run do
      let mut bestkey : Nat := 0
      let mut first := true
      let mut cand : Array Nat := #[]
      for x in pts do
        if !span[x]! then
          let mut key := inv[x]! * 4096
          for j in [0:k] do
            key := key + (codeK inS x chosen[j]!) * (8 ^ j)
          if first || key < bestkey then
            bestkey := key
            first := false
            cand := #[x]
          else if key == bestkey then
            cand := cand.push x
      let mut b := best
      for c in cand do
        b := searchB pts inS inv r fuel (k + 1) (spanAdd span c) (chosen.push c) b
      return b

def maskToList (hi lo : UInt64) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  for q in [0:64] do
    if (lo >>> q.toUInt64) &&& 1 == 1 then out := out.push q
  for q in [0:17] do
    if (hi >>> q.toUInt64) &&& 1 == 1 then out := out.push (q + 64)
  return out

/-- Canonical image (sorted codes) and a matrix `m` with `m.app c ∈ pts` for every image
code `c` (columns: the chosen basis, completed by standard vectors). -/
def canon (pts : Array Nat) : Array Nat × Mat := Id.run do
  let s := pts.size
  let mut inS : Array Bool := Array.replicate 81 false
  for x in pts do
    inS := inS.set! x true
  let mut span : Array Bool := (Array.replicate 81 false).set! 0 true
  let mut r := 0
  for x in pts do
    if !span[x]! then
      span := spanAdd span x
      r := r + 1
  let mut inv : Array Nat := Array.replicate 81 0
  for a in [0:s] do
    let x := pts[a]!
    let mut c1 := 0
    let mut c2 := 0
    let mut c3 := 0
    for b in [0:s] do
      if b != a then
        let y := pts[b]!
        if inS[tadd x y]! then c1 := c1 + 1
        if inS[tsub x y]! then c2 := c2 + 1
    for b in [0:s] do
      if b != a then
        for c in [b+1:s] do
          if c != a then
            let w := tneg (tadd (tadd x pts[b]!) pts[c]!)
            if inS[w]! && w != x && w != pts[b]! && w != pts[c]! then c3 := c3 + 1
    inv := inv.set! x (c1 + 64 * c2 + 4096 * c3)
  let sp0 : Array Bool := (Array.replicate 81 false).set! 0 true
  let best := searchB pts inS inv r 5 0 sp0 #[] {}
  -- complete the basis
  let mut basis := best.basis
  let mut sp := sp0
  for b in basis do
    sp := spanAdd sp b
  for e in [1, 3, 9, 27] do
    if !sp[e]! then
      basis := basis.push e
      sp := spanAdd sp e
  let m : Mat := ⟨basis[0]!, basis[1]!, basis[2]!, basis[3]!⟩
  return (maskToList best.hi best.lo, m)

/-- Points `y` that cannot extend the pointed cap `R`: `0`, members, negatives of members,
and `-(a+b)` for distinct members. -/
def badSet (R : Array Nat) : Array Bool := Id.run do
  let mut bad : Array Bool := (Array.replicate 81 false).set! 0 true
  for a in R do
    bad := bad.set! a true
    bad := bad.set! (tneg a) true
  for i in [0:R.size] do
    for j in [i+1:R.size] do
      bad := bad.set! (tneg (tadd R[i]! R[j]!)) true
  return bad

def lexLt (a b : Array Nat) : Bool := Id.run do
  if a.size != b.size then return a.size < b.size
  for i in [0:a.size] do
    if a[i]! != b[i]! then return a[i]! < b[i]!
  return false

/-- Next census level: canonical forms of all one-point extensions, sorted. -/
def extendLevel (level : Array (Array Nat)) : Array (Array Nat) := Id.run do
  let mut set : Std.HashSet (Array Nat) := {}
  for R in level do
    let bad := badSet R
    for y in [1:81] do
      if !bad[y]! then
        set := set.insert (canon (R.push y)).1
  return set.toArray.qsort lexLt

/-- All census levels `0..n`. -/
def genLevels (n : Nat) : Array (Array (Array Nat)) := Id.run do
  let mut levels : Array (Array (Array Nat)) := #[#[#[]]]
  for _ in [0:n] do
    levels := levels.push (extendLevel levels.back!)
  return levels

/-- Binary search in a `lexLt`-sorted array; returns a candidate index. -/
def bsearch (arr : Array (Array Nat)) (x : Array Nat) : Nat := Id.run do
  let mut lo := 0
  let mut hi := arr.size
  for _ in [0:64] do
    if lo < hi then
      let mid := (lo + hi) / 2
      if lexLt arr[mid]! x then lo := mid + 1 else hi := mid
  return lo

end DCheck
