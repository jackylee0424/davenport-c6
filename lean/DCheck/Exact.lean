import DCheck.F3

/-!
# Exact label search (trusted; soundness in `DavenportC6/ExactSound.lean`)

An element `(b, t)` of `H(p) = F₂ᵖ ⊕ F₃⁴` has code `t + 81 * b` (`t < 81`, `b < 2ᵖ`, the bits
of `b` are the binary coordinates). `dfs` assigns binary labels to the terms one by one and
keeps the table `S` of all subset sums of the labelled prefix; a label `x` is allowed iff
`-x ∉ S` (the prefix stays zero-sum-free). `exactExcl p P` is `true` iff no labelling of `P`
minus its last term is zero-sum-free, so `P` carries no atom of `H(p)`.
-/

namespace DCheck

@[inline] def addH (c d : Nat) : Nat := add3 (c % 81) (d % 81) + 81 * ((c / 81) ^^^ (d / 81))
@[inline] def negH (c : Nat) : Nat := neg3 (c % 81) + 81 * (c / 81)

/-- `true` iff some labelling of the remaining terms keeps the sequence zero-sum-free. -/
def dfs (p N : Nat) : List Nat → Array Bool → Bool
  | [], _ => true
  | t :: ts, S => (List.range (2 ^ p)).any fun b =>
      !S[negH (t + 81 * b)]! &&
        dfs p N ts (Array.ofFn (n := N) fun c => S[c.val]! || S[addH c.val (negH (t + 81 * b))]!)

def initS (N : Nat) : Array Bool := Array.ofFn (n := N) fun c => c.val == 0

/-- Exhaustive exclusion: no zero-sum-free labelling of the deletion of the last term. -/
def exactExcl (p : Nat) (P : List Nat) : Bool :=
  P.all (fun c => decide (c < 81)) && !dfs p (81 * 2 ^ p) P.dropLast (initS (81 * 2 ^ p))

end DCheck
