import DCheck.Census

/-!
# Parallel evaluation helpers

`Task.spawn f` is logically `⟨f ()⟩` and `Task.get ⟨x⟩ = x`, so each helper is equal to its
sequential version by definition (`DavenportC6/ParSound.lean`); only the compiled code runs
the tasks in parallel.
-/

namespace DCheck

/-- `xs.all f`, evaluated in parallel (one task per element). -/
def parAll {α : Type} (xs : List α) (f : α → Bool) : Bool :=
  (xs.map fun x => Task.spawn fun _ => f x).all Task.get

/-- `xs.map f`, evaluated in parallel. -/
def parMap {α β : Type} (xs : Array α) (f : α → β) : Array β :=
  (xs.map fun x => Task.spawn fun _ => f x).map Task.get

/-- The (level, representative) pairs that carry presentations of length `L`. -/
def repsFor (levels : Array (Array (Array Nat))) (L : Nat) : List (Nat × Array Nat) :=
  (List.range levels.size).flatMap fun s =>
    if s ≤ L ∧ L ≤ 2 * s then (levels[s]!.toList.map fun R => (s, R)) else []

/-- One representative's share of `presentationsOK`. -/
def presOK1 (L : Nat) (leaf : List Nat → Bool) (sR : Nat × Array Nat) : Bool :=
  forSub (fun D => add3 (sum3 sR.2.toList) (sum3 D) != 0 || leaf (sR.2.toList ++ D))
    (L - sR.1) sR.2.toList []

/-- `presentationsOK`, in parallel over representatives. -/
def presentationsOKPar (levels : Array (Array (Array Nat))) (L : Nat) (leaf : List Nat → Bool) :
    Bool :=
  parAll (repsFor levels L) (presOK1 L leaf)

end DCheck
