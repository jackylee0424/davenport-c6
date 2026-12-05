import DavenportC6.CensusSound
import DCheck4.Par

/-!
# The parallel helpers equal their sequential versions

`Task.spawn f = ⟨f ()⟩` and `Task.get ⟨x⟩ = x` hold by definition.
-/

namespace DavenportC6

open DCheck

theorem task_spawn_get {α : Type} (f : Unit → α) (prio : Task.Priority) :
    (Task.spawn f prio).get = f () := rfl

theorem parAll_eq {α : Type} (xs : List α) (f : α → Bool) : parAll xs f = xs.all f := by
  unfold parAll
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.all_cons, ih]; rfl

theorem parMap_eq {α β : Type} (xs : Array α) (f : α → β) : parMap xs f = xs.map f := by
  unfold parMap
  rw [Array.map_map]
  rfl

theorem presentationsOK_of_par {levels : Array (Array (Array ℕ))} {L : ℕ}
    {leaf : List ℕ → Bool} (h : presentationsOKPar levels L leaf = true) :
    presentationsOK levels L leaf = true := by
  rw [presentationsOKPar, parAll_eq, List.all_eq_true] at h
  simp only [presentationsOK, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', Array.all_eq_true']
  intro s hs
  by_cases hc : s ≤ L ∧ L ≤ 2 * s
  · right
    intro R hR
    exact h (s, R) (by
      simp only [repsFor, List.mem_flatMap, List.mem_range]
      exact ⟨s, hs, by rw [if_pos hc]; simp [hR]⟩)
  · left
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases h1 : s ≤ L
    · exact Or.inr (fun h2 => hc ⟨h1, h2⟩)
    · exact Or.inl h1

end DavenportC6
