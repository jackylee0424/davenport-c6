import DavenportC6.LeafSound
import DCheck4.Fast

/-!
# Soundness of `parityOK2` (incidence tested on nondecreasing tuples only)

Every nonempty index list `t` of length `≤ p` has a nondecreasing list `t'` of length `p`
with the same elements: sort `t` and repeat its least element in front.
-/

namespace DavenportC6

open DCheck

theorem sortedND_of_pairwise : ∀ t : List ℕ, t.Pairwise (· ≤ ·) → sortedND t = true
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: l, h => by
    simp only [sortedND, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨List.rel_of_pairwise_cons h (List.mem_cons_self), sortedND_of_pairwise _ h.of_cons⟩

/-- A nondecreasing padding of a nonempty list to length `p`, with the same elements. -/
theorem exists_sorted_pad (t : List ℕ) (ht : t ≠ []) (p : ℕ) (hp : t.length ≤ p) :
    ∃ t' : List ℕ, t'.length = p ∧ t'.Pairwise (· ≤ ·) ∧ ∀ x, x ∈ t' ↔ x ∈ t := by
  set s := t.mergeSort (fun a b => decide (a ≤ b)) with hs
  have hperm : s.Perm t := List.mergeSort_perm t _
  have hsort : s.Pairwise (fun a b => decide (a ≤ b) = true) :=
    List.sorted_mergeSort (fun a b c hab hbc => by simp_all; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) t
  have hsort' : s.Pairwise (· ≤ ·) := hsort.imp (fun h => by simpa using h)
  have hsne : s ≠ [] := fun e => ht (List.Perm.eq_nil (e ▸ hperm.symm))
  obtain ⟨h, s', hs'⟩ := List.exists_cons_of_ne_nil hsne
  refine ⟨List.replicate (p - t.length) h ++ s, ?_, ?_, ?_⟩
  · simp [hperm.length_eq]; omega
  · rw [List.pairwise_append]
    refine ⟨List.pairwise_replicate.2 (Or.inr le_rfl), hsort', ?_⟩
    intro a ha b hb
    rw [List.eq_of_mem_replicate ha]
    rw [hs'] at hb hsort'
    rcases List.mem_cons.1 hb with rfl | hb
    · exact le_rfl
    · exact List.rel_of_pairwise_cons hsort' hb
  · intro x
    rw [List.mem_append, ← hperm.mem_iff]
    constructor
    · rintro (hx | hx)
      · rw [List.eq_of_mem_replicate hx, hs']; exact List.mem_cons_self
      · exact hx
    · intro hx; exact Or.inr hx

theorem parityOK2_sound {p : ℕ} {P W : List ℕ} (h : parityOK2 p P W = true) :
    ¬ AtomT p (mdec P) := by
  intro ha
  simp only [parityOK2, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨hodd, hblk⟩, htup⟩ := h
  obtain ⟨bl, hbl, hlab⟩ := AtomT.labels (P := P.map dec) ha
  rw [List.length_map] at hbl
  have hW : ∀ z ∈ W, (subL bl z).sum ≠ 0 := by
    intro z hz
    obtain ⟨-, -, -, hs, -, hne, hlt⟩ := blockOK_spec (hblk z hz)
    refine hlab z ?_ ?_ ?_
    · rw [subL_map]; simpa using hne
    · rw [subL_map, List.length_map, List.length_map]; exact hlt
    · rw [subL_map]; exact hs
  have hinc : ∀ t : List ℕ, t ≠ [] → t.length ≤ p → (∀ i ∈ t, i < bl.length) →
      Even (W.countP (fun z => t.all (fun i => z.testBit i))) := by
    intro t ht hl hi
    obtain ⟨t', hlen, hpw, hmem⟩ := exists_sorted_pad t ht p hl
    have := tuplesAll_sound _ _ p [] htup t' hlen
      (by intro i hi'; rw [← hbl]; exact hi i ((hmem i).1 hi'))
    rw [List.append_nil, sortedND_of_pairwise t' hpw] at this
    have hall : ∀ z : ℕ, t'.all (fun i => z.testBit i) = t.all (fun i => z.testBit i) := by
      intro z
      apply Bool.eq_iff_iff.2
      simp only [List.all_eq_true]
      exact ⟨fun H x hx => H x ((hmem x).2 hx), fun H x hx => H x ((hmem x).1 hx)⟩
    simp only [hall] at this
    exact Nat.even_iff.2 (by simpa using this)
  have := parity_main bl W hW hinc
  rw [Nat.even_iff] at this
  omega

theorem parityFast_sound {p : ℕ} {P : List ℕ} (h : parityFast p P = true) :
    ¬ AtomT p (mdec P) := parityOK2_sound h

end DavenportC6
