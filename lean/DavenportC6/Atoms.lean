import DavenportC6.Statement

/-!
# Zero-sum-free multisets and atoms (Lemma 1)

Sequences are handled as multisets (the order of terms never matters). An *atom* is a
nonempty minimal zero-sum multiset.
-/

namespace DavenportC6

open Multiset

section General

variable {α β : Type*}

/-- Sub-multisets of an image are images of sub-multisets. -/
theorem exists_le_of_le_map (f : α → β) :
    ∀ (M : Multiset α) (N : Multiset β), N ≤ M.map f → ∃ N₀ ≤ M, N₀.map f = N := by
  classical
  intro M
  induction M using Multiset.induction_on with
  | empty =>
    intro N hN
    refine ⟨0, le_refl _, ?_⟩
    simpa using (Multiset.le_zero.1 (by simpa using hN)).symm
  | cons a M ih =>
    intro N hN
    rw [Multiset.map_cons] at hN
    by_cases ha : f a ∈ N
    · have h1 : N.erase (f a) ≤ M.map f := by
        rw [← Multiset.cons_erase ha] at hN
        exact (Multiset.cons_le_cons_iff _).1 hN
      obtain ⟨N₀, hle, heq⟩ := ih _ h1
      refine ⟨a ::ₘ N₀, Multiset.cons_le_cons _ hle, ?_⟩
      rw [Multiset.map_cons, heq, Multiset.cons_erase ha]
    · have h1 : N ≤ M.map f := (Multiset.le_cons_of_notMem ha).1 hN
      obtain ⟨N₀, hle, heq⟩ := ih _ h1
      exact ⟨N₀, hle.trans (Multiset.le_cons_self _ _), heq⟩

theorem map_sub_of_le [DecidableEq α] [DecidableEq β] (f : α → β) {A M : Multiset α}
    (h : A ≤ M) : (M - A).map f = M.map f - A.map f := by
  obtain ⟨C, rfl⟩ := Multiset.le_iff_exists_add.1 h
  simp [Multiset.map_add]

variable [AddCommGroup α] [AddCommGroup β]

/-- No nonempty sub-multiset sums to zero. -/
def ZSF (M : Multiset α) : Prop := ∀ N ≤ M, N ≠ 0 → N.sum ≠ 0

/-- An atom (minimal zero-sum multiset): nonempty, sums to zero, and no nonempty proper
sub-multiset sums to zero. -/
def IsAtom (M : Multiset α) : Prop :=
  M ≠ 0 ∧ M.sum = 0 ∧ ∀ N ≤ M, N ≠ 0 → N ≠ M → N.sum ≠ 0

/-- No atom of length `L`. -/
def NoAtom (α : Type*) [AddCommGroup α] (L : ℕ) : Prop :=
  ∀ M : Multiset α, M.card = L → ¬ IsAtom M

/-- `D(α) ≤ d`: every multiset with more than `d` terms... precisely, every multiset with at
least `d + 1` terms has a nonempty zero-sum sub-multiset, i.e. `D(α) ≤ d + 1`. -/
def ZSFBound (α : Type*) [AddCommGroup α] (d : ℕ) : Prop :=
  ∀ M : Multiset α, d < M.card → ¬ ZSF M

theorem ZSF.mono {M N : Multiset α} (h : ZSF M) (hN : N ≤ M) : ZSF N :=
  fun K hK => h K (hK.trans hN)

/-- Lemma 1, first half: appending `-σ(M)` to a zero-sum-free `M` gives an atom. -/
theorem ZSF.isAtom_cons {M : Multiset α} (h : ZSF M) : IsAtom ((-M.sum) ::ₘ M) := by
  classical
  refine ⟨Multiset.cons_ne_zero, by simp, ?_⟩
  intro N hN hN0 hNM hsum
  by_cases hm : (-M.sum) ∈ N
  · rw [← Multiset.cons_erase hm] at hN hNM hsum
    set N' := N.erase (-M.sum)
    have hle : N' ≤ M := (Multiset.cons_le_cons_iff _).1 hN
    have hne : N' ≠ M := fun e => hNM (by rw [e])
    rw [Multiset.sum_cons] at hsum
    have h3 : N'.sum = M.sum := by
      rw [neg_add_eq_zero] at hsum; exact hsum.symm
    have hs : (M - N').sum = 0 := by
      have h4 := Multiset.sum_add (M - N') N'
      rw [tsub_add_cancel_of_le hle, h3] at h4
      exact (add_eq_right.1 h4.symm)
    refine h _ tsub_le_self ?_ hs
    intro e
    exact hne (le_antisymm hle (tsub_eq_zero_iff_le.1 e))
  · have hle : N ≤ M := (Multiset.le_cons_of_notMem hm).1 hN
    exact h N hle hN0 hsum

/-- Lemma 1, second half: deleting one term of an atom leaves a zero-sum-free multiset. -/
theorem IsAtom.zsf_erase [DecidableEq α] {M : Multiset α} (h : IsAtom M) {x : α}
    (hx : x ∈ M) : ZSF (M.erase x) := by
  intro N hN hN0
  refine h.2.2 N (hN.trans (Multiset.erase_le x M)) hN0 ?_
  intro e
  have h1 := Multiset.card_le_card hN
  rw [e, Multiset.card_erase_of_mem hx] at h1
  have hp : 0 < M.card := Multiset.card_pos_iff_exists_mem.2 ⟨x, hx⟩
  have : M.card.pred < M.card := Nat.pred_lt (by omega)
  omega

/-- Lemma 1: no atom of length `d + 2` gives `D ≤ d + 1`. -/
theorem zsfBound_of_noAtom {d : ℕ} (h : NoAtom α (d + 2)) : ZSFBound α d := by
  intro M hM hz
  obtain ⟨N, hNM⟩ := Multiset.card_pos_iff_exists_mem.1 (show 0 < (Multiset.powersetCard (d + 1) M).card by
    rw [Multiset.card_powersetCard]; exact Nat.choose_pos (by omega))
  rw [Multiset.mem_powersetCard] at hNM
  obtain ⟨hNM, hN⟩ := hNM
  exact h _ (by simp [hN]) (ZSF.isAtom_cons (hz.mono hNM))

/-- Lemma 1, converse: `D ≤ d + 1` excludes atoms of every length `≥ d + 2`. -/
theorem noAtom_of_zsfBound {d L : ℕ} (h : ZSFBound α d) (hL : d + 2 ≤ L) : NoAtom α L := by
  classical
  intro M hM ha
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.1 (show 0 < M.card by omega)
  exact h _ (by rw [Multiset.card_erase_of_mem hx, Nat.pred_eq_sub_one]; omega) (ha.zsf_erase hx)

/-- `ZSF` is invariant under injective additive maps. -/
theorem ZSF.map {f : α →+ β} (hf : Function.Injective f) {M : Multiset α} (h : ZSF M) :
    ZSF (M.map f) := by
  intro N hN hN0 hs
  obtain ⟨N₀, hle, rfl⟩ := exists_le_of_le_map f M N hN
  refine h N₀ hle (by rintro rfl; simp at hN0) ?_
  rw [← map_multiset_sum] at hs
  exact hf (by rw [hs, _root_.map_zero])

/-- An injective additive map transports `D`. -/
theorem ZSFBound.of_injective {f : α →+ β} (hf : Function.Injective f) {d : ℕ}
    (h : ZSFBound β d) : ZSFBound α d := by
  intro M hM hz
  exact h (M.map f) (by simpa using hM) (hz.map hf)

/-- The bridge to the indexed statement. -/
theorem everyZeroSum_of_zsfBound {d : ℕ} (h : ZSFBound α d) : EveryZeroSum α (d + 1) := by
  classical
  intro s
  have hn := h ((Finset.univ : Finset (Fin (d + 1))).val.map s) (by simp)
  simp only [ZSF, not_forall, not_not] at hn
  obtain ⟨N, hN, hN0, hs⟩ := hn
  obtain ⟨N₀, hle, rfl⟩ := exists_le_of_le_map s _ N hN
  refine ⟨⟨N₀, Multiset.nodup_of_le hle Finset.univ.nodup⟩, ?_, ?_⟩
  · have hne : N₀ ≠ 0 := by rintro rfl; simp at hN0
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
    exact ⟨x, hx⟩
  · simpa [Finset.sum_eq_multiset_sum] using hs

/-- `IsAtom` is invariant under injective additive maps. -/
theorem IsAtom.map {f : α →+ β} (hf : Function.Injective f) {M : Multiset α} (h : IsAtom M) :
    IsAtom (M.map f) := by
  refine ⟨by simpa using h.1, by rw [← map_multiset_sum, h.2.1, _root_.map_zero], ?_⟩
  intro N hN hN0 hNM hs
  obtain ⟨N₀, hle, rfl⟩ := exists_le_of_le_map f M N hN
  refine h.2.2 N₀ hle (by rintro rfl; simp at hN0) (by rintro rfl; exact hNM rfl) ?_
  rw [← map_multiset_sum] at hs
  exact hf (by rw [hs, _root_.map_zero])

end General

end DavenportC6
