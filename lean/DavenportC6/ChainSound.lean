import DavenportC6.LeafSound
import DavenportC6.ExactSound
import DCheck.Chain

/-!
# From the checks to `D(C₃⁴) = 9`, `D(H(1)) = 13`, `D(H(2)) = 15`

Each statement is conditional on a Boolean fact computed by the checker; `Census.lean`
supplies those facts (by native evaluation).
-/

namespace DavenportC6

open DCheck

theorem AtomT.map_equiv {p : ℕ} {T : Multiset V} (h : AtomT p T) (g : V ≃+ V) :
    AtomT p (T.map g) :=
  h.map (g := g.toAddMonoidHom) g.injective

theorem leaf0_sound {P : List ℕ} (h : leaf0 P = true) : ¬ AtomT 0 (mdec P) := by
  intro ha
  simp only [leaf0, List.any_eq_true] at h
  obtain ⟨z, _, hz⟩ := h
  obtain ⟨hle, h0, hne, hs, -, -, -⟩ := blockOK_spec hz
  exact ha.zero_block hle h0 hne hs

theorem parityExcl_sound {p : ℕ} {P masks : List ℕ} (h : parityExcl p P masks = true) :
    ¬ AtomT p (mdec P) := parityOK_sound h

theorem leaf1_sound (hd0 : ZSFBound (H 0) 8) {P : List ℕ} (h : leaf1 P = true) :
    ¬ AtomT 1 (mdec P) := by
  simp only [leaf1, Bool.or_eq_true] at h
  rcases h with h | h
  · exact exclBound_sound hd0 h
  · exact parityExcl_sound h

theorem leaf2_sound (hd0 : ZSFBound (H 0) 8) (hd1 : ZSFBound (H 1) 12) {P : List ℕ}
    (h : leaf2 P = true) : ¬ AtomT 2 (mdec P) := by
  by_cases h1 : exclLower leaf1 P (blocks4 P) = true
  · exact exclLower_sound (fun Q hQ => leaf1_sound hd0 hQ) h1
  by_cases h2 : exactExcl 2 P = true
  · exact exactExcl_sound h2
  rw [Bool.not_eq_true] at h1 h2
  simp only [leaf2, h1, h2, Bool.false_or, Bool.or_false, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact exclBound_sound hd1 h
  · exact parityExcl_sound h
  · exact exclLower_sound (fun Q hQ => leaf1_sound hd0 hQ) h

theorem triplesAll_sound {f : List ℕ → Bool} (h : triplesAll f = true) {a b c : ℕ}
    (ha : a < 81) (hb : b < 81) (hc : c < 81) (hab : a ≤ b) (hbc : b ≤ c)
    (hs : add3 (add3 a b) c = 0) : f [a, b, c] = true := by
  simp only [triplesAll, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_iff_eq] at h
  rcases h a ha b hb c hc with ((h | h) | h) | h
  · exact absurd hab h
  · exact absurd hbc h
  · exact absurd hs (by simpa using h)
  · exact h

/-- Every 3-term multiset is the decoding of a sorted code triple. -/
theorem exists_sorted_triple (A : Multiset V) (hA : A.card = 3) :
    ∃ a b c : ℕ, a < 81 ∧ b < 81 ∧ c < 81 ∧ a ≤ b ∧ b ≤ c ∧ A = mdec [a, b, c] := by
  obtain ⟨x, y, z, rfl⟩ := Multiset.card_eq_three.1 hA
  obtain ⟨u, hu, rfl⟩ := exists_code x
  obtain ⟨v, hv, rfl⟩ := exists_code y
  obtain ⟨w, hw, rfl⟩ := exists_code z
  have key : ∀ a b c : ℕ, (mdec [a, b, c] : Multiset V) = {dec a, dec b, dec c} := by
    intro a b c; rfl
  have sw12 : ∀ a b c : ℕ, (mdec [a, b, c] : Multiset V) = mdec [b, a, c] := by
    intro a b c; simp only [key]; exact Multiset.cons_swap _ _ _
  have sw23 : ∀ a b c : ℕ, (mdec [a, b, c] : Multiset V) = mdec [a, c, b] := by
    intro a b c; simp only [key]; congr 1; exact Multiset.cons_swap _ _ _
  rw [← key]
  rcases le_total u v with h1 | h1 <;> rcases le_total v w with h2 | h2 <;>
    rcases le_total u w with h3 | h3
  all_goals first
    | exact ⟨u, v, w, hu, hv, hw, h1, h2, rfl⟩
    | exact ⟨u, w, v, hu, hw, hv, h3, h2, sw23 _ _ _⟩
    | exact ⟨v, u, w, hv, hu, hw, h1, h3, sw12 _ _ _⟩
    | exact ⟨v, w, u, hv, hw, hu, h2, h3, by rw [sw12, sw23]⟩
    | exact ⟨w, u, v, hw, hu, hv, h3, h1, by rw [sw23, sw12]⟩
    | exact ⟨w, v, u, hw, hv, hu, h2, h1, by rw [sw12, sw23, sw12]⟩
    | exact ⟨u, v, w, hu, hv, hw, h1, h2, rfl⟩

theorem levels_facts {levels : Array (Array (Array ℕ))}
    (h : (closureOK levels && levels.back? == some #[]) = true) :
    closureOK levels = true ∧ levels.back? = some #[] := by
  simpa using h

/-- `D(C₃⁴) ≤ 9`. -/
theorem zsfBound_H0 {levels : Array (Array (Array ℕ))} (hcl : closureOK levels = true)
    (hlast : levels.back? = some #[]) (h10 : presentationsOK levels 10 leaf0 = true) :
    ZSFBound (H 0) 8 := by
  apply zsfBound_of_noAtomT
  intro T hT ha
  obtain ⟨g, P, hP, hmap⟩ := presentations_sound hcl hlast h10 hT ha.sum_eq_zero
    (ha.noShortZero_zero (by omega))
  have := ha.map_equiv g
  rw [hmap] at this
  exact leaf0_sound hP this

/-- `D(H(1)) ≤ 13`. -/
theorem zsfBound_H1 {levels : Array (Array (Array ℕ))} (hcl : closureOK levels = true)
    (hlast : levels.back? = some #[]) (hd0 : ZSFBound (H 0) 8)
    (h14 : presentationsOK levels 14 leaf1 = true) : ZSFBound (H 1) 12 := by
  apply zsfBound_of_noAtomT
  intro T hT ha
  obtain ⟨g, P, hP, hmap⟩ := presentations_sound hcl hlast h14 hT ha.sum_eq_zero
    (ha.noShortZero hd0 (by omega))
  have := ha.map_equiv g
  rw [hmap] at this
  exact leaf1_sound hd0 hP this

/-- `D(H(2)) ≤ 15`. -/
theorem zsfBound_H2 {levels : Array (Array (Array ℕ))} (hcl : closureOK levels = true)
    (hlast : levels.back? = some #[]) (hd0 : ZSFBound (H 0) 8) (hd1 : ZSFBound (H 1) 12)
    (h16 : presentationsOK levels 16 leaf2 = true)
    (h13 : presentationsOK levels 13 leaf13 = true) : ZSFBound (H 2) 14 := by
  classical
  apply zsfBound_of_noAtomT
  intro T hT ha
  by_cases hns : NoShortZero T 3
  · obtain ⟨g, P, hP, hmap⟩ := presentations_sound hcl hlast h16 hT ha.sum_eq_zero hns
    have := ha.map_equiv g
    rw [hmap] at this
    exact leaf2_sound hd0 hd1 hP this
  · simp only [NoShortZero, not_forall, not_not] at hns
    obtain ⟨A, hA, hA0, hA3, hAs⟩ := hns
    have hAT : A ≠ T := by rintro rfl; omega
    have hcard := ha.block_card hd1 hA hA0 hAT hAs
    have hA3' : A.card = 3 := by omega
    have hT' := ha.contract hA hA0 hAT hAs
    have hT'card : (T - A).card = 13 := by rw [Multiset.card_sub hA]; omega
    obtain ⟨g, P, hP, hmap⟩ := presentations_sound hcl hlast h13 hT'card hT'.sum_eq_zero
      (hT'.noShortZero hd0 (by omega))
    simp only [leaf13, Bool.or_eq_true] at hP
    rcases hP with hP | hP
    · have := hT'.map_equiv g
      rw [hmap] at this
      exact leaf1_sound hd0 hP this
    · obtain ⟨a, b, c, ha', hb', hc', hab, hbc, hAg⟩ :=
        exists_sorted_triple (A.map g) (by simp [hA3'])
      have hs : add3 (add3 a b) c = 0 := by
        apply dec_eq_zero (add3_lt _ _)
        have : (mdec [a, b, c]).sum = 0 := by
          rw [← hAg, ← map_multiset_sum, hAs, map_zero]
        rw [dec_add3, dec_add3, ← this]
        simp [mdec, add_assoc]
      have hleaf := triplesAll_sound hP ha' hb' hc' hab hbc hs
      apply leaf2_sound hd0 hd1 hleaf
      rw [mdec_append, show mdec P = (T - A).map g from hmap.symm, ← hAg, ← Multiset.map_add,
        tsub_add_cancel_of_le hA]
      exact ha.map_equiv g

end DavenportC6
