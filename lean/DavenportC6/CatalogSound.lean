import DavenportC6.ExactSound
import DavenportC6.ParSound
import DCheck4.Catalog

/-!
# Soundness of catalogue lookups (M4 groundwork)
-/

namespace DavenportC6

open DCheck

theorem sameCodes_sound {A B : List ℕ} (h : sameCodes A B = true) :
    (A : Multiset ℕ) = (B : Multiset ℕ) := by
  simp only [sameCodes, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range,
    beq_iff_eq] at h
  obtain ⟨⟨hA, hB⟩, hc⟩ := h
  ext c
  simp only [Multiset.coe_count]
  by_cases hc81 : c < 81
  · exact hc c hc81
  · rw [List.count_eq_zero_of_not_mem (fun hm => hc81 (hA c hm)),
      List.count_eq_zero_of_not_mem (fun hm => hc81 (hB c hm))]

theorem mdec_map_app {A Q : List ℕ} (m : Mat)
    (h : ((A.map m.app : List ℕ) : Multiset ℕ) = (Q : Multiset ℕ)) :
    mdec Q = (mdec A).map (matMap m) := by
  have := congrArg (Multiset.map dec) h
  simp only [Multiset.map_coe, List.map_map] at this
  simp only [mdec, Multiset.map_coe, List.map_map, ← this]
  congr 1
  apply List.map_congr_left
  intro c _
  exact dec_app m c

theorem AtomT.of_map_bijective {p : ℕ} {X : Multiset V} {f : V →+ V}
    (hf : Function.Bijective f) (h : AtomT p (X.map f)) : AtomT p X := by
  let e : V ≃+ V := AddEquiv.ofBijective f hf
  have := AtomT.map h (g := e.symm.toAddMonoidHom) e.symm.injective
  rw [Multiset.map_map] at this
  convert this using 1
  conv_lhs => rw [← Multiset.map_id X]
  apply Multiset.map_congr rfl
  intro x _
  exact (e.symm_apply_apply x).symm

theorem lowerCatAt_sound {levels : Array (Array (Array ℕ))} {L p : ℕ}
    {leaf : List ℕ → Bool} (hleaf : ∀ P, leaf P = true → ¬ AtomT p (mdec P)) {Q : List ℕ}
    {s i : ℕ} {D : List ℕ} {m : Mat}
    (h : lowerCatAt levels (buildCat levels L leaf) L Q s i D m = true) :
    ¬ AtomT p (mdec Q) := by
  intro ha
  unfold lowerCatAt at h
  split at h
  · simp at h
  rename_i lv hlv
  split at h
  · rename_i R Ks hR hKs
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
      bne_iff_ne, ne_eq, List.contains_iff_mem, Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hinj, hsub⟩, hsame⟩, hnot⟩, hQL⟩, hsL⟩, hL2⟩, hDl⟩ := h
    -- the catalogue entry
    have hKs : Ks = lv.map (fun R => if s ≤ L ∧ L ≤ 2 * s then
        (subsLen (L - s) R.toList).filter fun D =>
          add3 (sum3 R.toList) (sum3 D) == 0 && !leaf (R.toList ++ D) else []) := by
      simp only [buildCat, parMap_eq, Array.getElem?_mapIdx, hlv, Option.map_some] at hKs
      exact (Option.some.inj hKs).symm
    have hKi : Ks[i]?.getD [] = (subsLen (L - s) R.toList).filter fun D =>
        add3 (sum3 R.toList) (sum3 D) == 0 && !leaf (R.toList ++ D) := by
      rw [hKs, Array.getElem?_map, hR]
      simp [hsL, hL2]
    rw [hKi] at hnot
    have hmemD : D ∈ subsLen (L - s) R.toList := by rw [← hDl]; exact hsub
    have hpred : (add3 (sum3 R.toList) (sum3 D) == 0 && !leaf (R.toList ++ D)) = false := by
      by_contra hc
      rw [Bool.not_eq_false] at hc
      exact (Bool.eq_false_iff.1 hnot) (List.contains_iff_mem.2 (List.mem_filter.2 ⟨hmemD, hc⟩))
    -- transfer the atom
    have inj := matMap_injective (m := m) (fun v hv hv0 => (hinj v hv).resolve_left hv0)
    have bij : Function.Bijective (matMap m) := ⟨inj, Finite.injective_iff_surjective.1 inj⟩
    have hmd := mdec_map_app m (sameCodes_sound hsame)
    rw [hmd] at ha
    have ha' := AtomT.of_map_bijective bij ha
    rw [Bool.and_eq_false_iff] at hpred
    rcases hpred with hz | hl
    · rw [beq_eq_false_iff_ne] at hz
      apply hz
      apply dec_eq_zero (add3_lt _ _)
      rw [dec_add3, dec_sum3, dec_sum3, ← Multiset.sum_add, Multiset.coe_add, ← List.map_append]
      exact ha'.sum_eq_zero
    · rw [Bool.not_eq_false'] at hl
      exact hleaf _ hl ha'
  · simp at h

theorem lowerCat_sound {levels : Array (Array (Array ℕ))} {L p : ℕ} {leaf : List ℕ → Bool}
    (hleaf : ∀ P, leaf P = true → ¬ AtomT p (mdec P)) {Q : List ℕ}
    (h : lowerCat levels (buildCat levels L leaf) L Q = true) : ¬ AtomT p (mdec Q) :=
  lowerCatAt_sound hleaf h

end DavenportC6
