import DavenportC6.Levels

/-!
# Lower bound for `H(2) ≅ C₃² ⊕ C₆²`: a zero-sum-free sequence of length 14

`(e₀, f₀)` and `(e₁, f₁)` (order 6) five times each, `(0, f₂)` and `(0, f₃)` twice each.
Kernel proof by counting, no computation.
-/

namespace DavenportC6

/-- Block of `i : Fin 14`: `0` for `0..4`, `1` for `5..9`, `2` for `10, 11`, `3` for `12, 13`. -/
def blk14 (i : Fin 14) : Fin 4 :=
  if i.val < 5 then 0 else if i.val < 10 then 1 else if i.val < 12 then 2 else 3

def seqH2 (i : Fin 14) : H 2 :=
  (fun j : Fin 2 => if (blk14 i : ℕ) = (j : ℕ) then 1 else 0, Pi.single (blk14 i) 1)

lemma blk14_card (k : Fin 4) :
    (Finset.univ.filter (fun i : Fin 14 => blk14 i = k)).card = if (k : ℕ) < 2 then 5 else 2 := by
  revert k; decide

theorem seqH2_zsf : ∀ T : Finset (Fin 14), T.Nonempty → ∑ i ∈ T, seqH2 i ≠ 0 := by
  intro T ⟨j, hj⟩ hsum
  set k := blk14 j
  have ht := congrFun (congrArg Prod.snd hsum) k
  simp only [Prod.snd_sum, Finset.sum_apply, seqH2, Pi.single_apply, Prod.snd_zero,
    Pi.zero_apply] at ht
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one] at ht
  set c := (T.filter (fun i => k = blk14 i)).card with hc
  have h1 : 1 ≤ c := Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨hj, rfl⟩⟩
  have hle : c ≤ if (k : ℕ) < 2 then 5 else 2 := by
    rw [← blk14_card k]
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.2.symm
  have h3 : (3 : ℕ) ∣ c := (ZMod.natCast_eq_zero_iff c 3).1 ht
  by_cases hk : (k : ℕ) < 2
  · rw [if_pos hk] at hle
    have hb := congrFun (congrArg Prod.fst hsum) ⟨k, hk⟩
    simp only [Prod.fst_sum, Finset.sum_apply, seqH2, Prod.fst_zero, Pi.zero_apply] at hb
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_one] at hb
    have hfilt : (T.filter (fun i => (blk14 i : ℕ) = ((⟨k, hk⟩ : Fin 2) : ℕ))) =
        T.filter (fun i => k = blk14 i) := by
      ext i; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h, e⟩; exact ⟨h, (Fin.ext e).symm⟩
      · rintro ⟨h, e⟩; exact ⟨h, by rw [← e]⟩
    rw [hfilt] at hb
    have h2 : (2 : ℕ) ∣ c := (ZMod.natCast_eq_zero_iff c 2).1 hb
    omega
  · rw [if_neg hk] at hle
    omega

/-- `D(H(2)) ≥ 15`. -/
theorem lower_H2 : ∃ s : Fin 14 → H 2, ∀ T : Finset (Fin 14), T.Nonempty → ∑ i ∈ T, s i ≠ 0 :=
  ⟨seqH2, seqH2_zsf⟩

end DavenportC6
