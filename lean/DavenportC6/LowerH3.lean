import DavenportC6.Levels

/-!
# Lower bound for `H(3) ≅ C₃ ⊕ C₆³`: a zero-sum-free sequence of length 17

`(e₀, f₀)`, `(e₁, f₁)`, `(e₂, f₂)` (order 6) five times each, `(0, f₃)` twice.
Kernel proof by counting, no computation.
-/

namespace DavenportC6

/-- Block of `i : Fin 17`: `0`, `1`, `2` for `0..4`, `5..9`, `10..14`; `3` for `15, 16`. -/
def blk17 (i : Fin 17) : Fin 4 :=
  if i.val < 5 then 0 else if i.val < 10 then 1 else if i.val < 15 then 2 else 3

def seqH3 (i : Fin 17) : H 3 :=
  (fun j : Fin 3 => if (blk17 i : ℕ) = (j : ℕ) then 1 else 0, Pi.single (blk17 i) 1)

lemma blk17_card (k : Fin 4) :
    (Finset.univ.filter (fun i : Fin 17 => blk17 i = k)).card = if (k : ℕ) < 3 then 5 else 2 := by
  revert k; decide

theorem seqH3_zsf : ∀ T : Finset (Fin 17), T.Nonempty → ∑ i ∈ T, seqH3 i ≠ 0 := by
  intro T ⟨j, hj⟩ hsum
  set k := blk17 j
  have ht := congrFun (congrArg Prod.snd hsum) k
  simp only [Prod.snd_sum, Finset.sum_apply, seqH3, Pi.single_apply, Prod.snd_zero,
    Pi.zero_apply] at ht
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one] at ht
  set c := (T.filter (fun i => k = blk17 i)).card with hc
  have h1 : 1 ≤ c := Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨hj, rfl⟩⟩
  have hle : c ≤ if (k : ℕ) < 3 then 5 else 2 := by
    rw [← blk17_card k]
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.2.symm
  have h3 : (3 : ℕ) ∣ c := (ZMod.natCast_eq_zero_iff c 3).1 ht
  by_cases hk : (k : ℕ) < 3
  · rw [if_pos hk] at hle
    have hb := congrFun (congrArg Prod.fst hsum) ⟨k, hk⟩
    simp only [Prod.fst_sum, Finset.sum_apply, seqH3, Prod.fst_zero, Pi.zero_apply] at hb
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_one] at hb
    have hfilt : (T.filter (fun i => (blk17 i : ℕ) = ((⟨k, hk⟩ : Fin 3) : ℕ))) =
        T.filter (fun i => k = blk17 i) := by
      ext i; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h, e⟩; exact ⟨h, (Fin.ext e).symm⟩
      · rintro ⟨h, e⟩; exact ⟨h, by rw [← e]⟩
    rw [hfilt] at hb
    have h2 : (2 : ℕ) ∣ c := (ZMod.natCast_eq_zero_iff c 2).1 hb
    omega
  · rw [if_neg hk] at hle
    omega

/-- `D(H(3)) ≥ 18`. -/
theorem lower_H3 : ∃ s : Fin 17 → H 3, ∀ T : Finset (Fin 17), T.Nonempty → ∑ i ∈ T, s i ≠ 0 :=
  ⟨seqH3, seqH3_zsf⟩

end DavenportC6
