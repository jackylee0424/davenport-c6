import DavenportC6.Statement

/-!
# Lower bound: a zero-sum-free sequence of length 20 in `C₆⁴`

The basis sequence: `e₁, …, e₄`, each five times. Kernel proof, no computation.
-/

namespace DavenportC6

/-- The block index `⌊i / 5⌋ ∈ Fin 4` of `i : Fin 20`. -/
def blk (i : Fin 20) : Fin 4 := ⟨i.val / 5, by omega⟩

/-- The basis witness: `e_{⌊i/5⌋}`. -/
def basisSeq (i : Fin 20) : Fin 4 → ZMod 6 := Pi.single (blk i) 1

lemma card_blk_fiber (k : Fin 4) : (Finset.univ.filter (fun i : Fin 20 => blk i = k)).card = 5 := by
  revert k; decide

theorem basisSeq_zsf : ∀ T : Finset (Fin 20), T.Nonempty → ∑ i ∈ T, basisSeq i ≠ 0 := by
  intro T ⟨j, hj⟩ hsum
  have hk := congrFun hsum (blk j)
  simp only [Finset.sum_apply, basisSeq, Pi.single_apply, Pi.zero_apply] at hk
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one] at hk
  set c := (T.filter (fun i => blk j = blk i)).card with hc
  have h1 : 1 ≤ c := Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨hj, rfl⟩⟩
  have h5 : c ≤ 5 := by
    rw [← card_blk_fiber (blk j)]
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.2.symm
  have h6 : (6 : ℕ) ∣ c := (ZMod.natCast_eq_zero_iff c 6).1 hk
  omega

theorem lowerStatement : LowerStatement := ⟨basisSeq, basisSeq_zsf⟩

end DavenportC6
