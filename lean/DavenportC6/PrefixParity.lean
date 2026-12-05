import DavenportC6.LeafSound

/-!
# Parity certificates relative to a labelled prefix

If every index set of size `≤ m` that meets the suffix `[k, n)` has even incidence in the
family `W`, then summing `∏ⱼ (1 + ℓⱼ)` over `W` only sees the prefix part of the linear
forms. Used to prune a branch of the label search: if, for the labels of the prefix, an odd
number of the masks of `W` have prefix-sum zero, no zero-sum-free labelling extends it.
-/

namespace DavenportC6

open DCheck

theorem parity_claim_prefix (n k : ℕ) (hkn : k ≤ n) : ∀ (m : ℕ) (W : List ℕ),
    (∀ t : List ℕ, t ≠ [] → t.length ≤ m → (∀ i ∈ t, i < n) → (∃ i ∈ t, k ≤ i) →
      Even (W.countP (fun z => t.all (fun i => z.testBit i)))) →
    ∀ f : Fin m → ℕ → ZMod 2,
      (W.map (fun z => ∏ j : Fin m,
        (1 + ∑ i ∈ Finset.range n, if z.testBit i then f j i else 0))).sum =
      (W.map (fun z => ∏ j : Fin m,
        (1 + ∑ i ∈ Finset.range k, if z.testBit i then f j i else 0))).sum := by
  intro m
  induction m with
  | zero => intro W _ f; simp
  | succ m ih =>
    intro W hinc f
    set A : ℕ → ZMod 2 := fun z => ∏ j : Fin m,
      (1 + ∑ i ∈ Finset.range n, if z.testBit i then f (Fin.castSucc j) i else 0) with hA
    set Ap : ℕ → ZMod 2 := fun z => ∏ j : Fin m,
      (1 + ∑ i ∈ Finset.range k, if z.testBit i then f (Fin.castSucc j) i else 0) with hAp
    -- incidences of the subfamily `W_i`
    have hsub : ∀ i < n, ∀ t : List ℕ, t ≠ [] → t.length ≤ m → (∀ j ∈ t, j < n) →
        (k ≤ i ∨ ∃ j ∈ t, k ≤ j) →
        Even ((W.filter (fun z => z.testBit i)).countP
          (fun z => t.all (fun j => z.testBit j))) := by
      intro i hi t ht hl hj hsuf
      rw [List.countP_filter]
      have := hinc (i :: t) (by simp) (by simp; omega)
        (by intro j hj'; rcases List.mem_cons.1 hj' with rfl | hj'; exact hi; exact hj j hj')
        (by
          rcases hsuf with h | ⟨j, hj', h⟩
          · exact ⟨i, by simp, h⟩
          · exact ⟨j, by simp [hj'], h⟩)
      convert this using 2
      funext z
      simp [Bool.and_comm]
    have hWi : ∀ i, k ≤ i → i < n → ((W.filter (fun z => z.testBit i)).map A).sum = 0 := by
      intro i hki hi
      rw [parity_claim n m _ (fun t ht hl hj => hsub i hi t ht hl hj (Or.inl hki))
        (fun j => f (Fin.castSucc j)), ← List.countP_eq_length_filter]
      have := hinc [i] (by simp) (by simp) (by simpa using hi) ⟨i, by simp, hki⟩
      simp only [List.all_cons, List.all_nil, Bool.and_true] at this
      exact even_cast_zero this
    have hWp : ∀ i, i < k → ((W.filter (fun z => z.testBit i)).map A).sum =
        ((W.filter (fun z => z.testBit i)).map Ap).sum := by
      intro i hik
      exact ih _ (fun t ht hl hj hsuf => hsub i (by omega) t ht hl hj (Or.inr hsuf))
        (fun j => f (Fin.castSucc j))
    have stepL : ∀ z, (∏ j : Fin (m + 1),
        (1 + ∑ i ∈ Finset.range n, if z.testBit i then f j i else 0)) =
        A z + ∑ i ∈ Finset.range n, (if z.testBit i then f (Fin.last m) i * A z else 0) := by
      intro z
      rw [Fin.prod_univ_castSucc, mul_add, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      split_ifs <;> ring
    have stepR : ∀ z, (∏ j : Fin (m + 1),
        (1 + ∑ i ∈ Finset.range k, if z.testBit i then f j i else 0)) =
        Ap z + ∑ i ∈ Finset.range k, (if z.testBit i then f (Fin.last m) i * Ap z else 0) := by
      intro z
      rw [Fin.prod_univ_castSucc, mul_add, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      split_ifs <;> ring
    simp only [stepL, stepR]
    rw [List.sum_map_add, List.sum_map_add, list_sum_map_finset_sum, list_sum_map_finset_sum,
      ih W (fun t ht hl hj hsuf => hinc t ht (by omega) hj hsuf) (fun j => f (Fin.castSucc j))]
    congr 1
    rw [← Finset.sum_range_add_sum_Ico _ hkn]
    have hsuffix : ∑ i ∈ Finset.Ico k n,
        (W.map (fun z => if z.testBit i then f (Fin.last m) i * A z else 0)).sum = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_Ico] at hi
      rw [list_sum_map_ite, hWi i hi.1 hi.2, mul_zero]
    rw [hsuffix, add_zero]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    rw [list_sum_map_ite, list_sum_map_ite, hWp i hi]

end DavenportC6
