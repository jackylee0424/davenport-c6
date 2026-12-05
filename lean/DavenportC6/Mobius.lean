import DavenportC6.LeafSound

/-!
# Möbius coefficients of the kernel indicator, and their degree

For labels `b : ℕ → F₂ᵖ` and an index set `S`, `kerInd b S = 1` iff `∑_{i∈S} b i = 0`.
Its Möbius coefficients `mobC b U = ∑_{V ⊆ U} kerInd b V` satisfy
`kerInd b S = ∑_{U ⊆ S} mobC b U` (`mobius_inversion`, char 2), and vanish for `|U| > p`
(`mobC_eq_zero`): the kernel indicator `∏ⱼ (1 + ℓⱼ)` has degree `≤ p`.
-/

namespace DavenportC6

open Finset

/-- Möbius inversion over the Boolean lattice, in characteristic 2. -/
theorem mobius_sum (K : Finset ℕ → ZMod 2) :
    ∀ S : Finset ℕ, ∑ U ∈ S.powerset, ∑ V ∈ U.powerset, K V = K S := by
  intro S
  induction S using Finset.induction_on generalizing K with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.sum_powerset_insert ha (f := fun U => ∑ V ∈ U.powerset, K V)]
    have h2 : ∀ U ∈ T.powerset, ∑ V ∈ (insert a U).powerset, K V =
        ∑ V ∈ U.powerset, K V + ∑ V ∈ U.powerset, K (insert a V) := by
      intro U hU
      have haU : a ∉ U := fun h => ha (Finset.mem_powerset.1 hU h)
      exact Finset.sum_powerset_insert haU (f := K)
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, ih K,
      ih (fun V => K (insert a V))]
    have : ∀ x : ZMod 2, x + x = 0 := zmod2_add_self
    rw [← add_assoc, this, zero_add]

variable {p : ℕ}

/-- Sum of the labels over an index set. -/
def labSum (b : ℕ → B p) (S : Finset ℕ) : B p := ∑ i ∈ S, b i

/-- Kernel indicator. -/
def kerInd (b : ℕ → B p) (S : Finset ℕ) : ZMod 2 := if labSum b S = 0 then 1 else 0

/-- Möbius coefficient. -/
def mobC (b : ℕ → B p) (U : Finset ℕ) : ZMod 2 := ∑ V ∈ U.powerset, kerInd b V

theorem mobius_inversion (b : ℕ → B p) (S : Finset ℕ) :
    kerInd b S = ∑ U ∈ S.powerset, mobC b U :=
  (mobius_sum (kerInd b) S).symm

theorem kerInd_eq_prod (b : ℕ → B p) (S : Finset ℕ) :
    kerInd b S = ∏ j : Fin p, (1 + ∑ i ∈ S, b i j) := by
  unfold kerInd labSum
  by_cases h : ∑ i ∈ S, b i = 0
  · rw [if_pos h]
    symm
    apply Finset.prod_eq_one
    intro j _
    have := congrFun h j
    rw [Finset.sum_apply] at this
    rw [this]; rfl
  · rw [if_neg h]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [Finset.sum_apply] at hj
    rcases zmod2_cases (∑ i ∈ S, b i j) with h0 | h1
    · exact absurd h0 hj
    · rw [h1]; rfl

/-- Affine degree bound: a product of `m` affine forms has vanishing Möbius coefficients
on sets of size `> m`. -/
theorem affine_mobius_zero : ∀ (m : ℕ) (a : Fin m → ZMod 2) (f : Fin m → ℕ → ZMod 2)
    (U : Finset ℕ), m < U.card →
    ∑ V ∈ U.powerset, ∏ j : Fin m, (a j + ∑ i ∈ V, f j i) = 0 := by
  intro m
  induction m with
  | zero =>
    intro a f U hU
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_const, Finset.card_powerset,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    obtain ⟨k, hk⟩ : ∃ k, U.card = k + 1 := ⟨U.card - 1, by omega⟩
    rw [hk, pow_succ]
    have : (2 : ZMod 2) = 0 := rfl
    rw [this, mul_zero]
  | succ m ih =>
    intro a f U hU
    set A : Finset ℕ → ZMod 2 := fun V => ∏ j : Fin m,
      (a (Fin.castSucc j) + ∑ i ∈ V, f (Fin.castSucc j) i) with hA
    have step : ∀ V ∈ U.powerset, (∏ j : Fin (m + 1), (a j + ∑ i ∈ V, f j i)) =
        a (Fin.last m) * A V + ∑ i ∈ U, (if i ∈ V then f (Fin.last m) i * A V else 0) := by
      intro V hV
      rw [Fin.prod_univ_castSucc, mul_add, Finset.mul_sum, mul_comm (A V)]
      congr 1
      rw [← Finset.sum_filter]
      have : U.filter (fun i => i ∈ V) = V := by
        ext i; simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨Finset.mem_powerset.1 hV h, h⟩⟩
      rw [this]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    rw [Finset.sum_congr rfl step, Finset.sum_add_distrib, ← Finset.mul_sum,
      ih _ _ U (by omega), mul_zero, zero_add, Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i hi
    -- the sets containing `i`
    rw [← Finset.insert_erase hi]
    have hni : i ∉ U.erase i := Finset.notMem_erase i U
    rw [Finset.sum_powerset_insert hni]
    have h1 : ∑ V ∈ (U.erase i).powerset,
        (if i ∈ V then f (Fin.last m) i * A V else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro V hV
      rw [if_neg (fun h => hni (Finset.mem_powerset.1 hV h))]
    rw [h1, zero_add]
    have h2 : ∀ V ∈ (U.erase i).powerset,
        (if i ∈ insert i V then f (Fin.last m) i * A (insert i V) else 0) =
        f (Fin.last m) i * ∏ j : Fin m, ((a (Fin.castSucc j) + f (Fin.castSucc j) i) +
          ∑ i' ∈ V, f (Fin.castSucc j) i') := by
      intro V hV
      have hiV : i ∉ V := fun h => hni (Finset.mem_powerset.1 hV h)
      rw [if_pos (Finset.mem_insert_self i V)]
      congr 1
      simp only [hA]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      rw [Finset.sum_insert hiV, add_assoc]
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, ih _ _ (U.erase i)
      (by rw [Finset.card_erase_of_mem hi]; omega), mul_zero]

/-- **Degree bound.** -/
theorem mobC_eq_zero (b : ℕ → B p) (U : Finset ℕ) (hU : p < U.card) : mobC b U = 0 := by
  unfold mobC
  simp only [kerInd_eq_prod]
  exact affine_mobius_zero p (fun _ => 1) (fun j i => b i j) U hU

end DavenportC6
