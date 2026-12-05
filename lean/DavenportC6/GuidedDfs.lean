import DavenportC6.GuidedCoef

/-!
# Guided search, part 5: the search is complete

If a labelling in `GL_p(F₂)` normal form keeps the sequence zero-sum-free, `dfsG` finds it:
along its path the subset-sum test passes (as in `dfs_complete`), the normal-form bound
passes, and every ready row has value `0` (`row_value_zero`).
-/

namespace DavenportC6

open DCheck

variable {p : ℕ}

theorem blockOff_mono (p k : ℕ) : blockOff p k ≤ blockOff p (k + 1) := by
  unfold blockOff
  have h2 : k * (k - 1) / 2 ≤ (k + 1) * (k + 1 - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
  have h3 : k * (k - 1) * (k - 2) / 6 ≤ (k + 1) * (k + 1 - 1) * (k + 1 - 2) / 6 :=
    Nat.div_le_div_right (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
  have h4 : k * (k - 1) * (k - 2) * (k - 3) / 24 ≤
      (k + 1) * (k + 1 - 1) * (k + 1 - 2) * (k + 1 - 3) / 24 :=
    Nat.div_le_div_right (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
      (by omega)) (by omega))
  split_ifs <;> omega

theorem blockOff_mono' (p : ℕ) {k l : ℕ} (h : k ≤ l) : blockOff p k ≤ blockOff p l := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact le_trans ih (blockOff_mono p _)

theorem fillCoefs_getD (n : ℕ) (colMon labs : Array ℕ) (lo hi : ℕ) (coefs : Array ℕ) (c : ℕ) :
    (fillCoefs n colMon labs lo hi coefs).getD c 0 =
      if lo ≤ c ∧ c < hi ∧ c < coefs.size then coefCol n colMon labs c else coefs.getD c 0 := by
  unfold fillCoefs
  suffices ∀ (m : ℕ) (co : Array ℕ), m ≤ hi - lo →
      ((List.range m).foldl (fun co i => co.setIfInBounds (lo + i) (coefCol n colMon labs (lo + i)))
        co).getD c 0 =
      if lo ≤ c ∧ c < lo + m ∧ c < co.size then coefCol n colMon labs c else co.getD c 0 by
    rw [this (hi - lo) coefs le_rfl]
    by_cases h1 : lo ≤ c ∧ c < hi ∧ c < coefs.size
    · rw [if_pos h1, if_pos ⟨h1.1, by omega, h1.2.2⟩]
    · rw [if_neg h1]
      by_cases h2 : lo ≤ c ∧ c < lo + (hi - lo) ∧ c < coefs.size
      · exact absurd ⟨h2.1, by omega, h2.2.2⟩ h1
      · rw [if_neg h2]
  intro m
  induction m with
  | zero => intro co _; simp only [Nat.add_zero, List.range_zero, List.foldl_nil]; rw [if_neg (by omega)]
  | succ m ih =>
    intro co hm
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set co' := (List.range m).foldl (fun co i =>
      co.setIfInBounds (lo + i) (coefCol n colMon labs (lo + i))) co with hco'
    have hsize : co'.size = co.size := by
      rw [hco']
      clear ih hco' co'
      induction (List.range m) generalizing co with
      | nil => rfl
      | cons a l ih2 => simp only [List.foldl_cons]; rw [ih2]; simp
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
    have ih' := ih co (by omega)
    simp only [Array.getD_eq_getD_getElem?] at ih'
    by_cases hc : lo + m = c
    · subst hc
      by_cases hs : lo + m < co'.size
      · simp only [if_true, hs, Option.getD_some]
        rw [if_pos ⟨by omega, by omega, by omega⟩]
      · simp only [if_true, hs, if_false]
        rw [if_neg (by omega)]
        simp [Array.getElem?_eq_none (by omega : co.size ≤ lo + m)]
    · rw [if_neg hc, ih']
      by_cases h1 : lo ≤ c ∧ c < lo + m ∧ c < co.size
      · rw [if_pos h1, if_pos ⟨h1.1, by omega, h1.2.2⟩]
      · rw [if_neg h1, if_neg (by omega)]

theorem fillCoefs_size (n : ℕ) (colMon labs : Array ℕ) (lo hi : ℕ) (coefs : Array ℕ) :
    (fillCoefs n colMon labs lo hi coefs).size = coefs.size := by
  unfold fillCoefs
  induction (List.range (hi - lo)) generalizing coefs with
  | nil => rfl
  | cons a l ih => simp only [List.foldl_cons]; rw [ih]; simp

theorem xorLabs_congr {labs labs' : Array ℕ} : ∀ (V : List ℕ) (a : ℕ),
    (∀ i ∈ V, labs.getD i 0 = labs'.getD i 0) →
    V.foldl (fun a i => a ^^^ labs.getD i 0) a = V.foldl (fun a i => a ^^^ labs'.getD i 0) a
  | [], _, _ => rfl
  | i :: V, a, h => by
    simp only [List.foldl_cons]
    rw [h i (by simp)]
    exact xorLabs_congr V _ (fun j hj => h j (by simp [hj]))

theorem coefU_congr {labs labs' : Array ℕ} {U : List ℕ}
    (h : ∀ i ∈ U, labs.getD i 0 = labs'.getD i 0) : coefU labs U = coefU labs' U := by
  unfold coefU
  congr 1
  apply List.countP_congr
  intro V hV
  have hsub := ((mem_subsUpTo _ _ _).1 hV).1
  unfold xorLabs
  rw [xorLabs_congr V 0 (fun i hi => h i (hsub.subset hi))]

/-- Codes in normal form. -/
def CanonCodes : ℕ → List ℕ → Prop
  | _, [] => True
  | r, b :: bs => b ≤ 2 ^ r ∧ CanonCodes (if b = 2 ^ r then r + 1 else r) bs

/-- The coefficient cache is valid below `blockOff p k`. -/
def CoefInv (p n : ℕ) (colMon labs coefs : Array ℕ) (k : ℕ) : Prop :=
  ∀ c < blockOff p k, coefs.getD c 0 = coefCol n colMon labs c

theorem rowValC_zero (b : ℕ → B p) (n N : ℕ) (colMon labs coefs : Array ℕ) (k row : ℕ)
    (hk : blockOff p k ≤ N)
    (hblock : ∀ c < blockOff p k, colMon.getD c 0 < 2 ^ k)
    (hagree : LabsAgree b labs (List.range k))
    (hinv : CoefInv p n colMon labs coefs k)
    (hready : rowReady N (blockOff p k) colMon k row = true)
    (hval : bsum (N + 1) (fun c => mobC b (toFS n (colMon.getD c 0))) row = 0) :
    rowValC N coefs row = 0 := by
  simp only [rowReady, Bool.and_eq_true, decide_eq_true_eq] at hready
  have hrow : row < 2 ^ (N + 1) :=
    lt_of_lt_of_le hready.1 (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hcast : ((rowValC N coefs row : ℕ) : ZMod 2) = 0 := by
    unfold rowValC
    rw [ZMod.natCast_mod, Nat.cast_list_sum, List.map_map,
      show ((Nat.cast : ℕ → ZMod 2) ∘ fun c => coefs.getD c 0) = fun c => ((coefs.getD c 0 : ℕ) : ZMod 2)
        from rfl, sum_bitsOf (N + 1) row hrow, ← hval]
    unfold bsum
    refine Finset.sum_congr rfl (fun c _ => ?_)
    by_cases hb : row.testBit c
    · simp only [if_pos hb]
      have hc : c < blockOff p k := by
        by_contra hc
        have : row.testBit c = false := Nat.testBit_eq_false_of_lt
          (lt_of_lt_of_le hready.1 (Nat.pow_le_pow_right (by norm_num) (by omega)))
        rw [this] at hb; exact absurd hb (by decide)
      rw [hinv c hc, coefCol]
      have hm := hblock c hc
      apply coefU_cast b labs (bitsBelow_nodup n _)
      intro i hi
      have hi' := mem_bitsBelow.1 hi
      have hik : i < k := by
        by_contra hik
        have : (colMon.getD c 0).testBit i = false := Nat.testBit_eq_false_of_lt
          (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega)))
        rw [this] at hi'; exact absurd hi'.2 (by decide)
      exact hagree i (List.mem_range.2 hik)
    · simp only [hb, if_false, Bool.false_eq_true]
  have hlt : rowValC N coefs row < 2 := Nat.mod_lt _ (by norm_num)
  rcases (by omega : rowValC N coefs row = 0 ∨ rowValC N coefs row = 1) with h | h
  · exact h
  · rw [h] at hcast; exact absurd hcast (by decide)

end DavenportC6
