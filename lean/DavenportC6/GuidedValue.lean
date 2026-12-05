import DavenportC6.GuidedSpan
import DavenportC6.ExactSound

/-!
# Guided search, part 3: the value of a stored row vanishes on a zero-sum-free labelling

For a labelling `bf` that gives every usable zero block a nonzero binary sum, every stored
row `r = ⊕_{z ∈ C} vec z` satisfies `∑_{c ∈ bits r} mobC(colMon c) = ∑_{z ∈ C} kerInd z = 0`.
-/

namespace DavenportC6

open DCheck

variable {p : ℕ}

/-- Sum of `g` over the set bits `< M` of `x`, in `ZMod 2`. -/
def bsum (M : ℕ) (g : ℕ → ZMod 2) (x : ℕ) : ZMod 2 :=
  ∑ c ∈ Finset.range M, if x.testBit c then g c else 0

theorem bsum_xor (M : ℕ) (g : ℕ → ZMod 2) (x y : ℕ) :
    bsum M g (x ^^^ y) = bsum M g x + bsum M g y := by
  unfold bsum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Nat.testBit_xor]
  cases x.testBit c <;> cases y.testBit c <;> simp [zmod2_add_self]

theorem bsum_zero (M : ℕ) (g : ℕ → ZMod 2) : bsum M g 0 = 0 := by simp [bsum]

theorem bsum_two_pow (M : ℕ) (g : ℕ → ZMod 2) {c : ℕ} (hc : c < M) : bsum M g (2 ^ c) = g c := by
  unfold bsum
  rw [Finset.sum_eq_single c]
  · simp
  · intro b _ hb; simp [Nat.testBit_two_pow, Ne.symm hb]
  · intro h; exact absurd (Finset.mem_range.2 hc) h

theorem bsum_foldl (M : ℕ) (g : ℕ → ZMod 2) (vec : ℕ → ℕ) : ∀ (C : List ℕ) (a : ℕ),
    bsum M g (C.foldl (fun a z => a ^^^ vec z) a) = bsum M g a + (C.map (fun z => bsum M g (vec z))).sum
  | [], a => by simp
  | z :: C, a => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [bsum_foldl M g vec C, bsum_xor, add_assoc]

theorem bsum_vecOf (M : ℕ) (g : ℕ → ZMod 2) (p n z : ℕ)
    (hcol : ∀ S ∈ subsUpTo p (bitsBelow n z), colOf p S < M) :
    bsum M g (vecOf p n z) = ((subsUpTo p (bitsBelow n z)).map fun S => g (colOf p S)).sum := by
  unfold vecOf
  suffices ∀ (L : List (List ℕ)) (a : ℕ), (∀ S ∈ L, colOf p S < M) →
      bsum M g (L.foldl (fun acc S => acc ^^^ (1 <<< colOf p S)) a) =
        bsum M g a + (L.map fun S => g (colOf p S)).sum by
    rw [this _ 0 hcol, bsum_zero, zero_add]
  intro L
  induction L with
  | nil => intro a _; simp
  | cons S L ih =>
    intro a h
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih _ (fun S' hS' => h S' (by simp [hS'])), bsum_xor, Nat.one_shiftLeft,
      bsum_two_pow M g (h S (by simp)), add_assoc]

/-- The decoded index set of a mask. -/
def toFS (n z : ℕ) : Finset ℕ := (bitsBelow n z).toFinset

theorem toFS_maskOfList {n : ℕ} {S : List ℕ} (hS : ∀ i ∈ S, i < n) :
    toFS n (maskOfList S) = S.toFinset := by
  ext i
  simp only [toFS, List.mem_toFinset, mem_bitsBelow, testBit_maskOfList]
  constructor
  · rintro ⟨-, h⟩; exact h
  · intro h; exact ⟨hS i h, h⟩

/-- **Per mask**: the true coefficients of the monomials of `z` sum to the kernel indicator. -/
theorem sum_cols_eq_kerInd (b : ℕ → B p) (n z : ℕ) (colMon : Array ℕ)
    (hcm : ∀ S ∈ subsUpTo p (bitsBelow n z), colMon[colOf p S]? = some (maskOfList S)) :
    ((subsUpTo p (bitsBelow n z)).map fun S =>
        mobC b (toFS n (colMon.getD (colOf p S) 0))).sum = kerInd b (toFS n z) := by
  have h1 : ∀ S ∈ subsUpTo p (bitsBelow n z),
      mobC b (toFS n (colMon.getD (colOf p S) 0)) = mobC b S.toFinset := by
    intro S hS
    rw [Array.getD_eq_getD_getElem?, hcm S hS, Option.getD_some, toFS_maskOfList]
    intro i hi
    have := ((mem_subsUpTo _ _ _).1 hS).1.subset hi
    exact (mem_bitsBelow.1 this).1
  rw [List.map_congr_left h1, sum_subsUpTo (mobC b) p _ (bitsBelow_nodup n z),
    mobius_inversion]
  rw [Finset.sum_filter_of_ne]
  · rfl
  · intro U _ hU
    by_contra hc
    exact hU (mobC_eq_zero b U (by omega))

/-- **Row value**: a stored row has value zero on a labelling that gives every usable mask
a nonzero binary sum. -/
theorem row_value_zero (b : ℕ → B p) (n N : ℕ) (P : List ℕ) (colMon : Array ℕ) {row : ℕ}
    (hrow : SpanV (fun z => rowUsable n P z = true) (vecOfW p n N) row)
    (hcm : ∀ z, rowUsable n P z = true →
      ∀ S ∈ subsUpTo p (bitsBelow n z), colMon[colOf p S]? = some (maskOfList S))
    (hcolN : ∀ z, rowUsable n P z = true → ∀ S ∈ subsUpTo p (bitsBelow n z), colOf p S < N)
    (hker : ∀ z, rowUsable n P z = true → kerInd b (toFS n z) = 0) (M : ℕ) (hM : N ≤ M) :
    bsum M (fun c => mobC b (toFS n (colMon.getD c 0))) row = 0 := by
  obtain ⟨C, hC, rfl⟩ := hrow
  rw [bsum_foldl, bsum_zero, zero_add]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
  rw [vecOfW_eq p n N z (hcolN z (hC z hz)), bsum_vecOf M _ p n z
    (fun S hS => lt_of_lt_of_le (hcolN z (hC z hz) S hS) hM),
    sum_cols_eq_kerInd b n z colMon (hcm z (hC z hz)), hker z (hC z hz)]

end DavenportC6
