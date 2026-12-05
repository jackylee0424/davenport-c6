import DavenportC6.GuidedValue

/-!
# Guided search, part 4: computed coefficients and row values
-/

namespace DavenportC6

open DCheck

variable {p : ℕ}

theorem countP_cast {α : Type*} (q : α → Bool) : ∀ l : List α,
    ((l.countP q : ℕ) : ZMod 2) = (l.map fun x => if q x then (1 : ZMod 2) else 0).sum
  | [] => by simp
  | x :: l => by
    rw [List.countP_cons, List.map_cons, List.sum_cons, Nat.cast_add, countP_cast q l]
    by_cases h : q x <;> simp [h, add_comm]

/-- The labels agree with `b` on the index list `V` (codes `< 2^p`). -/
def LabsAgree (b : ℕ → B p) (labs : Array ℕ) (V : List ℕ) : Prop :=
  ∀ i ∈ V, labs.getD i 0 < 2 ^ p ∧ decB (labs.getD i 0) = b i

theorem decB_xorLabs_aux (labs : Array ℕ) : ∀ (V : List ℕ) (a : ℕ),
    (decB (V.foldl (fun a i => a ^^^ labs.getD i 0) a) : B p) =
      decB a + (V.map fun i => (decB (labs.getD i 0) : B p)).sum
  | [], a => by simp
  | i :: V, a => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [decB_xorLabs_aux labs V, decB_xor, add_assoc]

theorem xorLabs_lt (labs : Array ℕ) : ∀ (V : List ℕ) (a : ℕ), a < 2 ^ p →
    (∀ i ∈ V, labs.getD i 0 < 2 ^ p) → V.foldl (fun a i => a ^^^ labs.getD i 0) a < 2 ^ p
  | [], a, ha, _ => ha
  | i :: V, a, ha, h => by
    simp only [List.foldl_cons]
    exact xorLabs_lt labs V _ (Nat.xor_lt_two_pow ha (h i (by simp)))
      (fun j hj => h j (by simp [hj]))

theorem xorLabs_zero_iff (b : ℕ → B p) (labs : Array ℕ) {V : List ℕ} (hV : V.Nodup)
    (h : LabsAgree b labs V) : xorLabs labs V = 0 ↔ labSum b V.toFinset = 0 := by
  have hlt : xorLabs labs V < 2 ^ p := xorLabs_lt labs V 0 (by positivity) (fun i hi => (h i hi).1)
  have hdec : (decB (xorLabs labs V) : B p) = labSum b V.toFinset := by
    unfold xorLabs labSum
    rw [decB_xorLabs_aux, decB_zero, zero_add, List.sum_toFinset _ hV]
    congr 1
    exact List.map_congr_left (fun i hi => (h i hi).2)
  constructor
  · intro e; rw [← hdec, e, decB_zero]
  · intro e
    rw [← hdec] at e
    exact decB_injOn hlt (by positivity) (by rw [e, decB_zero])

/-- The computed coefficient is the true Möbius coefficient. -/
theorem coefU_cast (b : ℕ → B p) (labs : Array ℕ) {U : List ℕ} (hU : U.Nodup)
    (h : LabsAgree b labs U) : ((coefU labs U : ℕ) : ZMod 2) = mobC b U.toFinset := by
  unfold coefU
  rw [ZMod.natCast_mod, countP_cast]
  have h1 : ∀ V ∈ subsUpTo U.length U,
      (if (xorLabs labs V == 0) = true then (1 : ZMod 2) else 0) = kerInd b V.toFinset := by
    intro V hV
    have hsub := ((mem_subsUpTo _ _ _).1 hV).1
    have hiff := xorLabs_zero_iff b labs (hU.sublist hsub) (fun i hi => h i (hsub.subset hi))
    unfold kerInd
    by_cases hx : xorLabs labs V = 0
    · rw [if_pos (by simp [hx]), if_pos (hiff.1 hx)]
    · rw [if_neg (by simp [hx]), if_neg (fun e => hx (hiff.2 e))]
  rw [List.map_congr_left h1, sum_subsUpTo (kerInd b) U.length U hU, mobC]
  congr 1
  apply Finset.filter_true_of_mem
  intro W hW
  rw [Finset.mem_powerset] at hW
  have := Finset.card_le_card hW
  rw [List.toFinset_card_of_nodup hU] at this
  exact this

/-- A list sum over `bitsOf` is a `bsum`. -/
theorem sum_bitsOf (M : ℕ) (row : ℕ) (hrow : row < 2 ^ M) (g : ℕ → ZMod 2) :
    ((bitsOf M row).map g).sum = bsum M g row := by
  rw [← List.sum_toFinset g (bitsOf_nodup M row)]
  have hset : (bitsOf M row).toFinset = (Finset.range M).filter (fun c => row.testBit c = true) := by
    ext c
    simp only [List.mem_toFinset, bitsOf_spec M row hrow c, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hc
      refine ⟨?_, hc⟩
      by_contra hcM
      have : row.testBit c = false := Nat.testBit_eq_false_of_lt
        (lt_of_lt_of_le hrow (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [this] at hc; exact absurd hc (by decide)
    · exact fun h => h.2
  rw [hset, Finset.sum_filter]
  rfl

end DavenportC6
