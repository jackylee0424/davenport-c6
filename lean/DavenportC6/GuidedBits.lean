import DavenportC6.Mobius
import DCheck4.Guided

/-!
# Guided search, part 1: sublists, bits, and the word representation of `vecOf`
-/

namespace DavenportC6

open DCheck

/-! ### `subsUpTo` -/

theorem mem_subsUpTo : ∀ (k : ℕ) (l S : List ℕ), S ∈ subsUpTo k l ↔ S.Sublist l ∧ S.length ≤ k
  | _, [], S => by
    simp only [subsUpTo, List.mem_singleton, List.sublist_nil]
    constructor
    · rintro rfl; simp
    · rintro ⟨rfl, -⟩; rfl
  | 0, a :: l, S => by
    simp only [subsUpTo, List.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨List.nil_sublist _, rfl⟩
    · rintro ⟨-, rfl⟩; rfl
  | k + 1, a :: l, S => by
    simp only [subsUpTo, List.mem_append, List.mem_map, mem_subsUpTo k l, mem_subsUpTo (k + 1) l]
    constructor
    · rintro (⟨T, ⟨hT, hl⟩, rfl⟩ | ⟨hS, hl⟩)
      · exact ⟨hT.cons₂ a, by simp; omega⟩
      · exact ⟨hS.cons a, hl⟩
    · rintro ⟨hS, hl⟩
      cases hS with
      | cons _ h => exact Or.inr ⟨h, hl⟩
      | cons₂ _ h =>
        rename_i T
        exact Or.inl ⟨T, ⟨h, by simp at hl; omega⟩, rfl⟩

/-- Sums over `subsUpTo` are sums over subsets of size `≤ k`. -/
theorem sum_subsUpTo {M : Type*} [AddCommMonoid M] (g : Finset ℕ → M) :
    ∀ (k : ℕ) (l : List ℕ), l.Nodup →
      ((subsUpTo k l).map fun S => g S.toFinset).sum =
        ∑ U ∈ l.toFinset.powerset.filter (fun U => U.card ≤ k), g U
  | k, [], _ => by simp [subsUpTo, Finset.filter_singleton]
  | 0, a :: l, _ => by
    simp only [subsUpTo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.toFinset_nil, Nat.le_zero, Finset.card_eq_zero]
    rw [Finset.filter_eq' _ ∅]
    simp
  | k + 1, a :: l, hnd => by
    have ha : a ∉ l := (List.nodup_cons.1 hnd).1
    have hl := (List.nodup_cons.1 hnd).2
    simp only [subsUpTo, List.map_append, List.sum_append, List.map_map]
    have h1 : ((subsUpTo k l).map ((fun S => g S.toFinset) ∘ (a :: ·))).sum =
        ((subsUpTo k l).map fun S => g (insert a S.toFinset)).sum := by
      congr 1; apply List.map_congr_left; intro S _; simp
    rw [h1, sum_subsUpTo (fun U => g (insert a U)) k l hl, sum_subsUpTo g (k + 1) l hl,
      List.toFinset_cons, Finset.powerset_insert, Finset.filter_union,
      Finset.sum_union]
    · rw [add_comm]
      congr 1
      rw [Finset.filter_image, Finset.sum_image]
      · apply Finset.sum_congr
        · ext U
          simp only [Finset.mem_filter, Finset.mem_powerset, Function.comp]
          constructor
          · rintro ⟨h1, h2⟩
            have hc := Finset.card_insert_of_notMem (s := U)
              (fun h => ha (List.mem_toFinset.1 (h1 h)))
            exact ⟨h1, by omega⟩
          · rintro ⟨h1, h2⟩
            have hc := Finset.card_insert_of_notMem (s := U)
              (fun h => ha (List.mem_toFinset.1 (h1 h)))
            exact ⟨h1, by omega⟩
        · intro U _; rfl
      · intro U hU V hV e
        simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_powerset] at hU hV
        have haU : a ∉ U := fun h => ha (List.mem_toFinset.1 (hU.1 h))
        have haV : a ∉ V := fun h => ha (List.mem_toFinset.1 (hV.1 h))
        rw [← Finset.erase_insert haU, ← Finset.erase_insert haV]
        exact congrArg (Finset.erase · a) e
    · rw [Finset.disjoint_left]
      intro U hU hU'
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image] at hU hU'
      obtain ⟨V, -, rfl⟩ := hU'.1
      exact ha (List.mem_toFinset.1 (hU.1 (Finset.mem_insert_self a V)))

/-! ### Bits -/

theorem mem_bitsBelow {n z i : ℕ} : i ∈ bitsBelow n z ↔ i < n ∧ z.testBit i = true := by
  simp [bitsBelow]

theorem bitsBelow_nodup (n z : ℕ) : (bitsBelow n z).Nodup :=
  (List.nodup_range).filter _

theorem bitsBelow_sublist (n z : ℕ) : (bitsBelow n z).Sublist (List.range n) :=
  List.filter_sublist

theorem testBit_maskOfList (S : List ℕ) (i : ℕ) : (maskOfList S).testBit i = true ↔ i ∈ S := by
  induction S with
  | nil => simp [maskOfList]
  | cons a S ih =>
    simp only [maskOfList, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow,
      decide_eq_true_eq, List.mem_cons]
    tauto

theorem bitsOf_spec : ∀ (f row : ℕ), row < 2 ^ f →
    ∀ c, c ∈ bitsOf f row ↔ row.testBit c = true
  | 0, row, h, c => by
    have : row = 0 := by simpa using h
    subst this; simp [bitsOf]
  | f + 1, row, h, c => by
    unfold bitsOf
    split_ifs with h0
    · subst h0; simp
    · set t := row.log2 with ht
      have htb : row.testBit t = true := Nat.testBit_log2 h0
      have hlt : row < 2 ^ (t + 1) := Nat.lt_log2_self
      have hrow' : row ^^^ 2 ^ t < 2 ^ f := by
        have : t < f + 1 := by
          by_contra hc
          have h1 : 2 ^ (f + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
          have h2 : 2 ^ t ≤ row := Nat.log2_self_le h0
          exact absurd (lt_of_lt_of_le h (le_trans h1 h2)) (lt_irrefl _)
        apply Nat.lt_pow_two_of_testBit
        intro i hi
        rw [Nat.testBit_xor, Nat.testBit_two_pow]
        by_cases hit : i = t
        · subst hit; simp [htb]
        · have : row.testBit i = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt
            (Nat.pow_le_pow_right (by norm_num) (by omega)))
          simp [this, Ne.symm hit, hit]
      rw [List.mem_cons, bitsOf_spec f _ hrow' c, Nat.testBit_xor, Nat.testBit_two_pow]
      by_cases hct : c = t
      · subst hct; simp [htb]
      · simp [Ne.symm hct, hct]

theorem testBit_of_mem_bitsOf : ∀ (f row c : ℕ), c ∈ bitsOf f row → row.testBit c = true
  | 0, _, _, h => by simp [bitsOf] at h
  | f + 1, row, c, h => by
    unfold bitsOf at h
    split_ifs at h with h0
    · simp at h
    · rcases List.mem_cons.1 h with rfl | h
      · exact Nat.testBit_log2 h0
      · have := testBit_of_mem_bitsOf f _ c h
        rw [Nat.testBit_xor, Nat.testBit_two_pow] at this
        by_cases hc : row.log2 = c
        · subst hc; exact Nat.testBit_log2 h0
        · simpa [hc] using this

theorem bitsOf_nodup : ∀ (f row : ℕ), (bitsOf f row).Nodup
  | 0, _ => by simp [bitsOf]
  | f + 1, row => by
    unfold bitsOf
    split_ifs with h0
    · simp
    · refine List.nodup_cons.2 ⟨?_, bitsOf_nodup f _⟩
      intro hm
      have := testBit_of_mem_bitsOf f _ _ hm
      rw [Nat.testBit_xor, Nat.testBit_two_pow] at this
      simp [Nat.testBit_log2 h0] at this

end DavenportC6

namespace DavenportC6

open DCheck

/-! ### Words -/

theorem testBit_wordsToNat : ∀ (ws : List ℕ), (∀ w ∈ ws, w < 2 ^ 32) → ∀ i : ℕ,
    (wordsToNat ws).testBit i = (ws.getD (i / 32) 0).testBit (i % 32)
  | [], _, i => by simp [wordsToNat]
  | w :: ws, h, i => by
    have hw : w < 2 ^ 32 := h w (by simp)
    have ih := testBit_wordsToNat ws (fun x hx => h x (by simp [hx]))
    simp only [wordsToNat, List.foldr_cons] at ih ⊢
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hi : i < 32
    · have h1 : i / 32 = 0 := Nat.div_eq_of_lt hi
      have h2 : i % 32 = i := Nat.mod_eq_of_lt hi
      simp [h1, h2, hi]
    · have hge : 32 ≤ i := by omega
      have h1 : i / 32 = (i - 32) / 32 + 1 := by omega
      have h2 : i % 32 = (i - 32) % 32 := by omega
      have hwb : w.testBit i = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by norm_num) hge))
      simp only [hwb, Bool.or_false, decide_eq_true hge, Bool.true_and, ih (i - 32), h1, h2,
        List.getD_cons_succ]

theorem flipW_lt {ws : Array ℕ} (h : ∀ w ∈ ws.toList, w < 2 ^ 32) (c : ℕ) :
    ∀ w ∈ (flipW ws c).toList, w < 2 ^ 32 := by
  intro w hw
  rw [Array.mem_toList_iff] at hw
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.1 hw
  simp only [flipW, Array.getElem_modify]
  have hws : ws[j]'(by simpa [flipW] using hj) < 2 ^ 32 := h _ (by simp)
  split_ifs
  · have h1 : 1 <<< (c % 32) < 2 ^ 32 := by
      rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by norm_num) (Nat.mod_lt _ (by norm_num))
    exact Nat.xor_lt_two_pow hws h1
  · exact hws

theorem wordsToNat_flipW {ws : Array ℕ} (h : ∀ w ∈ ws.toList, w < 2 ^ 32) {c : ℕ}
    (hc : c / 32 < ws.size) :
    wordsToNat (flipW ws c).toList = wordsToNat ws.toList ^^^ 2 ^ c := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_wordsToNat _ (flipW_lt h c), Nat.testBit_xor, testBit_wordsToNat _ h,
    Nat.testBit_two_pow]
  simp only [List.getD_eq_getElem?_getD, Array.getElem?_toList, flipW]
  by_cases hi : i / 32 < ws.size
  · rw [Array.getElem?_modify]
    by_cases hic : c / 32 = i / 32
    · rw [if_pos hic, Array.getElem?_eq_getElem hi, Option.map_some, Option.getD_some,
        Option.getD_some, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
      congr 1
      apply Bool.eq_iff_iff.2
      simp only [decide_eq_true_eq]
      omega
    · rw [if_neg hic]
      have : c ≠ i := fun e => hic (by rw [e])
      simp [this]
  · have : c ≠ i := fun e => hi (e ▸ hc)
    rw [Array.getElem?_modify]
    simp [Array.getElem?_eq_none (by omega : ws.size ≤ i / 32), this]

theorem flipSubs_eq (p : ℕ) : ∀ (k : ℕ) (l pre : List ℕ) (ws : Array ℕ),
    flipSubs p k l pre ws =
      (subsUpTo k l).foldl (fun ws S => flipW ws (colOf p (pre.reverse ++ S))) ws
  | _, [], pre, ws => by simp [flipSubs, subsUpTo]
  | 0, a :: l, pre, ws => by simp [flipSubs, subsUpTo]
  | k + 1, a :: l, pre, ws => by
    simp only [flipSubs, subsUpTo, List.foldl_append, List.foldl_map]
    rw [flipSubs_eq p (k + 1) l pre, flipSubs_eq p k l (a :: pre)]
    congr 1
    congr 1
    funext ws S
    simp

theorem wordsToNat_foldl_flip : ∀ (cs : List ℕ) (ws : Array ℕ),
    (∀ w ∈ ws.toList, w < 2 ^ 32) → (∀ c ∈ cs, c / 32 < ws.size) →
    wordsToNat (cs.foldl flipW ws).toList = cs.foldl (fun a c => a ^^^ 2 ^ c) (wordsToNat ws.toList)
  | [], ws, _, _ => rfl
  | c :: cs, ws, h, hc => by
    simp only [List.foldl_cons]
    have hsz : (flipW ws c).size = ws.size := by simp [flipW]
    rw [wordsToNat_foldl_flip cs (flipW ws c) (flipW_lt h c)
      (fun c' hc' => hsz ▸ hc c' (by simp [hc'])), wordsToNat_flipW h (hc c (by simp))]

/-- The word computation equals the specification. -/
theorem vecOfW_eq (p n N z : ℕ) (hcol : ∀ S ∈ subsUpTo p (bitsBelow n z), colOf p S < N) :
    vecOfW p n N z = vecOf p n z := by
  unfold vecOfW vecOf
  rw [flipSubs_eq]
  simp only [List.reverse_nil, List.nil_append]
  rw [← List.foldl_map (f := fun S => colOf p S) (g := flipW),
    wordsToNat_foldl_flip]
  · rw [List.foldl_map]
    have h0 : wordsToNat (Array.replicate (N / 32 + 1) 0).toList = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [testBit_wordsToNat _ (by simp)]
      simp [List.getD_eq_getElem?_getD]
    rw [h0]
    congr 1
    funext a S
    rw [Nat.one_shiftLeft]
  · simp
  · intro c hc
    rw [List.mem_map] at hc
    obtain ⟨S, hS, rfl⟩ := hc
    have := hcol S hS
    simp only [Array.size_replicate]
    omega

end DavenportC6
