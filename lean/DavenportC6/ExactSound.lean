import DavenportC6.LeafSound
import DCheck.Exact

/-!
# Soundness of the exact label search

`dfs_complete`: if a labelling keeps the sequence zero-sum-free, the search finds it (by
induction, with the invariant that `S` is the table of subset sums of the labelled prefix).
Hence `exactExcl p P = true` excludes atoms (`exactExcl_sound`).
-/

namespace DavenportC6

open DCheck

/-- Binary part of a code: bit `j` is coordinate `j`. -/
def decB {p : ℕ} (b : ℕ) : B p := fun j => if b.testBit j then 1 else 0

/-- Decode an element of `H p` from its code `t + 81 * b`. -/
def decH {p : ℕ} (c : ℕ) : H p := (decB (c / 81), dec (c % 81))

lemma bool_ite_add (x y : Bool) :
    ((if (x ^^ y) = true then 1 else 0) : ZMod 2) =
      (if x = true then 1 else 0) + (if y = true then 1 else 0) := by
  cases x <;> cases y <;> rfl

lemma decB_xor {p : ℕ} (a b : ℕ) : (decB (a ^^^ b) : B p) = decB a + decB b := by
  funext j
  simp only [decB, Pi.add_apply, Nat.testBit_xor]
  exact bool_ite_add _ _

lemma decB_neg {p : ℕ} (b : ℕ) : -(decB b : B p) = decB b := by
  funext j
  simp only [Pi.neg_apply]
  exact neg_eq_of_add_eq_zero_left (zmod2_add_self _)

lemma decH_addH {p : ℕ} (c d : ℕ) : (decH (addH c d) : H p) = decH c + decH d := by
  have h1 : addH c d / 81 = (c / 81) ^^^ (d / 81) := by
    unfold addH; have := add3_lt (c % 81) (d % 81); omega
  have h2 : addH c d % 81 = add3 (c % 81) (d % 81) := by
    unfold addH; have := add3_lt (c % 81) (d % 81); omega
  refine Prod.ext ?_ ?_
  · simp only [decH, Prod.fst_add, h1, decB_xor]
  · simp only [decH, Prod.snd_add, h2, dec_add3]

lemma neg3_lt (a : ℕ) : neg3 a < 81 := add3_lt _ _

lemma decH_negH {p : ℕ} (c : ℕ) : (decH (negH c) : H p) = -decH c := by
  have h1 : negH c / 81 = c / 81 := by unfold negH; have := neg3_lt (c % 81); omega
  have h2 : negH c % 81 = neg3 (c % 81) := by unfold negH; have := neg3_lt (c % 81); omega
  refine Prod.ext ?_ ?_
  · simp only [decH, Prod.fst_neg, h1, decB_neg]
  · simp only [decH, Prod.snd_neg, h2, dec_neg3]

lemma decH_code {p : ℕ} {t b : ℕ} (ht : t < 81) : (decH (t + 81 * b) : H p) = (decB b, dec t) := by
  have h1 : (t + 81 * b) / 81 = b := by omega
  have h2 : (t + 81 * b) % 81 = t := by omega
  simp only [decH, h1, h2]

lemma decB_zero {p : ℕ} : (decB 0 : B p) = 0 := by funext j; simp [decB]

lemma decB_injOn {p : ℕ} {a b : ℕ} (ha : a < 2 ^ p) (hb : b < 2 ^ p)
    (h : (decB a : B p) = decB b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < p
  · have := congrFun h ⟨j, hj⟩
    simp only [decB] at this
    cases h1 : a.testBit j <;> cases h2 : b.testBit j <;> simp_all
  · have hpj : 2 ^ p ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]

lemma decB_surj {p : ℕ} (v : B p) : ∃ b < 2 ^ p, (decB b : B p) = v := by
  classical
  have hcard : ((Finset.range (2 ^ p)).image (fun b => (decB b : B p))).card =
      Fintype.card (B p) := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    · simp [Fintype.card_fun, ZMod.card]
    · intro a ha b hb e
      exact decB_injOn (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) e
  have huniv := Finset.eq_univ_of_card _ hcard
  have hv : v ∈ (Finset.range (2 ^ p)).image (fun b => (decB b : B p)) := by
    rw [huniv]; exact Finset.mem_univ v
  obtain ⟨b, hb, e⟩ := Finset.mem_image.1 hv
  exact ⟨b, Finset.mem_range.1 hb, e⟩

lemma decH_eq_zero {p : ℕ} {c : ℕ} (hc : c < 81 * 2 ^ p) (h : (decH c : H p) = 0) : c = 0 := by
  have hc' : c / 81 < 2 ^ p := by omega
  have h1 : c / 81 = 0 := decB_injOn (p := p) hc' (by positivity)
    (by rw [decB_zero]; exact congrArg Prod.fst h)
  have h2 : c % 81 = 0 := dec_eq_zero (by omega) (congrArg Prod.snd h)
  omega

/-- `S` is the table of subset sums of `pre`. -/
def Rep {p : ℕ} (N : ℕ) (S : Array Bool) (pre : Multiset (H p)) : Prop :=
  ∀ c < N, (S[c]! = true ↔ ∃ K ≤ pre, K.sum = (decH c : H p))

lemma sums_cons {p : ℕ} (x : H p) (pre : Multiset (H p)) (v : H p) :
    (∃ K ≤ x ::ₘ pre, K.sum = v) ↔ (∃ K ≤ pre, K.sum = v) ∨ (∃ K ≤ pre, K.sum = v - x) := by
  classical
  constructor
  · rintro ⟨K, hK, hs⟩
    by_cases hx : x ∈ K
    · right
      rw [← Multiset.cons_erase hx] at hK hs
      refine ⟨K.erase x, (Multiset.cons_le_cons_iff _).1 hK, ?_⟩
      rw [Multiset.sum_cons] at hs
      rw [← hs]; abel
    · left
      exact ⟨K, (Multiset.le_cons_of_notMem hx).1 hK, hs⟩
  · rintro (⟨K, hK, hs⟩ | ⟨K, hK, hs⟩)
    · exact ⟨K, hK.trans (Multiset.le_cons_self _ _), hs⟩
    · refine ⟨x ::ₘ K, Multiset.cons_le_cons _ hK, ?_⟩
      rw [Multiset.sum_cons, hs]; abel

lemma xor_lt {p a b : ℕ} (ha : a < 2 ^ p) (hb : b < 2 ^ p) : a ^^^ b < 2 ^ p :=
  Nat.xor_lt_two_pow ha hb

theorem dfs_complete {p : ℕ} : ∀ (xs : List (ℕ × ℕ)) (S : Array Bool) (pre : Multiset (H p)),
    Rep (81 * 2 ^ p) S pre → (∀ x ∈ xs, x.1 < 81 ∧ x.2 < 2 ^ p) →
    ZSF (pre + ((xs.map (fun x => (decH (x.1 + 81 * x.2) : H p)) : List (H p)) :
      Multiset (H p))) →
    dfs p (81 * 2 ^ p) (xs.map Prod.fst) S = true := by
  intro xs
  induction xs with
  | nil => intro S pre _ _ _; simp [dfs]
  | cons x xs ih =>
    intro S pre hrep hxs hz
    obtain ⟨t, b⟩ := x
    obtain ⟨ht, hb⟩ := hxs (t, b) (by simp)
    set v : H p := decH (t + 81 * b) with hv
    simp only [List.map_cons, dfs, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      Bool.not_eq_true']
    refine ⟨b, hb, ?_, ?_⟩
    · -- the new term does not close a zero sum
      have hneg : negH (t + 81 * b) < 81 * 2 ^ p := by
        unfold negH; have := neg3_lt ((t + 81 * b) % 81)
        have : (t + 81 * b) / 81 = b := by omega
        rw [this]; nlinarith
      rw [Bool.eq_false_iff]
      intro hS
      obtain ⟨K, hK, hs⟩ := (hrep _ hneg).1 hS
      rw [decH_negH] at hs
      apply hz (v ::ₘ K)
      · simp only [List.map_cons, ← Multiset.cons_coe, Multiset.add_cons]
        exact Multiset.cons_le_cons _ (hK.trans (Multiset.le_add_right _ _))
      · simp
      · rw [Multiset.sum_cons, hs]; simp [v]
    · apply ih _ (v ::ₘ pre)
      · intro c hc
        have hlt : ∀ d < 81 * 2 ^ p, addH d (negH (t + 81 * b)) < 81 * 2 ^ p := by
          intro d hd
          have h1 : negH (t + 81 * b) / 81 = b := by
            unfold negH; have := neg3_lt ((t + 81 * b) % 81); omega
          have h2 : d / 81 < 2 ^ p := by omega
          have hb' : negH (t + 81 * b) / 81 < 2 ^ p := by rw [h1]; exact hb
          have h3 := xor_lt h2 hb'
          unfold addH
          have := add3_lt (d % 81) (negH (t + 81 * b) % 81)
          rw [h1] at h3 ⊢
          nlinarith
        rw [getElem!_pos _ c (by simpa using hc), Array.getElem_ofFn, Bool.or_eq_true,
          hrep c hc, hrep _ (hlt c hc), sums_cons, decH_addH, decH_negH, ← sub_eq_add_neg]
      · intro y hy; exact hxs y (by simp [hy])
      · have : v ::ₘ pre + ((xs.map (fun x => (decH (x.1 + 81 * x.2) : H p)) : List (H p)) :
            Multiset (H p)) = pre + (((t, b) :: xs).map
              (fun x => (decH (x.1 + 81 * x.2) : H p)) : List (H p)) := by
          simp only [v, List.map_cons, ← Multiset.cons_coe, Multiset.add_cons, Multiset.cons_add]
        rw [this]; exact hz

theorem exactExcl_sound {p : ℕ} {P : List ℕ} (h : exactExcl p P = true) :
    ¬ AtomT p (mdec P) := by
  classical
  simp only [exactExcl, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at h
  obtain ⟨hlt, hdfs⟩ := h
  rintro ⟨M, hM, hmap⟩
  obtain ⟨ml, rfl, hml⟩ := exists_list_of_map_snd (P.map dec) M hmap
  have hne : ml ≠ [] := by
    rintro rfl; exact hM.1 rfl
  -- zero-sum-free deletion
  have hsplit := List.dropLast_append_getLast hne
  have hz : ZSF ((ml.dropLast : List (H p)) : Multiset (H p)) := by
    have := hM.zsf_erase (x := ml.getLast hne) (by
      rw [Multiset.mem_coe]; exact List.getLast_mem hne)
    set a := ml.getLast hne with ha
    clear_value a
    have e1 : (ml : Multiset (H p)) = ((ml.dropLast ++ [a] : List (H p)) : Multiset (H p)) := by
      rw [hsplit]
    have e2 : ((ml.dropLast ++ [a] : List (H p)) : Multiset (H p)) = a ::ₘ ↑ml.dropLast :=
      Multiset.coe_eq_coe.2 (List.perm_append_singleton _ _)
    rw [e1, e2, Multiset.erase_cons_head] at this
    exact this
  set xs : List (ℕ × ℕ) := ml.dropLast.map
    (fun y => (enc y.2, Classical.choose (decB_surj y.1))) with hxs
  have hfst : xs.map Prod.fst = P.dropLast := by
    rw [hxs, List.map_map]
    have : ml.dropLast.map Prod.snd = P.dropLast.map dec := by
      have := congrArg List.dropLast hml
      simpa [List.map_dropLast] using this
    calc ml.dropLast.map (Prod.fst ∘ fun y => (enc y.2, Classical.choose (decB_surj y.1)))
        = (ml.dropLast.map Prod.snd).map enc := by rw [List.map_map]; rfl
      _ = P.dropLast := by
        rw [this, List.map_map]
        conv_rhs => rw [← List.map_id P.dropLast]
        apply List.map_congr_left
        intro c hc
        exact enc_dec (hlt c (List.dropLast_subset _ hc))
  have hdec : xs.map (fun x => (decH (x.1 + 81 * x.2) : H p)) = ml.dropLast := by
    rw [hxs, List.map_map]
    conv_rhs => rw [← List.map_id ml.dropLast]
    apply List.map_congr_left
    intro y _
    simp only [Function.comp, id]
    rw [decH_code (enc_lt _), (Classical.choose_spec (decB_surj y.1)).2, dec_enc]
  have hrep : Rep (81 * 2 ^ p) (initS (81 * 2 ^ p)) (0 : Multiset (H p)) := by
    intro c hc
    rw [initS, getElem!_pos _ c (by simpa using hc), Array.getElem_ofFn]
    simp only [beq_iff_eq, Multiset.le_zero, exists_eq_left, Multiset.sum_zero]
    constructor
    · rintro rfl
      show (0 : H p) = decH 0
      simp only [decH, Nat.zero_div, Nat.zero_mod, decB_zero, dec_zero]
      rfl
    · intro e; exact decH_eq_zero hc e.symm
  have := dfs_complete xs _ _ hrep
    (by
      intro x hx
      rw [hxs, List.mem_map] at hx
      obtain ⟨y, _, rfl⟩ := hx
      exact ⟨enc_lt _, (Classical.choose_spec (decB_surj y.1)).1⟩)
    (by rw [hdec, zero_add]; exact hz)
  rw [hfst] at this
  rw [this] at hdfs
  exact absurd hdfs (by decide)

end DavenportC6
