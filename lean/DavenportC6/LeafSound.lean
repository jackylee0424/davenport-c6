import DavenportC6.CensusSound
import DCheck.Leaf

/-!
# Soundness of the exclusion tests

* blocks: `blockOK_spec`; `exclBound_sound`, `exclLower_sound` (Lemma 2);
* labels: an atom with ternary list `P` gives binary labels `bl` such that every proper
  nonempty ternary-zero block has nonzero binary sum (`AtomT.labels`);
* parity: `parity_claim` (the product `∏ⱼ (1 + ℓⱼ)` has degree `≤ p`, so its sum over a
  family with even incidences is the family size) and `parityOK_sound`.
-/

namespace DavenportC6

open DCheck

/-! ### Masks -/

theorem subL_sublist {α : Type} : ∀ (l : List α) (z : ℕ), (subL l z).Sublist l
  | [], _ => by simp [subL]
  | a :: l, z => by
    unfold subL
    split_ifs
    · exact (subL_sublist l (z / 2)).cons₂ a
    · exact (subL_sublist l (z / 2)).cons a

theorem subL_perm {α : Type} : ∀ (l : List α) (z : ℕ), (subL l z ++ subLc l z).Perm l
  | [], _ => by simp [subL, subLc]
  | a :: l, z => by
    unfold subL subLc
    split_ifs
    · exact (subL_perm l (z / 2)).cons a
    · exact List.perm_middle.trans ((subL_perm l (z / 2)).cons a)

theorem subL_map {α β : Type} (f : α → β) : ∀ (l : List α) (z : ℕ),
    subL (l.map f) z = (subL l z).map f
  | [], _ => by simp [subL]
  | a :: l, z => by
    simp only [List.map_cons, subL]
    split_ifs <;> simp [subL_map f l]

theorem subL_sum_eq {M : Type} [AddCommMonoid M] : ∀ (l : List M) (z : ℕ),
    (subL l z).sum = ∑ i ∈ Finset.range l.length, if z.testBit i then l.getD i 0 else 0
  | [], _ => by simp [subL]
  | a :: l, z => by
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.testBit_zero]
    have h : ∀ i, z.testBit (i + 1) = (z / 2).testBit i := fun i => by
      rw [Nat.testBit_div_two]
    simp only [h, ← subL_sum_eq l (z / 2)]
    rw [show subL (a :: l) z = if z % 2 = 1 then a :: subL l (z / 2) else subL l (z / 2) from rfl]
    by_cases hz : z % 2 = 1
    · simp [hz, add_comm]
    · simp [hz]

/-- Decoded multiset of a code list. -/
def mdec (P : List ℕ) : Multiset V := ((P.map dec : List V) : Multiset V)

theorem mdec_append (P Q : List ℕ) : mdec (P ++ Q) = mdec P + mdec Q := by
  simp [mdec]

theorem mdec_card (P : List ℕ) : (mdec P).card = P.length := by simp [mdec]

theorem blockOK_spec {P : List ℕ} {z : ℕ} (h : blockOK P z = true) :
    mdec (subL P z) ≤ mdec P ∧ mdec (subL P z) ≠ 0 ∧ mdec (subL P z) ≠ mdec P ∧
      (mdec (subL P z)).sum = 0 ∧ mdec P - mdec (subL P z) = mdec (subLc P z) ∧
      subL P z ≠ [] ∧ (subL P z).length < P.length := by
  simp only [blockOK, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hne, hlt⟩, hs⟩ := h
  have hsplit : mdec P = mdec (subL P z) + mdec (subLc P z) := by
    rw [← mdec_append]; exact Quotient.sound ((subL_perm P z).map dec).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, hne, hlt⟩
  · exact Multiset.coe_le.2 ((subL_sublist P z).map dec).subperm
  · simpa [mdec] using hne
  · intro e
    have := congrArg Multiset.card e
    rw [mdec_card, mdec_card] at this
    omega
  · rw [mdec, ← dec_sum3, hs, dec_zero]
  · rw [hsplit, add_tsub_cancel_left]

theorem exclBound_sound {q d : ℕ} (hd : ZSFBound (H q) d) {P : List ℕ} {zs : List ℕ}
    (h : exclBound d P zs = true) : ¬ AtomT (q + 1) (mdec P) := by
  intro ha
  simp only [exclBound, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨z, _, hz, hlen⟩ := h
  obtain ⟨hle, h0, hne, hs, hrest, -, -⟩ := blockOK_spec hz
  have h1 := ha.block_card hd hle h0 hne hs
  have hc := congrArg Multiset.card hrest
  rw [Multiset.card_sub hle] at hc
  have h2 := Multiset.card_le_card hle
  simp only [mdec_card] at h1 hc h2
  omega

theorem exclLower_sound {q : ℕ} {lower : List ℕ → Bool}
    (hl : ∀ Q, lower Q = true → ¬ AtomT q (mdec Q)) {P : List ℕ} {zs : List ℕ}
    (h : exclLower lower P zs = true) : ¬ AtomT (q + 1) (mdec P) := by
  intro ha
  simp only [exclLower, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨z, _, hz, hlow⟩ := h
  obtain ⟨hle, h0, hne, hs, hrest, -, -⟩ := blockOK_spec hz
  have := ha.contract hle h0 hne hs
  rw [hrest] at this
  exact hl _ hlow this

/-! ### Labels -/

theorem exists_list_of_map_snd {p : ℕ} : ∀ (P : List V) (M : Multiset (H p)),
    M.map Prod.snd = (P : Multiset V) → ∃ ml : List (H p), (ml : Multiset (H p)) = M ∧
      ml.map Prod.snd = P
  | [], M, h => ⟨[], by simp at h; simp [h], rfl⟩
  | v :: P, M, h => by
    classical
    have hv : v ∈ M.map Prod.snd := by rw [h]; simp
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hv
    have hM : M = x ::ₘ M.erase x := (Multiset.cons_erase hx).symm
    have h2 : (M.erase x).map Prod.snd = (P : Multiset V) := by
      rw [hM, Multiset.map_cons, ← Multiset.cons_coe] at h
      exact (Multiset.cons_inj_right _).1 h
    obtain ⟨ml, hml, hmap⟩ := exists_list_of_map_snd P (M.erase x) h2
    exact ⟨x :: ml, by rw [← Multiset.cons_coe, hml, ← hM], by simp [hmap]⟩

theorem AtomT.labels {p : ℕ} {P : List V} (h : AtomT p (P : Multiset V)) :
    ∃ bl : List (B p), bl.length = P.length ∧ ∀ z, subL P z ≠ [] →
      (subL P z).length < P.length → ((subL P z : List V) : Multiset V).sum = 0 →
      (subL bl z).sum ≠ 0 := by
  obtain ⟨M, hM, hmap⟩ := h
  obtain ⟨ml, rfl, hml⟩ := exists_list_of_map_snd P M hmap
  refine ⟨ml.map Prod.fst, by rw [List.length_map, ← hml, List.length_map], ?_⟩
  intro z hne hlt hs
  have hsnd : (subL ml z).map Prod.snd = subL P z := by rw [← subL_map, hml]
  have hfst : (subL ml z).map Prod.fst = subL (ml.map Prod.fst) z := by rw [subL_map]
  have hle : ((subL ml z : List (H p)) : Multiset (H p)) ≤ ml :=
    Multiset.coe_le.2 (subL_sublist ml z).subperm
  have hN0 : ((subL ml z : List (H p)) : Multiset (H p)) ≠ 0 := by
    intro e
    apply hne
    rw [← hsnd, (Multiset.coe_eq_zero _).1 e, List.map_nil]
  have hNM : ((subL ml z : List (H p)) : Multiset (H p)) ≠ ml := by
    intro e
    have := congrArg Multiset.card e
    simp only [Multiset.coe_card] at this
    rw [← hsnd, ← hml, List.length_map, List.length_map, this] at hlt
    omega
  have hsum := hM.2.2 _ hle hN0 hNM
  intro hb
  apply hsum
  refine Prod.ext ?_ ?_
  · rw [multiset_sum_fst, Multiset.map_coe, hfst, Multiset.sum_coe, hb]; rfl
  · rw [multiset_sum_snd, Multiset.map_coe, hsnd]; exact hs

/-! ### Parity -/

theorem list_sum_map_finset_sum {β : Type} [AddCommMonoid β] (W : List ℕ) (s : Finset ℕ)
    (c : ℕ → ℕ → β) :
    (W.map (fun z => ∑ i ∈ s, c i z)).sum = ∑ i ∈ s, (W.map (c i)).sum := by
  induction W with
  | nil => simp
  | cons z W ih => simp [ih, Finset.sum_add_distrib]

theorem list_sum_map_ite (W : List ℕ) (i : ℕ) (c : ZMod 2) (A : ℕ → ZMod 2) :
    (W.map (fun z => if z.testBit i then c * A z else 0)).sum =
      c * ((W.filter (fun z => z.testBit i)).map A).sum := by
  induction W with
  | nil => simp
  | cons z W ih =>
    rw [List.filter_cons]
    by_cases hz : z.testBit i <;> simp [hz, ih, mul_add]

theorem even_cast_zero {m : ℕ} (h : Even m) : (m : ZMod 2) = 0 :=
  (ZMod.natCast_eq_zero_iff_even).2 h

theorem parity_claim (n : ℕ) : ∀ (k : ℕ) (W : List ℕ),
    (∀ t : List ℕ, t ≠ [] → t.length ≤ k → (∀ i ∈ t, i < n) →
      Even (W.countP (fun z => t.all (fun i => z.testBit i)))) →
    ∀ f : Fin k → ℕ → ZMod 2,
      (W.map (fun z => ∏ j : Fin k,
        (1 + ∑ i ∈ Finset.range n, if z.testBit i then f j i else 0))).sum = (W.length : ZMod 2) := by
  intro k
  induction k with
  | zero =>
    intro W _ f
    simp
  | succ k ih =>
    intro W hinc f
    set A : ℕ → ZMod 2 := fun z => ∏ j : Fin k,
      (1 + ∑ i ∈ Finset.range n, if z.testBit i then f (Fin.castSucc j) i else 0) with hA
    have step : ∀ z, (∏ j : Fin (k + 1),
        (1 + ∑ i ∈ Finset.range n, if z.testBit i then f j i else 0)) =
        A z + ∑ i ∈ Finset.range n, (if z.testBit i then f (Fin.last k) i * A z else 0) := by
      intro z
      rw [Fin.prod_univ_castSucc, mul_add, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      split_ifs <;> ring
    simp only [step]
    rw [List.sum_map_add, list_sum_map_finset_sum]
    have h1 : (W.map A).sum = (W.length : ZMod 2) :=
      ih W (fun t ht hl hi => hinc t ht (by omega) hi) (fun j => f (Fin.castSucc j))
    rw [h1]
    have h2 : ∀ i ∈ Finset.range n,
        (W.map (fun z => if z.testBit i then f (Fin.last k) i * A z else 0)).sum = 0 := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [list_sum_map_ite]
      have hW : ∀ t : List ℕ, t ≠ [] → t.length ≤ k → (∀ j ∈ t, j < n) →
          Even ((W.filter (fun z => z.testBit i)).countP
            (fun z => t.all (fun j => z.testBit j))) := by
        intro t ht hl hj
        rw [List.countP_filter]
        have := hinc (i :: t) (by simp) (by simp; omega)
          (by intro j hj'; rcases List.mem_cons.1 hj' with rfl | hj'; exact hi; exact hj j hj')
        convert this using 2
        funext z
        simp [Bool.and_comm]
      rw [ih _ hW (fun j => f (Fin.castSucc j)), ← List.countP_eq_length_filter]
      have := hinc [i] (by simp) (by simp) (by simpa using hi)
      simp only [List.all_cons, List.all_nil, Bool.and_true] at this
      rw [even_cast_zero this, mul_zero]
    rw [Finset.sum_eq_zero h2, add_zero]

theorem parity_main {p : ℕ} (bl : List (B p)) (W : List ℕ)
    (hW : ∀ z ∈ W, (subL bl z).sum ≠ 0)
    (hinc : ∀ t : List ℕ, t ≠ [] → t.length ≤ p → (∀ i ∈ t, i < bl.length) →
      Even (W.countP (fun z => t.all (fun i => z.testBit i)))) : Even W.length := by
  have hc := parity_claim bl.length p W hinc (fun j i => (bl.getD i 0) j)
  have hzero : ∀ z ∈ W, (∏ j : Fin p, (1 + ∑ i ∈ Finset.range bl.length,
      if z.testBit i then (bl.getD i 0) j else 0)) = 0 := by
    intro z hz
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (hW z hz)
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    have e : (∑ i ∈ Finset.range bl.length, if z.testBit i then (bl.getD i 0) j else 0) =
        (subL bl z).sum j := by
      rw [subL_sum_eq, Finset.sum_apply]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      split_ifs <;> rfl
    rw [e]
    rcases zmod2_cases ((subL bl z).sum j) with h0 | h1
    · exact absurd h0 hj
    · rw [h1]; rfl
  rw [List.map_congr_left hzero] at hc
  simp only [List.map_const', List.sum_replicate, smul_zero] at hc
  exact (ZMod.natCast_eq_zero_iff_even).1 hc.symm

theorem tuplesAll_sound (n : ℕ) (f : List ℕ → Bool) : ∀ (k : ℕ) (acc : List ℕ),
    tuplesAll n f k acc = true → ∀ t : List ℕ, t.length = k → (∀ i ∈ t, i < n) →
      f (t ++ acc) = true := by
  intro k
  induction k with
  | zero =>
    intro acc h t ht _
    rw [List.length_eq_zero_iff.1 ht]; simpa [tuplesAll] using h
  | succ k ih =>
    intro acc h t ht hi
    rcases List.eq_nil_or_concat t with rfl | ⟨t', i, rfl⟩
    · simp at ht
    · simp only [tuplesAll, List.all_eq_true, List.mem_range] at h
      have hi' : i < n := hi i (by simp)
      have := ih (i :: acc) (h i hi') t' (by simpa using ht)
        (fun j hj => hi j (by simp [hj]))
      simpa using this

theorem parityOK_sound {p : ℕ} {P W : List ℕ} (h : parityOK p P W = true) :
    ¬ AtomT p (mdec P) := by
  intro ha
  simp only [parityOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨hodd, hblk⟩, htup⟩ := h
  obtain ⟨bl, hbl, hlab⟩ := AtomT.labels (P := P.map dec) ha
  rw [List.length_map] at hbl
  have hW : ∀ z ∈ W, (subL bl z).sum ≠ 0 := by
    intro z hz
    obtain ⟨-, -, -, hs, -, hne, hlt⟩ := blockOK_spec (hblk z hz)
    refine hlab z ?_ ?_ ?_
    · rw [subL_map]; simpa using hne
    · rw [subL_map, List.length_map, List.length_map]; exact hlt
    · rw [subL_map]; exact hs
  have hinc : ∀ t : List ℕ, t ≠ [] → t.length ≤ p → (∀ i ∈ t, i < bl.length) →
      Even (W.countP (fun z => t.all (fun i => z.testBit i))) := by
    intro t ht hl hi
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil t ht
    set t' := t ++ List.replicate (p - t.length) x with ht'
    have := tuplesAll_sound _ _ p [] htup t' (by simp [ht']; omega)
      (by
        intro i hi'
        rw [ht', List.mem_append] at hi'
        rcases hi' with hi' | hi'
        · rw [← hbl]; exact hi i hi'
        · rw [List.eq_of_mem_replicate hi', ← hbl]; exact hi x hx)
    rw [List.append_nil] at this
    have hall : ∀ z : ℕ, t'.all (fun i => z.testBit i) = t.all (fun i => z.testBit i) := by
      intro z
      rw [ht', List.all_append]
      cases hz : t.all (fun i => z.testBit i)
      · rfl
      · simp only [Bool.true_and, List.all_eq_true]
        intro i hi'
        rw [List.eq_of_mem_replicate hi']
        exact List.all_eq_true.1 hz x hx
    simp only [hall] at this
    exact Nat.even_iff.2 (by simpa using this)
  have := parity_main bl W hW hinc
  rw [Nat.even_iff] at this
  omega

end DavenportC6
