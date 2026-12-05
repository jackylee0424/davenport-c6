import DavenportC6.GuidedDfs2
import DavenportC6.SymBreak
import DavenportC6.CatalogSound

/-!
# Soundness of the guided exact search

`guidedExcl_sound : guidedExcl p colMon P = true → ¬ AtomT p (mdec P)`.

An atom gives a zero-sum-free labelling of the deletion; an automorphism of `F₂ᵖ` puts it
in normal form (`exists_canon`), which preserves zero-sum-freeness; every usable zero block
then has a nonzero binary sum, so every stored row has value `0` (`row_value_zero`), and the
search finds the labelling (`dfsG_complete`).
-/

namespace DavenportC6

open DCheck

variable {p : ℕ}

/-- A code for each label. -/
noncomputable def codeOf (v : B p) : ℕ := Classical.choose (decB_surj v)

theorem codeOf_spec (v : B p) : codeOf v < 2 ^ p ∧ decB (codeOf v) = v :=
  Classical.choose_spec (decB_surj v)

theorem decB_two_pow {r : ℕ} (hr : r < p) : (decB (2 ^ r) : B p) = Pi.single ⟨r, hr⟩ 1 := by
  funext j
  simp only [decB, Nat.testBit_two_pow, Pi.single_apply]
  by_cases h : r = j
  · subst h; simp
  · have : j ≠ ⟨r, hr⟩ := fun e => h (by rw [e])
    simp [h, this]

theorem code_lt_of_InE {r : ℕ} {v : B p} (hv : InE r v) : codeOf v < 2 ^ r := by
  obtain ⟨hlt, hdec⟩ := codeOf_spec v
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  by_cases hjp : j < p
  · have := hv ⟨j, hjp⟩ hj
    rw [← hdec] at this
    simp only [decB] at this
    by_contra hc
    rw [Bool.not_eq_false] at hc
    rw [if_pos hc] at this
    exact absurd this (by decide)
  · exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num)
      (by omega)))

theorem canon_codes : ∀ (vs : List (B p)) (r : ℕ), canonAux r vs →
    CanonCodes r (vs.map codeOf)
  | [], _, _ => trivial
  | v :: vs, r, h => by
    rcases h with ⟨hv, hrest⟩ | ⟨hr, rfl, hrest⟩
    · have hlt := code_lt_of_InE hv
      refine ⟨le_of_lt hlt, ?_⟩
      rw [if_neg (by omega)]
      exact canon_codes vs r hrest
    · have hc : codeOf (Pi.single (⟨r, hr⟩ : Fin p) (1 : ZMod 2)) = 2 ^ r := by
        obtain ⟨hlt, hdec⟩ := codeOf_spec (Pi.single (⟨r, hr⟩ : Fin p) (1 : ZMod 2))
        exact decB_injOn hlt (Nat.pow_lt_pow_right (by norm_num) hr) (by rw [hdec, decB_two_pow hr])
      refine ⟨by simp [hc], ?_⟩
      simp only [List.map_cons, hc, if_true]
      exact canon_codes vs (r + 1) hrest

theorem initS_rep : Rep (81 * 2 ^ p) (initS (81 * 2 ^ p)) (0 : Multiset (H p)) := by
  intro c hc
  rw [initS, getElem!_pos _ c (by simpa using hc), Array.getElem_ofFn]
  simp only [beq_iff_eq, Multiset.le_zero, exists_eq_left, Multiset.sum_zero]
  constructor
  · rintro rfl
    show (0 : H p) = decH 0
    simp only [decH, Nat.zero_div, Nat.zero_mod, decB_zero, dec_zero]
    rfl
  · intro e; exact decH_eq_zero hc e.symm

theorem subL_eq_nil_of_zero {α : Type} : ∀ (l : List α), subL l 0 = []
  | [] => rfl
  | _ :: l => by simp [subL, subL_eq_nil_of_zero l]

/-- A nonzero mask below `2^|l|` selects something. -/
theorem subL_ne_nil {α : Type} : ∀ (l : List α) (z : ℕ), z ≠ 0 → z < 2 ^ l.length → subL l z ≠ []
  | [], z, hz, h => by simp at h; omega
  | a :: l, z, hz, h => by
    unfold subL
    split_ifs with hodd
    · simp
    · apply subL_ne_nil l (z / 2) (by omega)
      simp only [List.length_cons, pow_succ] at h
      omega

theorem guidedExclZ_sound {colMon : Array ℕ} {P : List ℕ} {zs : List ℕ}
    (h : guidedExclZ p colMon P zs = true) : ¬ AtomT p (mdec P) := by
  classical
  unfold guidedExclZ at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hlt, hsize⟩, htab⟩, hdfs⟩ := h
  set n := P.length - 1 with hn
  set N := blockOff p n with hNdef
  simp only [colTableOK, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, beq_iff_eq] at htab
  obtain ⟨htab1, htab2⟩ := htab
  rintro ⟨M, hM, hmap⟩
  obtain ⟨ml, rfl, hml⟩ := exists_list_of_map_snd (P.map dec) M hmap
  have hne : ml ≠ [] := by rintro rfl; exact hM.1 rfl
  have hlenml : ml.length = P.length := by rw [← List.length_map (f := Prod.snd), hml, List.length_map]
  -- zero-sum-free deletion
  have hz : ZSF ((ml.dropLast : List (H p)) : Multiset (H p)) := by
    have := hM.zsf_erase (x := ml.getLast hne) (by
      rw [Multiset.mem_coe]; exact List.getLast_mem hne)
    have hsplit := List.dropLast_append_getLast hne
    set a := ml.getLast hne with ha
    clear_value a
    have e1 : (ml : Multiset (H p)) = ((ml.dropLast ++ [a] : List (H p)) : Multiset (H p)) := by
      rw [hsplit]
    have e2 : ((ml.dropLast ++ [a] : List (H p)) : Multiset (H p)) = a ::ₘ ↑ml.dropLast :=
      Multiset.coe_eq_coe.2 (List.perm_append_singleton _ _)
    rw [e1, e2, Multiset.erase_cons_head] at this
    exact this
  -- normal form
  obtain ⟨g, -, hcanon⟩ := exists_canon (ml.dropLast.map Prod.fst) 0 (AddEquiv.refl _)
  obtain ⟨ml2, hml2⟩ : ∃ l, l = ml.dropLast.map (fun y => (g y.1, y.2)) := ⟨_, rfl⟩
  have hz2 : ZSF ((ml2 : List (H p)) : Multiset (H p)) := by
    let φ : H p →+ H p := AddMonoidHom.prodMap g.toAddMonoidHom (AddMonoidHom.id V)
    have hφ : Function.Injective φ := fun x y (e : φ x = φ y) =>
      Prod.ext (g.injective (by simpa [φ] using congrArg Prod.fst e))
        (by simpa [φ] using congrArg Prod.snd e)
    have := hz.map hφ
    rw [Multiset.map_coe] at this
    rw [hml2]
    convert this using 2
  have hlen2 : ml2.length = n := by simp [hml2, hlenml, hn]
  have hsnd2 : ml2.map Prod.snd = (P.map dec).dropLast := by
    rw [hml2, List.map_map, ← hml, List.map_dropLast]; rfl
  have hfst2 : ml2.map Prod.fst = (ml.dropLast.map Prod.fst).map (fun x => g ((AddEquiv.refl (B p)) x)) := by
    rw [hml2, List.map_map, List.map_map]; rfl
  -- codes
  obtain ⟨xs, hxs⟩ : ∃ xs : List (ℕ × ℕ), xs = ml2.map (fun y => (enc y.2, codeOf y.1)) := ⟨_, rfl⟩
  have hfst : xs.map Prod.fst = P.dropLast := by
    have h1 : xs.map Prod.fst = (ml2.map Prod.snd).map enc := by
      rw [hxs, List.map_map, List.map_map]; rfl
    rw [h1, hsnd2, ← List.map_dropLast, List.map_map]
    conv_rhs => rw [← List.map_id P.dropLast]
    apply List.map_congr_left
    intro c hc
    exact enc_dec (hlt c (List.dropLast_subset _ hc))
  have hdecH : xs.map (fun x => (decH (x.1 + 81 * x.2) : H p)) = ml2 := by
    rw [hxs, List.map_map]
    conv_rhs => rw [← List.map_id ml2]
    apply List.map_congr_left
    intro y _
    simp only [Function.comp, id]
    rw [decH_code (enc_lt _), (codeOf_spec y.1).2, dec_enc]
  have hcanonC : CanonCodes 0 (xs.map Prod.snd) := by
    have := canon_codes _ 0 hcanon
    have h1 : xs.map Prod.snd = (ml2.map Prod.fst).map codeOf := by
      rw [hxs, List.map_map, List.map_map]; rfl
    rw [h1, hfst2]
    exact this
  -- the labels as a function
  let bf : ℕ → B p := fun i => (ml2.map Prod.fst).getD i 0
  have hPlen : P.length = n + 1 := by
    have : 0 < P.length := by rw [← hlenml]; exact List.length_pos_of_ne_nil hne
    omega
  -- every usable mask has a nonzero binary sum
  have hker : ∀ z, rowUsable n P z = true → kerInd bf (toFS n z) = 0 := by
    intro z hzu
    simp only [rowUsable, Bool.and_eq_true, decide_eq_true_eq] at hzu
    obtain ⟨hzn, hblk⟩ := hzu
    obtain ⟨-, -, -, hs, -, hnil, -⟩ := blockOK_spec hblk
    have hz0 : z ≠ 0 := by rintro rfl; exact hnil (subL_eq_nil_of_zero P)
    have hfstsum : (((subL ml2 z : List (H p)) : Multiset (H p)).map Prod.fst).sum =
        labSum bf (toFS n z) := by
      rw [Multiset.map_coe, Multiset.sum_coe, ← subL_map, subL_sum_eq, List.length_map, hlen2]
      unfold labSum toFS bitsBelow
      rw [List.toFinset_filter, List.toFinset_range, Finset.sum_filter]
    have hsndsum : (((subL ml2 z : List (H p)) : Multiset (H p)).map Prod.snd).sum = 0 := by
      rw [Multiset.map_coe, Multiset.sum_coe, ← subL_map, hsnd2, subL_sum_eq]
      have hs' : ((subL (P.map dec) z : List V) : Multiset V).sum = 0 := by
        rw [subL_map]; exact hs
      rw [Multiset.sum_coe, subL_sum_eq, List.length_map, hPlen, Finset.sum_range_succ] at hs'
      have hzbit : z.testBit n = false := Nat.testBit_eq_false_of_lt hzn
      rw [hzbit] at hs'
      simp only [Bool.false_eq_true, if_false, add_zero] at hs'
      rw [List.length_dropLast, List.length_map, hPlen, Nat.add_sub_cancel]
      refine Eq.trans (Finset.sum_congr rfl (fun i hi => ?_)) hs'
      rw [Finset.mem_range] at hi
      by_cases hb : z.testBit i
      · simp only [hb, if_true]
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_dropLast]
        rw [if_pos (by simp [hPlen]; omega)]
      · simp only [hb]; rfl
    unfold kerInd
    rw [if_neg]
    intro hsum
    apply hz2 ((subL ml2 z : List (H p)) : Multiset (H p))
      (Multiset.coe_le.2 (subL_sublist ml2 z).subperm)
    · rw [Ne, Multiset.coe_eq_zero]
      exact subL_ne_nil ml2 z hz0 (by rw [hlen2]; exact hzn)
    · refine Prod.ext ?_ ?_
      · rw [multiset_sum_fst, hfstsum, hsum]; rfl
      · rw [multiset_sum_snd, hsndsum]; rfl
  -- the column table
  have hsubn : ∀ z S, S ∈ subsUpTo p (bitsBelow n z) → S ∈ subsUpTo p (List.range n) := by
    intro z S hS
    rw [mem_subsUpTo] at hS ⊢
    exact ⟨hS.1.trans (bitsBelow_sublist n z), hS.2⟩
  have hcm : ∀ z, rowUsable n P z = true →
      ∀ S ∈ subsUpTo p (bitsBelow n z), colMon[colOf p S]? = some (maskOfList S) :=
    fun z _ S hS => (htab1 S (hsubn z S hS)).2
  have hcolN : ∀ z, rowUsable n P z = true → ∀ S ∈ subsUpTo p (bitsBelow n z), colOf p S < N :=
    fun z _ S hS => (htab1 S (hsubn z S hS)).1
  have hblock : ∀ k ≤ n, ∀ c < blockOff p k, colMon.getD c 0 < 2 ^ k :=
    fun k hk c hc => htab2 k (by omega) c hc
  -- every grouped row is a sum of vectors of usable masks
  have hspan := backSub_span (elim_span p n N P zs) N
  have hrows : ∀ k row, row ∈ (groupRows n N colMon (backSub N (elim p n N P zs))).getD k [] →
      bsum (N + 1) (fun c => mobC bf (toFS n (colMon.getD c 0))) row = 0 := by
    intro k row hrow
    obtain ⟨i, rfl⟩ := mem_groupRows hrow
    exact row_value_zero bf n N P colMon (hspan i) hcm hcolN hker (N + 1) (Nat.le_succ N)
  -- run the completeness theorem
  have hxlen : xs.length = n := by rw [hxs, List.length_map, hlen2]
  have hcomp := dfsG_complete n N colMon _ bf le_rfl hblock hrows xs 0 _ 0 #[]
    (fillCoefs n colMon #[] 0 (blockOff p 0) (Array.replicate N 0)) 0 initS_rep rfl
    (by omega) (by intro i hi; simp at hi)
    (by
      intro i hi
      have hi2 : i < ml2.length := by rw [hxs, List.length_map] at hi; exact hi
      simp only [hxs, List.getElem_map, Nat.zero_add]
      rw [(codeOf_spec _).2]
      simp [bf, List.getD_eq_getElem?_getD, hi2])
    (by
      intro x hx
      rw [hxs, List.mem_map] at hx
      obtain ⟨y, _, rfl⟩ := hx
      exact ⟨enc_lt _, (codeOf_spec _).1⟩)
    hcanonC
    (by
      intro c hc
      rw [fillCoefs_getD, if_pos ⟨Nat.zero_le _, hc, by
        simp only [Array.size_replicate]
        exact lt_of_lt_of_le hc (blockOff_mono' p (Nat.zero_le n))⟩])
    (by rw [fillCoefs_size, Array.size_replicate])
    (by rw [hdecH, zero_add]; exact hz2)
  rw [hfst] at hcomp
  rw [hcomp] at hdfs
  exact absurd hdfs (by decide)

theorem guidedExcl_sound {colMon : Array ℕ} {P : List ℕ} (h : guidedExcl p colMon P = true) :
    ¬ AtomT p (mdec P) := guidedExclZ_sound h

theorem guidedExclG_sound {colMon : Array ℕ} {P : List ℕ} (h : guidedExclG p colMon P = true) :
    ¬ AtomT p (mdec P) := by
  unfold guidedExclG at h
  simp only [Bool.and_eq_true] at h
  have hQ := guidedExcl_sound h.2
  have he : mdec (greedyOrder P) = mdec P := by
    have := congrArg (Multiset.map dec) (sameCodes_sound h.1)
    simpa [mdec] using this
  rwa [he] at hQ

end DavenportC6
