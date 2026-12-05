import DavenportC6.Decode
import DCheck.Census

/-!
# Soundness of the census

* `PCap S`: `S ∪ {0}` is a cap (no three collinear points), `0 ∉ S`.
* `noShort_pcap`: a multiset without zero blocks of size `≤ 3` has a pointed-cap support and
  multiplicities `≤ 2`.
* `orbit_complete`: if `closureOK levels` then every pointed cap is `GL₄(F₃)`-equivalent to a
  representative of its size (WLOG normalisation).
* `presentations_sound`: if moreover `presentationsOK levels L leaf`, every ternary multiset
  of length `L`, total `0`, without zero blocks of size `≤ 3`, is `GL₄(F₃)`-equivalent to a
  list `P` with `leaf P = true`.
-/

namespace DavenportC6

open DCheck

/-! ### Pointed caps -/

/-- `S ∪ {0}` is a cap of `F₃⁴` and `0 ∉ S`. -/
def PCap (S : Finset V) : Prop :=
  (0 : V) ∉ S ∧ (∀ x ∈ S, -x ∉ S) ∧
    ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → y ≠ z → x ≠ z → x + y + z ≠ 0

theorem PCap.mono {S S' : Finset V} (h : PCap S) (hs : S' ⊆ S) : PCap S' :=
  ⟨fun h0 => h.1 (hs h0), fun x hx hn => h.2.1 x (hs hx) (hs hn),
    fun x hx y hy z hz => h.2.2 x (hs hx) y (hs hy) z (hs hz)⟩

theorem PCap.image {S : Finset V} (h : PCap S) (g : V ≃+ V) : PCap (S.image g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    obtain ⟨x, hx, hgx⟩ := Finset.mem_image.1 h0
    have : x = 0 := g.injective (by rw [hgx, map_zero])
    exact h.1 (this ▸ hx)
  · intro y hy hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨x', hx', hgx'⟩ := Finset.mem_image.1 hn
    have : x' = -x := g.injective (by rw [hgx', map_neg])
    exact h.2.1 x hx (this ▸ hx')
  · intro a ha b hb c hc hab hbc hac hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hc
    refine h.2.2 x hx y hy z hz (fun e => hab (by rw [e])) (fun e => hbc (by rw [e]))
      (fun e => hac (by rw [e])) (g.injective ?_)
    rw [map_add, map_add, hs, map_zero]

lemma three_smul_V (x : V) : x + x + x = 0 := by
  funext k; simp only [Pi.add_apply, Pi.zero_apply]
  linear_combination (x k) * three_eq_zero

lemma ne_neg_of_ne_zero {x : V} (hx : x ≠ 0) : x ≠ -x := by
  intro e
  apply hx
  have h2 : x + x = 0 := by
    calc x + x = x + -x := by rw [← e]
      _ = 0 := add_neg_cancel x
  have := three_smul_V x
  rw [h2, zero_add] at this
  exact this

/-- No zero block of size `≤ 3`: multiplicities `≤ 2`, support a pointed cap. -/
theorem noShort_pcap {T : Multiset V} (h : NoShortZero T 3) :
    PCap T.toFinset ∧ ∀ x, T.count x ≤ 2 := by
  classical
  have h0 : (0 : V) ∉ T := fun h0 =>
    h {0} (Multiset.singleton_le.2 h0) (by simp) (by simp) (by simp)
  have hnd : ∀ l : List V, l.Nodup → (∀ a ∈ l, a ∈ T) → (l : Multiset V) ≤ T := by
    intro l hl hs
    exact (Multiset.le_iff_subset (Multiset.coe_nodup.2 hl)).2 (fun a ha => hs a ha)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Multiset.mem_toFinset]; exact h0
  · intro x hx hn
    rw [Multiset.mem_toFinset] at hx hn
    have hx0 : x ≠ 0 := fun e => h0 (e ▸ hx)
    have hne := ne_neg_of_ne_zero hx0
    have hle := hnd [x, -x] (by simp [hne]) (by simp [hx, hn])
    exact h _ hle (by simp) (by simp) (by simp)
  · intro x hx y hy z hz hxy hyz hxz hs
    rw [Multiset.mem_toFinset] at hx hy hz
    have hle := hnd [x, y, z] (by simp [hxy, hyz, hxz]) (by simp [hx, hy, hz])
    exact h _ hle (by simp) (by simp) (by simpa [add_assoc] using hs)
  · intro x
    by_contra hc
    have hle : Multiset.replicate 3 x ≤ T :=
      Multiset.le_count_iff_replicate_le.1 (by omega)
    refine h _ hle (by simp) (by simp) ?_
    rw [Multiset.sum_replicate, show (3 : ℕ) • x = x + x + x by abel]
    exact three_smul_V x


/-! ### The trusted list functions -/

theorem testBit_maskOf (l : List ℕ) (c : ℕ) : (maskOf l).testBit c = true ↔ c ∈ l := by
  induction l with
  | nil => simp [maskOf]
  | cons a l ih =>
    simp only [maskOf, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow,
      decide_eq_true_eq, List.mem_cons]
    tauto

theorem memM_maskOf (l : List ℕ) (c : ℕ) : memM (maskOf l) c = true ↔ c ∈ l :=
  testBit_maskOf l c

theorem wellFormed_spec : ∀ l : List ℕ, wellFormed l = true →
    (∀ c ∈ l, c < 81) ∧ l.Pairwise (· < ·)
  | [], _ => by simp
  | [a], h => by simpa [wellFormed] using h
  | a :: b :: l, h => by
    simp only [wellFormed, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := wellFormed_spec (b :: l) h.2
    refine ⟨?_, ?_⟩
    · intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · have := h1 b (by simp); omega
      · exact h1 c hc
    · refine List.Pairwise.cons ?_ h2
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact h.1
      · exact lt_trans h.1 (List.rel_of_pairwise_cons h2 hc)

theorem wellFormed_nodup {l : List ℕ} (h : wellFormed l = true) : l.Nodup :=
  (wellFormed_spec l h).2.imp (fun hab => ne_of_lt hab)

/-- Decoded set of a list of codes. -/
def decF (l : List ℕ) : Finset V := (l.map dec).toFinset

theorem mem_decF {l : List ℕ} {v : V} : v ∈ decF l ↔ ∃ c ∈ l, dec c = v := by
  simp [decF]

theorem map_dec_nodup {l : List ℕ} (h : wellFormed l = true) : (l.map dec).Nodup := by
  obtain ⟨hlt, _⟩ := wellFormed_spec l h
  refine List.Nodup.map_on ?_ (wellFormed_nodup h)
  intro a ha b hb e
  exact dec_inj (hlt a ha) (hlt b hb) e

theorem card_decF {l : List ℕ} (h : wellFormed l = true) : (decF l).card = l.length := by
  unfold decF
  rw [List.card_toFinset, (map_dec_nodup h).dedup, List.length_map]

/-- Every point is the decoding of a code `< 81`. -/
theorem exists_code (v : V) : ∃ c < 81, dec c = v := ⟨enc v, enc_lt v, dec_enc v⟩

/-! ### Soundness of `capOK` and `certOK` -/

theorem capOK_of_pcap {R : List ℕ} (hR : wellFormed R = true) {y : ℕ} (hy : y < 81)
    (hyR : dec y ∉ decF R) (hcap : PCap (insert (dec y) (decF R))) :
    capOK R (maskOf R) y = true := by
  obtain ⟨hlt, _⟩ := wellFormed_spec R hR
  have memR : ∀ c, c ∈ R → dec c ∈ decF R := fun c hc => mem_decF.2 ⟨c, hc, rfl⟩
  simp only [capOK, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
    List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rintro rfl
    exact hcap.1 (Finset.mem_insert.2 (Or.inl dec_zero.symm))
  · rw [Bool.eq_false_iff, Ne, memM_maskOf]
    intro hm; exact hyR (memR y hm)
  · rw [Bool.eq_false_iff, Ne, memM_maskOf]
    intro hm
    have := memR _ hm
    rw [dec_neg3] at this
    exact hcap.2.1 (dec y) (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem this)
  · intro a ha
    by_cases hm : memM (maskOf R) (neg3 (add3 a y)) = true
    · right
      rw [memM_maskOf] at hm
      by_contra hne
      have hda : dec a ∈ decF R := memR a ha
      have hdb := memR _ hm
      refine hcap.2.2 (dec a) (Finset.mem_insert_of_mem hda) (dec y)
        (Finset.mem_insert_self _ _) _ (Finset.mem_insert_of_mem hdb) ?_ ?_ ?_ ?_
      · intro e; exact hyR (e ▸ hda)
      · intro e; exact hyR (e ▸ hdb)
      · intro e
        exact hne (dec_inj (hlt _ hm) (hlt a ha) e.symm)
      · rw [dec_neg3, dec_add3]; abel
    · left; simpa using hm

/-- `matMap m` is invertible if `m.app v ≠ 0` for all codes `v ≠ 0`. -/
theorem matMap_injective {m : Mat}
    (h : ∀ v < 81, v ≠ 0 → m.app v ≠ 0) : Function.Injective (matMap m) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [← dec_enc v, ← dec_app] at hv
  have h0 := dec_eq_zero (app_lt m _) hv
  by_contra hne
  have : enc v ≠ 0 := by
    intro e; apply hne; rw [← dec_enc v, e, dec_zero]
  exact h _ (enc_lt v) this h0

theorem certOK_sound {R : List ℕ} (hR : wellFormed R = true) {y : ℕ} (hy : y < 81)
    (hyR : dec y ∉ decF R) {img : List ℕ} {m : Mat}
    (h : certOK R (maskOf R) y img m = true) :
    ∃ g : V ≃+ V, (insert (dec y) (decF R)).image g = decF img := by
  classical
  simp only [certOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hinj, himg⟩, hlen⟩, hwf⟩ := h
  have inj := matMap_injective (m := m) (fun v hv hv0 => (hinj v hv).resolve_left hv0)
  have bij : Function.Bijective (matMap m) := ⟨inj, Finite.injective_iff_surjective.1 inj⟩
  let e : V ≃+ V := AddEquiv.ofBijective (matMap m) bij
  have hsub : (decF img).image e ⊆ insert (dec y) (decF R) := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨c, hc, rfl⟩ := mem_decF.1 hv
    obtain ⟨hc81, hcm⟩ := himg c hc
    show matMap m (dec c) ∈ _
    rw [← dec_app]
    rcases hcm with e1 | e2
    · rw [e1]; exact Finset.mem_insert_self _ _
    · rw [memM_maskOf] at e2
      exact Finset.mem_insert_of_mem (mem_decF.2 ⟨_, e2, rfl⟩)
  have hcard : (insert (dec y) (decF R)).card ≤ ((decF img).image e).card := by
    rw [Finset.card_insert_of_notMem hyR, Finset.card_image_of_injective _ e.injective,
      card_decF hR, card_decF hwf, hlen]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  refine ⟨e.symm, ?_⟩
  rw [← heq, Finset.image_image]
  simp

theorem lookupOK_sound {arr : Array (Array ℕ)} {x : Array ℕ} (h : lookupOK arr x = true) :
    x ∈ arr := by
  unfold lookupOK at h
  split at h
  · rename_i r hr
    rw [beq_iff_eq] at h
    subst h
    exact Array.mem_of_getElem? hr
  · simp at h

/-! ### Orbit completeness -/

theorem closure_step {levels : Array (Array (Array ℕ))} (h : closureOK levels = true)
    {s : ℕ} (hs : s + 1 < levels.size) {R : Array ℕ} (hR : R ∈ levels[s]!) {y : ℕ}
    (hy : y < 81) (hyR : dec y ∉ decF R.toList)
    (hcap : PCap (insert (dec y) (decF R.toList))) :
    ∃ g : V ≃+ V, ∃ R' ∈ levels[s + 1]!, (insert (dec y) (decF R.toList)).image g =
      decF R'.toList := by
  simp only [closureOK, Bool.and_eq_true, Array.all_eq_true', List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨_, hwf⟩, hcl⟩ := h
  have hwfR : wellFormed R.toList = true := by
    have hlv : levels[s]! ∈ levels := by
      rw [getElem!_pos levels s (by omega)]; exact Array.getElem_mem _
    exact hwf _ hlv R hR
  have := hcl s (by omega) R hR y hy
  rw [capOK_of_pcap hwfR hy hyR hcap] at this
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
  obtain ⟨hcert, hlook⟩ := this
  obtain ⟨g, hg⟩ := certOK_sound hwfR hy hyR hcert
  exact ⟨g, _, lookupOK_sound hlook, hg⟩

theorem orbit_complete {levels : Array (Array (Array ℕ))} (h : closureOK levels = true) :
    ∀ S : Finset V, PCap S → S.card < levels.size →
      ∃ g : V ≃+ V, ∃ R ∈ levels[S.card]!, S.image g = decF R.toList := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ _
    have h0 : levels[0]? = some #[#[]] := by
      simp only [closureOK, Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1
    refine ⟨AddEquiv.refl V, #[], ?_, by simp [decF]⟩
    simp only [Finset.card_empty]
    rw [getElem!_def, h0]
    simp
  | insert x S hx ih =>
    intro hcap hcard
    rw [Finset.card_insert_of_notMem hx] at hcard ⊢
    obtain ⟨g, R, hR, hgS⟩ := ih (hcap.mono (Finset.subset_insert _ _)) (by omega)
    obtain ⟨y, hy, hyx⟩ := exists_code (g x)
    have hyR : dec y ∉ decF R.toList := by
      rw [hyx, ← hgS]
      intro hm
      obtain ⟨x', hx', e⟩ := Finset.mem_image.1 hm
      exact hx (g.injective e ▸ hx')
    have himg : (insert x S).image g = insert (dec y) (decF R.toList) := by
      rw [Finset.image_insert, hgS, hyx]
    have hcap' : PCap (insert (dec y) (decF R.toList)) := himg ▸ hcap.image g
    obtain ⟨g', R', hR', hg'⟩ := closure_step h (by omega) hR hy hyR hcap'
    refine ⟨g.trans g', R', hR', ?_⟩
    rw [← hg', ← himg, Finset.image_image]
    rfl

/-- Pointed caps are smaller than the first empty level. -/
theorem pcap_card_lt {levels : Array (Array (Array ℕ))} (h : closureOK levels = true)
    (hlast : levels.back? = some #[]) {S : Finset V} (hS : PCap S) :
    S.card + 1 < levels.size := by
  classical
  have hsz : 0 < levels.size := by
    rcases levels with ⟨l⟩; cases l <;> simp_all [Array.back?]
  have hb : levels[levels.size - 1]! = #[] := by
    rw [getElem!_def]; simp only [Array.back?] at hlast
    rw [show levels[levels.size - 1]? = some #[] from hlast]
  by_contra hc
  obtain ⟨S', hS'S, hS'⟩ := Finset.exists_subset_card_eq (s := S) (n := levels.size - 1) (by omega)
  obtain ⟨g, R, hR, _⟩ := orbit_complete h S' (hS.mono hS'S) (by omega)
  rw [hS', hb] at hR
  simp at hR

/-! ### Presentations -/

theorem forSub_sound (f : List ℕ → Bool) :
    ∀ (k : ℕ) (l acc : List ℕ), forSub f k l acc = true →
      ∀ D : List ℕ, D.Sublist l → D.length = k → f (D.reverse ++ acc) = true := by
  intro k l
  induction l generalizing k with
  | nil =>
    intro acc h D hD hk
    rw [List.sublist_nil.1 hD] at hk ⊢
    cases k with
    | zero => simpa [forSub] using h
    | succ k => simp at hk
  | cons a l ih =>
    intro acc h D hD hk
    cases k with
    | zero =>
      rw [List.length_eq_zero_iff.1 hk]; simpa [forSub] using h
    | succ k =>
      simp only [forSub, Bool.and_eq_true] at h
      cases hD with
      | cons _ hD' => exact ih (k + 1) acc h.2 D hD' hk
      | cons₂ _ hD' =>
        rename_i D'
        have := ih k (a :: acc) h.1 D' hD' (by simpa using hk)
        simpa using this

theorem coe_map_dec_eq_val {l : List ℕ} (h : wellFormed l = true) :
    ((l.map dec : List V) : Multiset V) = (decF l).val := by
  unfold decF
  rw [List.toFinset_val, (map_dec_nodup h).dedup]

theorem presentations_sound {levels : Array (Array (Array ℕ))} (hcl : closureOK levels = true)
    (hlast : levels.back? = some #[]) {L : ℕ} {leaf : List ℕ → Bool}
    (hp : presentationsOK levels L leaf = true) {T : Multiset V} (hT : T.card = L)
    (hs : T.sum = 0) (hns : NoShortZero T 3) :
    ∃ g : V ≃+ V, ∃ P : List ℕ, leaf P = true ∧ T.map g = ((P.map dec : List V) : Multiset V) := by
  classical
  obtain ⟨hcap, hcnt⟩ := noShort_pcap hns
  set S := T.toFinset with hSdef
  set D := S.filter (fun x => 2 ≤ T.count x) with hDdef
  have hTSD : T = S.val + D.val := by
    ext x
    rw [Multiset.count_add, Multiset.count_eq_of_nodup S.nodup,
      Multiset.count_eq_of_nodup D.nodup]
    have hc := hcnt x
    by_cases hx : x ∈ T
    · have h1 : 1 ≤ T.count x := Multiset.one_le_count_iff_mem.2 hx
      have hxS : x ∈ S := Multiset.mem_toFinset.2 hx
      have hxD : x ∈ D ↔ 2 ≤ T.count x := by rw [hDdef, Finset.mem_filter]; simp [hxS]
      rw [if_pos ((Finset.mem_val (s := S)).symm ▸ hxS)]
      by_cases h2 : 2 ≤ T.count x
      · rw [if_pos ((Finset.mem_val (s := D)).symm ▸ (hxD.2 h2))]; omega
      · rw [if_neg (fun h => h2 (hxD.1 ((Finset.mem_val (s := D)) ▸ h)))]; omega
    · rw [Multiset.count_eq_zero_of_notMem hx]
      simp [hSdef, hDdef, hx]
  have hDS : D ⊆ S := Finset.filter_subset _ _
  have hcardL : S.card + D.card = L := by
    rw [← hT, hTSD, Multiset.card_add]; rfl
  have hDle : D.card ≤ S.card := Finset.card_le_card hDS
  have hlt := pcap_card_lt hcl hlast hcap
  obtain ⟨g, R, hR, hgS⟩ := orbit_complete hcl S hcap (by omega)
  -- the well-formedness of `R`
  have hwfR : wellFormed R.toList = true := by
    simp only [closureOK, Bool.and_eq_true, Array.all_eq_true'] at hcl
    have hlv : levels[S.card]! ∈ levels := by
      rw [getElem!_pos levels S.card (by omega)]; exact Array.getElem_mem _
    exact hcl.1.2 _ hlv R hR
  set D' := D.image g with hD'def
  have hD'R : D' ⊆ decF R.toList := by
    rw [← hgS]; exact Finset.image_subset_image hDS
  set Dl := R.toList.filter (fun c => decide (dec c ∈ D')) with hDl
  have hDlsub : Dl.Sublist R.toList := List.filter_sublist
  have hDlwf : (Dl.map dec).Nodup := (map_dec_nodup hwfR).sublist (hDlsub.map dec)
  have hDlset : (Dl.map dec).toFinset = D' := by
    ext v
    simp only [List.mem_toFinset, List.mem_map, hDl, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨c, ⟨_, hc⟩, rfl⟩; exact hc
    · intro hv
      obtain ⟨c, hc, rfl⟩ := mem_decF.1 (hD'R hv)
      exact ⟨c, ⟨hc, hv⟩, rfl⟩
  have hDlval : ((Dl.map dec : List V) : Multiset V) = D'.val := by
    rw [← hDlset, List.toFinset_val, hDlwf.dedup]
  have hDllen : Dl.length = L - S.card := by
    have h1 : (Dl.map dec).length = D'.card := by
      rw [← hDlset, List.toFinset_card_of_nodup hDlwf]
    rw [List.length_map] at h1
    rw [h1, hD'def, Finset.card_image_of_injective _ g.injective]
    omega
  -- the map of `T`
  have hTmap : T.map g = (decF R.toList).val + D'.val := by
    rw [hTSD, Multiset.map_add, ← hgS, hD'def, Finset.image_val_of_injOn
      (fun a _ b _ e => g.injective e), Finset.image_val_of_injOn (fun a _ b _ e => g.injective e)]
  -- the enumeration
  simp only [presentationsOK, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true'] at hp
  have hp2 := hp S.card (by omega)
  rcases hp2 with hp2 | hp2
  · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hp2; omega
  have hf := forSub_sound _ _ _ _ (hp2 R hR) Dl hDlsub hDllen
  simp only [List.append_nil, Bool.or_eq_true, bne_iff_ne, ne_eq] at hf
  have hP : ((R.toList ++ Dl.reverse).map dec : Multiset V) = T.map g := by
    rw [hTmap, List.map_append, ← Multiset.coe_add, coe_map_dec_eq_val hwfR, List.map_reverse,
      Multiset.coe_reverse, hDlval]
  rcases hf with hf | hf
  · exfalso
    apply hf
    apply dec_eq_zero (add3_lt _ _)
    rw [dec_add3, dec_sum3, dec_sum3, ← Multiset.sum_add, Multiset.coe_add, ← List.map_append,
      hP, ← map_multiset_sum, hs, map_zero]
  · exact ⟨g, _, hf, hP.symm⟩

end DavenportC6
