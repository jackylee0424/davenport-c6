import DavenportC6.Atoms

/-!
# The groups `H(p) = C₂ᵖ ⊕ C₃⁴`, contraction (Lemma 2) and its consequences

* `H p = (Fin p → ZMod 2) × (Fin 4 → ZMod 3)`; `H 4 ≅ C₆⁴` (CRT, `crtHom`).
* `AtomT p T`: the ternary multiset `T` is the ternary part of an atom of `H p`.
* `AtomT.contract`: Lemma 2. A proper nonempty sub-multiset `A` of `T` with ternary sum zero
  contracts: `AtomT (p+1) T → AtomT p (T - A)`. For `p = 0` such an `A` cannot exist.
* `AtomT.map`: invariance under injective additive maps of the ternary part (GL₄(F₃)).
-/

namespace DavenportC6

open Multiset

/-- Binary part `F₂ᵖ`. -/
abbrev B (p : ℕ) := Fin p → ZMod 2
/-- Ternary part `F₃⁴`. -/
abbrev V := Fin 4 → ZMod 3
/-- `H(p) = C₂ᵖ ⊕ C₃⁴`. -/
abbrev H (p : ℕ) := B p × V

/-- `T` is the ternary part of an atom of `H p`. -/
def AtomT (p : ℕ) (T : Multiset V) : Prop :=
  ∃ M : Multiset (H p), IsAtom M ∧ M.map Prod.snd = T

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl
lemma zmod2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
lemma zmod2_eq_of_add (a c : ZMod 2) (h : a + c = 0) : a = c := by
  fin_cases a <;> fin_cases c <;> simp_all <;> exact absurd h (by decide)

/-- The quotient map `F₂^{p+1} → F₂^{p+1}/⟨b⟩ ≅ F₂ᵖ`, for `b j = 1`: drop coordinate `j`
after subtracting `x j • b`. -/
def proj {p : ℕ} (j : Fin (p + 1)) (b : B (p + 1)) : B (p + 1) →+ B p where
  toFun x i := x (j.succAbove i) + x j * b (j.succAbove i)
  map_zero' := by ext; simp
  map_add' x y := by ext i; simp only [Pi.add_apply]; ring

lemma proj_self {p : ℕ} {j : Fin (p + 1)} {b : B (p + 1)} (hb : b j = 1) : proj j b b = 0 := by
  ext i; simp [proj, hb, zmod2_add_self]

lemma proj_eq_zero {p : ℕ} {j : Fin (p + 1)} {b : B (p + 1)} (hb : b j = 1) {x : B (p + 1)}
    (hx : proj j b x = 0) : x = 0 ∨ x = b := by
  have h : ∀ i, x (j.succAbove i) = x j * b (j.succAbove i) := fun i =>
    zmod2_eq_of_add _ _ (congrFun hx i)
  rcases zmod2_cases (x j) with h0 | h1
  · left
    funext k
    rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨i, rfl⟩
    · exact h0
    · simp [h i, h0]
  · right
    funext k
    rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨i, rfl⟩
    · rw [h1, hb]
    · simp [h i, h1]

lemma multiset_sum_fst {p : ℕ} (A : Multiset (H p)) : A.sum.1 = (A.map Prod.fst).sum :=
  map_multiset_sum (AddMonoidHom.fst (B p) V) A

lemma multiset_sum_snd {p : ℕ} (A : Multiset (H p)) : A.sum.2 = (A.map Prod.snd).sum :=
  map_multiset_sum (AddMonoidHom.snd (B p) V) A

/-- **Lemma 2 (contraction).** -/
theorem contraction {p : ℕ} {M : Multiset (H (p + 1))} (hM : IsAtom M)
    {A : Multiset (H (p + 1))} (hA : A ≤ M) (hA0 : A ≠ 0) (hAM : A ≠ M)
    (ht : (A.map Prod.snd).sum = 0) :
    ∃ M' : Multiset (H p), IsAtom M' ∧ M'.map Prod.snd = (M - A).map Prod.snd := by
  classical
  set b := (A.map Prod.fst).sum with hbdef
  have hAsum : A.sum = (b, 0) := Prod.ext (multiset_sum_fst A) (by rw [multiset_sum_snd, ht])
  have hb0 : b ≠ 0 := by
    intro hb
    exact hM.2.2 A hA hA0 hAM (by rw [hAsum, hb]; rfl)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hb0
  have hbj : b j = 1 := by
    rcases zmod2_cases (b j) with h | h
    · exact absurd h hj
    · exact h
  set φ : H (p + 1) →+ H p := AddMonoidHom.prodMap (proj j b) (AddMonoidHom.id V) with hφ
  have hMA : (M - A) + A = M := tsub_add_cancel_of_le hA
  have hMAsum : (M - A).sum = -(b, 0) := by
    have h1 := Multiset.sum_add (M - A) A
    rw [hMA, hM.2.1, hAsum] at h1
    exact eq_neg_of_add_eq_zero_left h1.symm
  refine ⟨(M - A).map φ, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro h
    rw [Multiset.map_eq_zero, tsub_eq_zero_iff_le] at h
    exact hAM (le_antisymm hA h)
  · rw [← map_multiset_sum, hMAsum, map_neg, neg_eq_zero]
    simp [φ, proj_self hbj]
  · intro N hN hN0 hNM hNs
    obtain ⟨N₀, hle, rfl⟩ := exists_le_of_le_map φ _ N hN
    have hN₀0 : N₀ ≠ 0 := by rintro rfl; simp at hN0
    rw [← map_multiset_sum] at hNs
    have h1 : proj j b N₀.sum.1 = 0 := congrArg Prod.fst hNs
    have h2 : N₀.sum.2 = 0 := congrArg Prod.snd hNs
    have hN₀M : N₀ ≤ M := hle.trans tsub_le_self
    rcases proj_eq_zero hbj h1 with h3 | h3
    · refine hM.2.2 N₀ hN₀M hN₀0 ?_ (Prod.ext h3 h2)
      rintro rfl
      have := Multiset.card_le_card hle
      rw [Multiset.card_sub hA] at this
      have : 0 < A.card := Multiset.card_pos.2 hA0
      have := Multiset.card_le_card hA
      omega
    · have hle2 : N₀ + A ≤ M := by
        rw [← hMA]; exact Multiset.add_le_add_right hle
      refine hM.2.2 (N₀ + A) hle2 (by simp [hA0]) ?_ ?_
      · intro e
        apply hNM
        rw [← e, add_tsub_cancel_right]
      · rw [Multiset.sum_add, hAsum]
        refine Prod.ext ?_ ?_
        · simp [h3]
          funext i; exact zmod2_add_self _
        · simp [h2]
  · rw [Multiset.map_map]
    rfl

/-- Lemma 2 on ternary multisets. -/
theorem AtomT.contract {p : ℕ} {T A : Multiset V} (h : AtomT (p + 1) T) (hA : A ≤ T)
    (hA0 : A ≠ 0) (hAT : A ≠ T) (hs : A.sum = 0) : AtomT p (T - A) := by
  classical
  obtain ⟨M, hM, rfl⟩ := h
  obtain ⟨A₀, hle, rfl⟩ := exists_le_of_le_map Prod.snd M A hA
  obtain ⟨M', hM', heq⟩ := contraction hM hle (by rintro rfl; simp at hA0)
    (by rintro rfl; exact hAT rfl) hs
  exact ⟨M', hM', by rw [heq, map_sub_of_le _ hle]⟩

/-- In `H 0 = C₃⁴` an atom has no proper zero-sum block. -/
theorem AtomT.zero_block {T A : Multiset V} (h : AtomT 0 T) (hA : A ≤ T)
    (hA0 : A ≠ 0) (hAT : A ≠ T) : A.sum ≠ 0 := by
  classical
  obtain ⟨M, hM, rfl⟩ := h
  obtain ⟨A₀, hle, rfl⟩ := exists_le_of_le_map Prod.snd M A hA
  intro hs
  refine hM.2.2 A₀ hle (by rintro rfl; simp at hA0) (by rintro rfl; exact hAT rfl) ?_
  exact Prod.ext (Subsingleton.elim _ _) (by rw [multiset_sum_snd, hs]; rfl)

/-- Invariance under injective additive maps of the ternary part. -/
theorem AtomT.map {p : ℕ} {T : Multiset V} (h : AtomT p T) {g : V →+ V}
    (hg : Function.Injective g) : AtomT p (T.map g) := by
  obtain ⟨M, hM, rfl⟩ := h
  let φ : H p →+ H p := AddMonoidHom.prodMap (AddMonoidHom.id (B p)) g
  have hφ : Function.Injective φ := fun x y (e : φ x = φ y) =>
    Prod.ext (by simpa [φ] using congrArg Prod.fst e) (hg (by simpa [φ] using congrArg Prod.snd e))
  refine ⟨M.map φ, hM.map hφ, ?_⟩
  rw [Multiset.map_map, Multiset.map_map]
  rfl

theorem AtomT.sum_eq_zero {p : ℕ} {T : Multiset V} (h : AtomT p T) : T.sum = 0 := by
  obtain ⟨M, hM, rfl⟩ := h
  rw [← multiset_sum_snd, hM.2.1]; rfl

theorem AtomT.ne_zero {p : ℕ} {T : Multiset V} (h : AtomT p T) : T ≠ 0 := by
  obtain ⟨M, hM, rfl⟩ := h
  simpa using hM.1

/-- An atom of `H p` is no longer than `D(H p)`. -/
theorem AtomT.card_le {p d : ℕ} {T : Multiset V} (h : AtomT p T) (hd : ZSFBound (H p) d) :
    T.card ≤ d + 1 := by
  obtain ⟨M, hM, rfl⟩ := h
  by_contra hc
  exact noAtom_of_zsfBound hd (L := M.card) (by simp at hc; omega) M rfl hM

/-- **Block length bound.** In an atom of `H (p+1)`, every proper ternary-zero block `A` has
`|T| - |A| ≤ D(H p)`. -/
theorem AtomT.block_card {p d : ℕ} {T A : Multiset V} (h : AtomT (p + 1) T)
    (hd : ZSFBound (H p) d) (hA : A ≤ T) (hA0 : A ≠ 0) (hAT : A ≠ T) (hs : A.sum = 0) :
    T.card ≤ d + 1 + A.card := by
  have := (h.contract hA hA0 hAT hs).card_le hd
  rw [Multiset.card_sub hA] at this
  have := Multiset.card_le_card hA
  omega

/-- From ternary non-existence to the bound on `D(H p)`. -/
theorem zsfBound_of_noAtomT {p d : ℕ} (h : ∀ T : Multiset V, T.card = d + 2 → ¬ AtomT p T) :
    ZSFBound (H p) d :=
  zsfBound_of_noAtom fun M hM ha => h (M.map Prod.snd) (by simp [hM]) ⟨M, ha, rfl⟩

/-- No nonempty sub-multiset of size at most `k` sums to zero. -/
def NoShortZero (T : Multiset V) (k : ℕ) : Prop :=
  ∀ A ≤ T, A ≠ 0 → A.card ≤ k → A.sum ≠ 0

/-- Short blocks in an atom of `H (p+1)` of length `L`, given `D(H p) ≤ d + 1`. -/
theorem AtomT.noShortZero {p d : ℕ} {T : Multiset V} (h : AtomT (p + 1) T)
    (hd : ZSFBound (H p) d) {k : ℕ} (hk : k + d + 1 < T.card) : NoShortZero T k := by
  intro A hA hA0 hAk hs
  have hAT : A ≠ T := by rintro rfl; omega
  have := h.block_card hd hA hA0 hAT hs
  omega

/-- In `H 0`, an atom of length `> k` has no zero block of size `≤ k`. -/
theorem AtomT.noShortZero_zero {T : Multiset V} (h : AtomT 0 T) {k : ℕ} (hk : k < T.card) :
    NoShortZero T k := by
  intro A hA hA0 hAk hs
  exact h.zero_block hA hA0 (by rintro rfl; omega) hs

/-! ### CRT: `C₆⁴ ↪ H 4` -/

/-- `ℤ/6 → ℤ/2 × ℤ/3` coordinatewise. -/
def crtHom : (Fin 4 → ZMod 6) →+ H 4 where
  toFun x := (fun i => ZMod.castHom (by norm_num : 2 ∣ 6) (ZMod 2) (x i),
              fun i => ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3) (x i))
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

lemma crt_aux : ∀ a : ZMod 6,
    ZMod.castHom (by norm_num : 2 ∣ 6) (ZMod 2) a = 0 →
    ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3) a = 0 → a = 0 := by
  decide

theorem crtHom_injective : Function.Injective crtHom := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  funext i
  exact crt_aux (x i) (congrFun (congrArg Prod.fst hx) i) (congrFun (congrArg Prod.snd hx) i)

end DavenportC6
