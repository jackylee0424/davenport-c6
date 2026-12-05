import DavenportC6.Levels

/-!
# Symmetry breaking for binary labels (GL_p(F₂) normal form)

`canonAux r xs`: reading the labels in order, each label lies in `E_r` (the vectors
supported on the first `r` coordinates), or is the next basis vector `e_r` (and then `r`
increases). Every label sequence is mapped to such a sequence by an automorphism of `F₂ᵖ`
(`exists_canon`).
-/

namespace DavenportC6

variable {p : ℕ}

/-- Vectors supported on the first `r` coordinates. -/
def InE (r : ℕ) (v : B p) : Prop := ∀ j : Fin p, r ≤ (j : ℕ) → v j = 0

/-- The normal form, as a state machine on the rank `r`. -/
def canonAux : ℕ → List (B p) → Prop
  | _, [] => True
  | r, x :: xs => (InE r x ∧ canonAux r xs) ∨
      (∃ hr : r < p, x = Pi.single (⟨r, hr⟩ : Fin p) 1 ∧ canonAux (r + 1) xs)

lemma vec_add_self (v : B p) : v + v = 0 := funext fun i => zmod2_add_self _

lemma InE.mono {r s : ℕ} (h : r ≤ s) {v : B p} (hv : InE r v) : InE s v :=
  fun j hj => hv j (le_trans h hj)

/-- The coordinate swap `j ↔ r`. -/
def swapEquiv (j r : Fin p) : B p ≃+ B p where
  toFun v := fun i => v (Equiv.swap j r i)
  invFun v := fun i => v (Equiv.swap j r i)
  left_inv v := by funext i; simp
  right_inv v := by funext i; simp
  map_add' v w := rfl

/-- The transvection `v ↦ v + v_r • (y + e_r)` (an involution when `y_r = 1`). -/
def transv (r : Fin p) (y : B p) (hy : y r = 1) : B p ≃+ B p where
  toFun v := v + v r • (y + Pi.single r 1)
  invFun v := v + v r • (y + Pi.single r 1)
  left_inv v := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, hy]
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    rw [h11, mul_zero, add_zero, add_assoc, zmod2_add_self, add_zero]
  right_inv v := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, hy]
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    rw [h11, mul_zero, add_zero, add_assoc, zmod2_add_self, add_zero]
  map_add' v w := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem exists_canon : ∀ (xs : List (B p)) (r : ℕ) (f : B p ≃+ B p),
    ∃ h : B p ≃+ B p, (∀ v, InE r v → h v = v) ∧ canonAux r (xs.map (fun x => h (f x))) := by
  intro xs
  induction xs with
  | nil => intro r f; exact ⟨AddEquiv.refl _, fun _ _ => rfl, trivial⟩
  | cons x xs ih =>
    intro r f
    by_cases hx : InE r (f x)
    · obtain ⟨h, hfix, hc⟩ := ih r f
      exact ⟨h, hfix, Or.inl ⟨by show InE r (h (f x)); rw [hfix _ hx]; exact hx, hc⟩⟩
    · -- some coordinate `j ≥ r` of `f x` is `1`
      simp only [InE, not_forall] at hx
      obtain ⟨j, hj, hxj⟩ := hx
      have hxj1 : f x j = 1 := (zmod2_cases _).resolve_left hxj
      have hrp : r < p := lt_of_le_of_lt hj j.isLt
      set R : Fin p := ⟨r, hrp⟩ with hR
      let s := swapEquiv j R
      have hy : s (f x) R = 1 := by
        show f x (Equiv.swap j R R) = 1
        rw [Equiv.swap_apply_right]; exact hxj1
      let t := transv R (s (f x)) hy
      let h0 : B p ≃+ B p := s.trans t
      have hfix0 : ∀ v, InE r v → h0 v = v := by
        intro v hv
        have hs : s v = v := by
          funext i
          show v (Equiv.swap j R i) = v i
          by_cases hij : i = j
          · subst hij
            rw [Equiv.swap_apply_left, hv R (le_refl _), hv i hj]
          · by_cases hiR : i = R
            · subst hiR
              rw [Equiv.swap_apply_right, hv _ hj, hv R (le_refl _)]
            · rw [Equiv.swap_apply_of_ne_of_ne hij hiR]
        show t (s v) = v
        rw [hs]
        show v + v R • (s (f x) + Pi.single R 1) = v
        rw [hv R (le_refl _), zero_smul, add_zero]
      have hx0 : h0 (f x) = Pi.single R 1 := by
        show t (s (f x)) = _
        show s (f x) + s (f x) R • (s (f x) + Pi.single R 1) = _
        rw [hy, one_smul, ← add_assoc, vec_add_self, zero_add]
      obtain ⟨h1, hfix1, hc⟩ := ih (r + 1) (f.trans h0)
      refine ⟨h0.trans h1, ?_, Or.inr ⟨hrp, ?_, ?_⟩⟩
      · intro v hv
        show h1 (h0 v) = v
        rw [hfix0 v hv, hfix1 v (hv.mono (Nat.le_succ r))]
      · show h1 (h0 (f x)) = _
        rw [hx0]
        apply hfix1
        intro i hi
        rw [Pi.single_apply, if_neg]
        intro e; rw [e] at hi; simp [hR] at hi
      · convert hc using 2

end DavenportC6
