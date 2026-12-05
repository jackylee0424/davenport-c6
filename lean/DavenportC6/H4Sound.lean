import DavenportC6.H3
import DCheck4.ChainH4

/-!
# `D(C₆⁴) ≤ 21` from the Boolean fact `checkH4 20 = true` (kernel-checked reduction)
-/

namespace DavenportC6

open DCheck

theorem leafA2g_sound {cm : Array ℕ} {P : List ℕ} (h : leafA2g cm P = true) :
    ¬ AtomT 2 (mdec P) := by
  simp only [leafA2g, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact exclLower_sound (fun Q hQ => leaf1_sound zsfBound_H0' hQ) h
  · exact parityFast_sound h
  · exact guidedExclG_sound h

theorem leaf3c_sound {levels : Array (Array (Array ℕ))} {cm2 cm : Array ℕ} {P : List ℕ}
    (h : leaf3c levels (buildCat levels 14 (leafA2g cm2)) cm P = true) : ¬ AtomT 3 (mdec P) := by
  simp only [leaf3c, Bool.or_eq_true] at h
  rcases h with h | h
  · exact exclLower_sound (fun Q hQ =>
      lowerCat_sound (fun P hP => leafA2g_sound hP) hQ) h
  · exact guidedExclG_sound h

theorem leaf4_sound {levels : Array (Array (Array ℕ))} {cm3 cm4 : Array ℕ} {P : List ℕ}
    {cm2 : Array ℕ}
    (h : leaf4 levels (buildCat levels 18 (leaf3c levels (buildCat levels 14 (leafA2g cm2)) cm3))
      cm4 P = true) :
    ¬ AtomT 4 (mdec P) := by
  simp only [leaf4, Bool.or_eq_true] at h
  rcases h with h | h
  · exact exclLower_sound (fun Q hQ => lowerCat_sound (fun P hP => leaf3c_sound hP) hQ) h
  · exact guidedExclG_sound h

/-- No 22-atom in `H(4)`, from the Boolean fact `checkH4 20 = true`. -/
theorem noAtom22_of (h4 : checkH4 20 = true) : NoAtom22 := by
  have hd3 := zsfBound_H3'
  simp only [checkH4, Bool.and_eq_true, beq_iff_eq] at h4
  obtain ⟨⟨hcl, hlast⟩, h22⟩ := h4
  have h22 := presentationsOK_of_par h22
  intro T hT ha
  obtain ⟨g, P, hP, hmap⟩ := presentations_sound hcl hlast h22 hT ha.sum_eq_zero
    (ha.noShortZero hd3 (by omega))
  have := ha.map_equiv g
  rw [hmap] at this
  exact leaf4_sound hP this

/-- **`D(C₆⁴) = 21`, conditional on the native evaluation of `checkH4 20`.** -/
theorem davenport_C6_4_of_check (h4 : checkH4 20 = true) :
    UpperStatement ∧ davenport (Fin 4 → ZMod 6) = 21 :=
  ⟨upperStatement_of_noAtom22 (noAtom22_of h4),
    davenport_eq_21_of (upperStatement_of_noAtom22 (noAtom22_of h4)) lowerStatement⟩

end DavenportC6

#print axioms DavenportC6.davenport_C6_4_of_check
