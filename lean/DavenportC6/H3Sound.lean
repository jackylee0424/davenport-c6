import DavenportC6.CatalogSound
import DavenportC6.ChainSound
import DavenportC6.H2
import DavenportC6.ParSound
import DavenportC6.FastSound
import DavenportC6.GuidedSound
import DCheck4.ChainH3

/-!
# `D(H(3)) ≤ 18` from the Boolean fact `checkH3 20 = true` (kernel-checked reduction)
-/

namespace DavenportC6

open DCheck

theorem leafA2_sound {P : List ℕ} (h : leafA2 P = true) : ¬ AtomT 2 (mdec P) := by
  simp only [leafA2, Bool.or_eq_true] at h
  rcases h with h | h
  · exact exclLower_sound (fun Q hQ => leaf1_sound zsfBound_H0' hQ) h
  · exact parityFast_sound h

theorem leaf3_sound {levels : Array (Array (Array ℕ))} {cm : Array ℕ} {P : List ℕ}
    (h : leaf3 levels (buildCat levels 15 leafA2) cm P = true) : ¬ AtomT 3 (mdec P) := by
  simp only [leaf3, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact exclLower_sound (fun Q hQ =>
      lowerCat_sound (fun P hP => leafA2_sound hP) hQ) h
  · exact parityFast_sound h
  · exact guidedExcl_sound h

/-- `D(H(3)) = D(C₃ ⊕ C₆³) ≤ 18`, from the Boolean fact `checkH3 20 = true`. -/
theorem zsfBound_H3_of (h : checkH3 20 = true) : ZSFBound (H 3) 17 := by
  simp only [checkH3, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hcl, hlast⟩, h19⟩ := h
  have h19 := presentationsOK_of_par h19
  apply zsfBound_of_noAtomT
  intro T hT ha
  obtain ⟨g, P, hP, hmap⟩ := presentations_sound hcl hlast h19 hT ha.sum_eq_zero
    (ha.noShortZero zsfBound_H2' (by omega))
  have := ha.map_equiv g
  rw [hmap] at this
  exact leaf3_sound hP this

end DavenportC6
