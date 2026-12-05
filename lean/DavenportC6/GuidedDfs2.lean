import DavenportC6.GuidedDfs

/-!
# Guided search, part 6: completeness of `dfsG`
-/

namespace DavenportC6

open DCheck

variable {p : ℕ}

theorem step_neg {S : Array Bool} {pre : Multiset (H p)} (hrep : Rep (81 * 2 ^ p) S pre)
    {t b : ℕ} (ht : t < 81) (hb : b < 2 ^ p) (rest : Multiset (H p))
    (hz : ZSF (pre + (decH (t + 81 * b) ::ₘ rest))) :
    S[negH (t + 81 * b)]! = false := by
  have hneg : negH (t + 81 * b) < 81 * 2 ^ p := by
    unfold negH; have := neg3_lt ((t + 81 * b) % 81)
    have : (t + 81 * b) / 81 = b := by omega
    rw [this]; nlinarith
  rw [Bool.eq_false_iff]
  intro hS
  obtain ⟨K, hK, hs⟩ := (hrep _ hneg).1 hS
  rw [decH_negH] at hs
  apply hz (decH (t + 81 * b) ::ₘ K)
  · rw [Multiset.add_cons]
    exact Multiset.cons_le_cons _ (hK.trans (Multiset.le_add_right _ _))
  · simp
  · rw [Multiset.sum_cons, hs]; simp

theorem step_rep {S : Array Bool} {pre : Multiset (H p)} (hrep : Rep (81 * 2 ^ p) S pre)
    {t b : ℕ} (ht : t < 81) (hb : b < 2 ^ p) :
    Rep (81 * 2 ^ p) (Array.ofFn (n := 81 * 2 ^ p) fun c =>
      S[c.val]! || S[addH c.val (negH (t + 81 * b))]!) (decH (t + 81 * b) ::ₘ pre) := by
  intro c hc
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

/-- **Completeness of the guided search.** -/
theorem dfsG_complete (n N : ℕ) (colMon : Array ℕ) (groups : Array (List ℕ)) (b : ℕ → B p)
    (hN : blockOff p n ≤ N)
    (hblock : ∀ k ≤ n, ∀ c < blockOff p k, colMon.getD c 0 < 2 ^ k)
    (hrows : ∀ k row, row ∈ groups.getD k [] →
      bsum (N + 1) (fun c => mobC b (toFS n (colMon.getD c 0))) row = 0) :
    ∀ (xs : List (ℕ × ℕ)) (k : ℕ) (S : Array Bool) (r : ℕ) (labs coefs : Array ℕ)
      (pre : Multiset (H p)),
      Rep (81 * 2 ^ p) S pre → labs.size = k → k + xs.length = n →
      LabsAgree b labs (List.range k) →
      (∀ i (h : i < xs.length), decB (xs[i].2) = b (k + i)) →
      (∀ x ∈ xs, x.1 < 81 ∧ x.2 < 2 ^ p) →
      CanonCodes r (xs.map Prod.snd) →
      CoefInv p n colMon labs coefs k → coefs.size = N →
      ZSF (pre + ((xs.map (fun x => (decH (x.1 + 81 * x.2) : H p)) : List (H p)) :
        Multiset (H p))) →
      dfsG p n N colMon groups (xs.map Prod.fst) k S r labs coefs = true := by
  intro xs
  induction xs with
  | nil =>
    intro k S r labs coefs pre hrep hsize hlen hagree _ _ _ hinv _ _
    unfold dfsG
    simp only [List.map_nil, Bool.and_true, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', beq_iff_eq]
    intro row hrow
    by_cases hr : rowReady N (blockOff p k) colMon k row = true
    · right
      exact rowValC_zero b n N colMon labs coefs k row (by simp at hlen; subst hlen; exact hN)
        (hblock k (by simp at hlen; omega)) hagree hinv hr (hrows k row hrow)
    · left; simpa using hr
  | cons x xs ih =>
    intro k S r labs coefs pre hrep hsize hlen hagree hlab hxs hcanon hinv hcsize hz
    obtain ⟨t, bb⟩ := x
    obtain ⟨ht, hbb⟩ := hxs (t, bb) (by simp)
    simp only [List.length_cons] at hlen
    unfold dfsG
    simp only [List.map_cons, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', beq_iff_eq, List.any_eq_true, List.mem_range, decide_eq_true_eq]
    refine ⟨?_, bb, hbb, ⟨hcanon.1, ?_⟩, ?_⟩
    · intro row hrow
      by_cases hr : rowReady N (blockOff p k) colMon k row = true
      · right
        exact rowValC_zero b n N colMon labs coefs k row
          (le_trans (blockOff_mono' p (by omega)) hN) (hblock k (by omega)) hagree hinv hr
          (hrows k row hrow)
      · left; simpa using hr
    · exact step_neg hrep ht hbb ((xs.map (fun x => (decH (x.1 + 81 * x.2) : H p)) : List (H p)) :
        Multiset (H p)) (by simp only [List.map_cons] at hz; exact hz)
    · have hb0 : decB bb = b k := by simpa using hlab 0 (by simp)
      apply ih (k + 1) _ _ (labs.push bb) _ (decH (t + 81 * bb) ::ₘ pre) (step_rep hrep ht hbb)
        (by simp [hsize]) (by omega)
      · intro i hi
        rw [List.mem_range] at hi
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, hsize]
        by_cases hik : i = k
        · subst hik; simp [hbb, hb0]
        · have := hagree i (List.mem_range.2 (by omega))
          simp only [Array.getD_eq_getD_getElem?] at this
          rw [if_neg hik]; exact this
      · intro i hi
        have := hlab (i + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using this
      · intro y hy; exact hxs y (by simp [hy])
      · exact hcanon.2
      · intro c hc
        rw [fillCoefs_getD]
        have hNk : blockOff p (k + 1) ≤ N := le_trans (blockOff_mono' p (by omega)) hN
        by_cases hck : c < blockOff p k
        · rw [if_neg (by omega), hinv c hck, coefCol, coefCol]
          apply coefU_congr
          intro i hi
          have hm := hblock k (by omega) c hck
          have hi' := mem_bitsBelow.1 hi
          have hik : i < k := by
            by_contra hik
            have : (colMon.getD c 0).testBit i = false := Nat.testBit_eq_false_of_lt
              (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega)))
            rw [this] at hi'; exact absurd hi'.2 (by decide)
          simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, hsize]
          rw [if_neg (by omega)]
        · rw [if_pos ⟨by omega, hc, by omega⟩]
      · rw [fillCoefs_size, hcsize]
      · have : decH (t + 81 * bb) ::ₘ pre + ((xs.map (fun x => (decH (x.1 + 81 * x.2) : H p)) :
            List (H p)) : Multiset (H p)) = pre + (((t, bb) :: xs).map
              (fun x => (decH (x.1 + 81 * x.2) : H p)) : List (H p)) := by
          simp only [List.map_cons, ← Multiset.cons_coe, Multiset.add_cons, Multiset.cons_add]
        rw [this]; exact hz

end DavenportC6
