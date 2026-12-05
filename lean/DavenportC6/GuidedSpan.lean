import DavenportC6.GuidedBits

/-!
# Guided search, part 2: every stored row is a sum of vectors of usable masks
-/

namespace DavenportC6

open DCheck

/-- `row` is the XOR of `vec z` over a list of masks satisfying `good`. -/
def SpanV (good : ℕ → Prop) (vec : ℕ → ℕ) (row : ℕ) : Prop :=
  ∃ C : List ℕ, (∀ z ∈ C, good z) ∧ row = C.foldl (fun a z => a ^^^ vec z) 0

theorem foldl_xor_init (vec : ℕ → ℕ) : ∀ (C : List ℕ) (a : ℕ),
    C.foldl (fun a z => a ^^^ vec z) a = a ^^^ C.foldl (fun a z => a ^^^ vec z) 0
  | [], a => by simp
  | z :: C, a => by
    simp only [List.foldl_cons]
    rw [foldl_xor_init vec C (a ^^^ vec z), foldl_xor_init vec C (0 ^^^ vec z), Nat.zero_xor,
      Nat.xor_assoc]

variable {good : ℕ → Prop} {vec : ℕ → ℕ}

theorem SpanV.zero : SpanV good vec 0 := ⟨[], by simp, rfl⟩

theorem SpanV.xor {a b : ℕ} (ha : SpanV good vec a) (hb : SpanV good vec b) :
    SpanV good vec (a ^^^ b) := by
  obtain ⟨C, hC, rfl⟩ := ha
  obtain ⟨D, hD, rfl⟩ := hb
  refine ⟨C ++ D, fun z hz => ?_, ?_⟩
  · rcases List.mem_append.1 hz with h | h
    · exact hC z h
    · exact hD z h
  · simp only [List.foldl_append]
    rw [foldl_xor_init vec D (List.foldl (fun a z => a ^^^ vec z) 0 C)]

theorem SpanV.of_vec {z : ℕ} (hz : good z) : SpanV good vec (vec z) :=
  ⟨[z], by simpa using hz, by simp⟩

/-- All entries of a pivot table are in the span. -/
def AllSpan (good : ℕ → Prop) (vec : ℕ → ℕ) (piv : Array ℕ) : Prop :=
  ∀ i, SpanV good vec (piv.getD i 0)

theorem AllSpan.set {piv : Array ℕ} (h : AllSpan good vec piv) {r : ℕ}
    (hr : SpanV good vec r) (j : ℕ) : AllSpan good vec (piv.setIfInBounds j r) := by
  intro i
  have hi := h i
  simp only [Array.getD_eq_getD_getElem?] at hi ⊢
  by_cases hij : j = i
  · subst hij
    by_cases hjs : j < piv.size
    · simp [Array.getElem?_setIfInBounds, hjs, hr]
    · simp [Array.getElem?_setIfInBounds, hjs, SpanV.zero]
  · simpa [Array.getElem?_setIfInBounds, hij] using hi

theorem reduceRow_span {piv : Array ℕ} (h : AllSpan good vec piv) :
    ∀ (f r : ℕ), SpanV good vec r → SpanV good vec (reduceRow piv f r)
  | 0, r, hr => hr
  | f + 1, r, hr => by
    unfold reduceRow
    dsimp only
    split_ifs
    · exact SpanV.zero
    · exact hr
    · exact reduceRow_span h f _ (hr.xor (h _))

theorem insertRow_span {piv : Array ℕ} (h : AllSpan good vec piv) (f : ℕ) {r : ℕ}
    (hr : SpanV good vec r) : AllSpan good vec (insertRow f piv r) := by
  unfold insertRow
  dsimp only
  split_ifs
  · exact h
  · exact h.set (reduceRow_span h f r hr) _

theorem elim_span (p n N : ℕ) (P : List ℕ) (zs : List ℕ) :
    AllSpan (fun z => rowUsable n P z = true) (vecOfW p n N) (elim p n N P zs) := by
  unfold elim
  have h0 : AllSpan (fun z => rowUsable n P z = true) (vecOfW p n N) (Array.replicate N 0) := by
    intro i
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split_ifs <;> exact SpanV.zero
  suffices ∀ (zs : List ℕ) (piv : Array ℕ),
      AllSpan (fun z => rowUsable n P z = true) (vecOfW p n N) piv →
      AllSpan (fun z => rowUsable n P z = true) (vecOfW p n N)
        (zs.foldl (fun piv z => if piv.getD 0 0 = 1 then piv
          else if rowUsable n P z then insertRow (N + 1) piv (vecOfW p n N z) else piv) piv) from
    this zs _ h0
  intro zs
  induction zs with
  | nil => intro piv h; exact h
  | cons z zs ih =>
    intro piv h
    simp only [List.foldl_cons]
    apply ih
    split_ifs with h1 h2
    · exact h
    · exact insertRow_span h _ (SpanV.of_vec h2)
    · exact h

theorem redBelow_span {piv : Array ℕ} (h : AllSpan good vec piv) :
    ∀ (f hi r : ℕ), SpanV good vec r → SpanV good vec (redBelow piv f hi r)
  | 0, _, r, hr => hr
  | f + 1, hi, r, hr => by
    unfold redBelow
    dsimp only
    split_ifs
    · exact hr
    · exact redBelow_span h f _ _ hr
    · exact redBelow_span h f _ _ (hr.xor (h _))

theorem backSub_span {piv : Array ℕ} (h : AllSpan good vec piv) (N : ℕ) :
    AllSpan good vec (backSub N piv) := by
  unfold backSub
  suffices ∀ (cs : List ℕ) (piv : Array ℕ), AllSpan good vec piv →
      AllSpan good vec (cs.foldl (fun piv c =>
        let r := piv.getD c 0
        if r = 0 then piv else piv.setIfInBounds c (redBelow piv (c + 1) c r)) piv) from
    this _ piv h
  intro cs
  induction cs with
  | nil => intro piv h; exact h
  | cons c cs ih =>
    intro piv h
    simp only [List.foldl_cons]
    apply ih
    split_ifs
    · exact h
    · exact h.set (redBelow_span h _ _ _ (h c)) c

theorem mem_groupRows {n N : ℕ} {colMon piv : Array ℕ} {k row : ℕ}
    (h : row ∈ (groupRows n N colMon piv).getD k []) : ∃ i, piv.getD i 0 = row := by
  simp only [groupRows, Array.getD_eq_getD_getElem?, Array.getElem?_map,
    Array.getElem?_range] at h
  split_ifs at h
  · simp only [Option.map_some, Option.getD_some, List.mem_filter] at h
    obtain ⟨hm, -⟩ := h
    rw [Array.mem_toList_iff] at hm
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 hm
    exact ⟨i, by simp [Array.getD_eq_getD_getElem?, hi]⟩
  · simp at h

end DavenportC6
