import DavenportC6.Levels
import DCheck.F3

/-!
# Meaning of the checker's point codes

`dec c : V` is the point of `F₃⁴` with base-3 digits of `c`. The arithmetic of
`DCheck/F3.lean` is correct on codes, and `Mat.app` is a linear map.
-/

namespace DavenportC6

open DCheck

/-- Decode a point code. -/
def dec (c : ℕ) : V := fun k => ((c / 3 ^ (k : ℕ) : ℕ) : ZMod 3)

/-- Encode a point. -/
def enc (v : V) : ℕ := (v 0).val + 3 * (v 1).val + 9 * (v 2).val + 27 * (v 3).val

lemma natCast_eq_iff (a b : ℕ) : ((a : ZMod 3) = (b : ZMod 3)) ↔ a % 3 = b % 3 :=
  ZMod.natCast_eq_natCast_iff' a b 3

lemma digits4 {s0 s1 s2 s3 : ℕ} (h0 : s0 < 3) (h1 : s1 < 3) (h2 : s2 < 3) (h3 : s3 < 3) :
    (s0 + 3 * s1 + 9 * s2 + 27 * s3) % 3 = s0 ∧ (s0 + 3 * s1 + 9 * s2 + 27 * s3) / 3 % 3 = s1 ∧
    (s0 + 3 * s1 + 9 * s2 + 27 * s3) / 9 % 3 = s2 ∧
    (s0 + 3 * s1 + 9 * s2 + 27 * s3) / 27 % 3 = s3 := by
  omega

lemma add3_lt (a b : ℕ) : add3 a b < 81 := by
  unfold add3
  have := Nat.mod_lt (a % 3 + b % 3) (show 3 > 0 by norm_num)
  have := Nat.mod_lt (a / 3 % 3 + b / 3 % 3) (show 3 > 0 by norm_num)
  have := Nat.mod_lt (a / 9 % 3 + b / 9 % 3) (show 3 > 0 by norm_num)
  have := Nat.mod_lt (a / 27 % 3 + b / 27 % 3) (show 3 > 0 by norm_num)
  omega

lemma add3_digit (a b : ℕ) (k : Fin 4) :
    add3 a b / 3 ^ (k : ℕ) % 3 = (a / 3 ^ (k : ℕ) % 3 + b / 3 ^ (k : ℕ) % 3) % 3 := by
  unfold add3
  have e0 := Nat.mod_lt (a % 3 + b % 3) (show 3 > 0 by norm_num)
  have e1 := Nat.mod_lt (a / 3 % 3 + b / 3 % 3) (show 3 > 0 by norm_num)
  have e2 := Nat.mod_lt (a / 9 % 3 + b / 9 % 3) (show 3 > 0 by norm_num)
  have e3 := Nat.mod_lt (a / 27 % 3 + b / 27 % 3) (show 3 > 0 by norm_num)
  obtain ⟨d0, d1, d2, d3⟩ := digits4 e0 e1 e2 e3
  fin_cases k
  · simpa using d0
  · simpa using d1
  · simpa using d2
  · simpa using d3

lemma dec_add3 (a b : ℕ) : dec (add3 a b) = dec a + dec b := by
  funext k
  simp only [dec, Pi.add_apply]
  rw [← Nat.cast_add, natCast_eq_iff, add3_digit]
  generalize a / 3 ^ (k : ℕ) = x
  generalize b / 3 ^ (k : ℕ) = y
  omega

lemma three_eq_zero : (3 : ZMod 3) = 0 := rfl

lemma dec_neg3 (a : ℕ) : dec (neg3 a) = -dec a := by
  unfold neg3
  rw [dec_add3]
  funext k
  simp only [Pi.add_apply, Pi.neg_apply]
  linear_combination (dec a k) * three_eq_zero

lemma dec_zero : dec 0 = 0 := by funext k; simp [dec]

lemma dec_smul3 (k x : ℕ) (hk : k < 3) : dec (smul3 k x) = (k : ZMod 3) • dec x := by
  unfold smul3
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · simp [dec_zero]
  · simp
  · rw [if_neg (by omega), if_neg (by omega), dec_add3]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring

/-- The linear map with columns `dec m.c0, …, dec m.c3`. -/
def matMap (m : Mat) : V →+ V where
  toFun v := v 0 • dec m.c0 + v 1 • dec m.c1 + v 2 • dec m.c2 + v 3 • dec m.c3
  map_zero' := by simp
  map_add' v w := by simp only [Pi.add_apply, add_smul]; abel

lemma dec_apply_mod (v : ℕ) (k : ℕ) : ((v / 3 ^ k % 3 : ℕ) : ZMod 3) = ((v / 3 ^ k : ℕ) : ZMod 3) := by
  rw [natCast_eq_iff]; omega

lemma dec_app (m : Mat) (v : ℕ) : dec (m.app v) = matMap m (dec v) := by
  unfold Mat.app
  rw [dec_add3, dec_add3, dec_add3, dec_smul3 _ _ (by omega), dec_smul3 _ _ (by omega),
    dec_smul3 _ _ (by omega), dec_smul3 _ _ (by omega)]
  simp only [matMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dec]
  have e0 : ((v % 3 : ℕ) : ZMod 3) = ((v / 3 ^ ((0 : Fin 4) : ℕ) : ℕ) : ZMod 3) := by
    rw [natCast_eq_iff]; simp
  have e1 : ((v / 3 % 3 : ℕ) : ZMod 3) = ((v / 3 ^ ((1 : Fin 4) : ℕ) : ℕ) : ZMod 3) := by
    rw [natCast_eq_iff]; simp
  have e2 : ((v / 9 % 3 : ℕ) : ZMod 3) = ((v / 3 ^ ((2 : Fin 4) : ℕ) : ℕ) : ZMod 3) := by
    rw [natCast_eq_iff]; simp
  have e3 : ((v / 27 % 3 : ℕ) : ZMod 3) = ((v / 3 ^ ((3 : Fin 4) : ℕ) : ℕ) : ZMod 3) := by
    rw [natCast_eq_iff]; simp
  rw [e0, e1, e2, e3]
  abel

lemma dec_enc (v : V) : dec (enc v) = v := by
  funext k
  have h0 := ZMod.val_lt (v 0)
  have h1 := ZMod.val_lt (v 1)
  have h2 := ZMod.val_lt (v 2)
  have h3 := ZMod.val_lt (v 3)
  have key : ((enc v / 3 ^ (k : ℕ) : ℕ) : ZMod 3) = (((v k).val : ℕ) : ZMod 3) := by
    rw [natCast_eq_iff]
    unfold enc
    fin_cases k <;> simp <;> omega
  simp only [dec, key, ZMod.natCast_zmod_val]

lemma enc_lt (v : V) : enc v < 81 := by
  have h0 := ZMod.val_lt (v 0)
  have h1 := ZMod.val_lt (v 1)
  have h2 := ZMod.val_lt (v 2)
  have h3 := ZMod.val_lt (v 3)
  unfold enc; omega

lemma enc_dec {c : ℕ} (hc : c < 81) : enc (dec c) = c := by
  unfold enc dec
  simp only [ZMod.val_natCast]
  have h3 : c / 27 < 3 := by omega
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, Nat.div_one,
    show ((3 : Fin 4) : ℕ) = 3 from rfl]
  norm_num
  omega

lemma dec_inj {a b : ℕ} (ha : a < 81) (hb : b < 81) (h : dec a = dec b) : a = b := by
  rw [← enc_dec ha, ← enc_dec hb, h]

lemma dec_eq_zero {a : ℕ} (ha : a < 81) (h : dec a = 0) : a = 0 :=
  dec_inj ha (by norm_num) (by rw [h, dec_zero])

lemma smul3_lt (k x : ℕ) (hx : x < 81) : smul3 k x < 81 := by
  unfold smul3; split_ifs <;> first | omega | exact add3_lt _ _

lemma app_lt (m : Mat) (v : ℕ) : m.app v < 81 := add3_lt _ _

lemma dec_sum3 (l : List ℕ) : dec (sum3 l) = ((l.map dec : List V) : Multiset V).sum := by
  induction l with
  | nil => simp [sum3, dec_zero]
  | cons a l ih => simp [sum3, dec_add3, ih]

lemma sum3_lt (l : List ℕ) : sum3 l < 81 ∨ l = [] := by
  cases l with
  | nil => right; rfl
  | cons a l => left; exact add3_lt _ _

end DavenportC6
