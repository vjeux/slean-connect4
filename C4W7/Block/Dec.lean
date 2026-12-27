import C4W7.Block.Bits
import C4W7.Block.Leaf

/-!
# 196 位压缩状态的解码 (`C4W7.Block.Dec`)
-/

namespace C4W7.Block

open C4W7 C4W7.PackTree C4W7.Check78Core

/-! ## 63 位的 `(h, f, mix)` 字段 -/

theorem testBit_colH9 (x c i : Nat) : (colH9 x c).testBit i = (decide (i < 5) && x.testBit (9 * c + i)) := by
  unfold colH9
  rw [testBit_land, testBit_shiftRight, testBit_31, Bool.and_comm]
  rfl

theorem testBit_colF9 (x c i : Nat) : (colF9 x c).testBit i = (decide (i < 2) && x.testBit (9 * c + 5 + i)) := by
  unfold colF9
  rw [testBit_land, testBit_shiftRight, testBit_3, Bool.and_comm]
  rfl

theorem testBit_colM9 (x c i : Nat) : (colM9 x c).testBit i = (decide (i < 2) && x.testBit (9 * c + 7 + i)) := by
  unfold colM9
  rw [testBit_land, testBit_shiftRight, testBit_3, Bool.and_comm]
  rfl

theorem colH9_lt (x c : Nat) : colH9 x c < 32 := by
  have h : Nat.land (Nat.shiftRight x (Nat.mul 9 c)) 31 ≤ 31 := Nat.and_le_right
  unfold colH9; omega

theorem colF9_lt (x c : Nat) : colF9 x c < 4 := by
  have h : Nat.land (Nat.shiftRight x (Nat.add (Nat.mul 9 c) 5)) 3 ≤ 3 := Nat.and_le_right
  unfold colF9; omega

theorem colM9_lt (x c : Nat) : colM9 x c < 4 := by
  have h : Nat.land (Nat.shiftRight x (Nat.add (Nat.mul 9 c) 7)) 3 ≤ 3 := Nat.and_le_right
  unfold colM9; omega

theorem tb_ge {x n i : Nat} (hx : x < 2 ^ n) (hi : n ≤ i) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))

theorem testBit_pack9 {h f m j : Nat} (hh : h < 32) (hf : f < 4) :
    (Nat.lor h (Nat.lor (Nat.shiftLeft f 5) (Nat.shiftLeft m 7))).testBit j =
      if j < 5 then h.testBit j else if j < 7 then f.testBit (j - 5) else m.testBit (j - 7) := by
  rw [testBit_lor, testBit_lor, testBit_shiftLeft, testBit_shiftLeft]
  by_cases h1 : j < 5
  · rw [ite_eq_left h1, decide_eq_false (by omega), decide_eq_false (by omega)]; simp
  · rw [ite_eq_right h1, tb_ge (n := 5) hh (by omega), decide_eq_true (by omega : 5 ≤ j)]
    by_cases h2 : j < 7
    · rw [ite_eq_left h2, decide_eq_false (by omega : ¬ 7 ≤ j)]; simp
    · rw [ite_eq_right h2, tb_ge (n := 2) hf (by omega), decide_eq_true (by omega : 7 ≤ j)]; simp

theorem testBit_set9 {x c h f m i : Nat} (hh : h < 32) (hf : f < 4) (hm : m < 4) :
    (setColHFM x c h f m).testBit i =
      if 9 * c ≤ i ∧ i < 9 * c + 9 then
        (if i - 9 * c < 5 then h.testBit (i - 9 * c) else if i - 9 * c < 7 then f.testBit (i - 9 * c - 5) else m.testBit (i - 9 * c - 7))
      else x.testBit i := by
  unfold setColHFM
  rw [testBit_lor, testBit_land_xor_land, testBit_shiftLeft, testBit_shiftLeft, testBit_511, testBit_pack9 hh hf]
  have hmul : Nat.mul 9 c = 9 * c := rfl
  rw [hmul]
  by_cases hin : 9 * c ≤ i ∧ i < 9 * c + 9
  · rw [ite_eq_left hin, decide_eq_true hin.1, decide_eq_true (by omega : i - 9 * c < 9)]; simp
  · rw [ite_eq_right hin]
    by_cases h1 : 9 * c ≤ i
    · rw [decide_eq_true h1, decide_eq_false (by omega : ¬ i - 9 * c < 9), ite_eq_right (by omega), ite_eq_right (by omega),
        tb_ge (n := 2) hm (by omega)]; simp
    · rw [decide_eq_false h1]; simp

theorem colH9_set {x c d h f m : Nat} (hh : h < 32) (hf : f < 4) (hm : m < 4) :
    colH9 (setColHFM x c h f m) d = if d = c then h else colH9 x d := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_colH9, testBit_set9 hh hf hm]
  by_cases hd : d = c
  · subst hd
    rw [ite_eq_left rfl]
    by_cases hi : i < 5
    · have e : 9 * d + i - 9 * d = i := by omega
      rw [decide_eq_true hi, ite_eq_left (by omega), e, ite_eq_left hi]; simp
    · rw [decide_eq_false hi, tb_ge (n := 5) (i := i) hh (by omega)]; simp
  · rw [ite_eq_right hd, testBit_colH9]
    by_cases hi : i < 5
    · rw [ite_eq_right (by omega)]
    · rw [decide_eq_false hi]; simp

theorem colF9_set {x c d h f m : Nat} (hh : h < 32) (hf : f < 4) (hm : m < 4) :
    colF9 (setColHFM x c h f m) d = if d = c then f else colF9 x d := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_colF9, testBit_set9 hh hf hm]
  by_cases hd : d = c
  · subst hd
    rw [ite_eq_left rfl]
    by_cases hi : i < 2
    · have e : 9 * d + 5 + i - 9 * d - 5 = i := by omega
      rw [decide_eq_true hi, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), e]; simp
    · rw [decide_eq_false hi, tb_ge (n := 2) (i := i) hf (by omega)]; simp
  · rw [ite_eq_right hd, testBit_colF9]
    by_cases hi : i < 2
    · rw [ite_eq_right (by omega)]
    · rw [decide_eq_false hi]; simp

theorem colM9_set {x c d h f m : Nat} (hh : h < 32) (hf : f < 4) (hm : m < 4) :
    colM9 (setColHFM x c h f m) d = if d = c then m else colM9 x d := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_colM9, testBit_set9 hh hf hm]
  by_cases hd : d = c
  · subst hd
    rw [ite_eq_left rfl]
    by_cases hi : i < 2
    · have e : 9 * d + 7 + i - 9 * d - 7 = i := by omega
      rw [decide_eq_true hi, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), e]; simp
    · rw [decide_eq_false hi, tb_ge (n := 2) (i := i) hm (by omega)]; simp
  · rw [ite_eq_right hd, testBit_colM9]
    by_cases hi : i < 2
    · rw [ite_eq_right (by omega)]
    · rw [decide_eq_false hi]; simp

/-! ## 解码 -/

def dec (B x : Nat) : ASt where
  B c r := if r < 19 ∧ B.testBit (19 * c + r) = true then 1 else 0
  h := colH9 x
  f := colF9 x
  m := colM9 x

theorem dec_B {B x c r : Nat} : (dec B x).B c r = 1 ↔ Cs B c r := by
  unfold dec Cs
  by_cases h : r < 19 ∧ B.testBit (19 * c + r) = true
  · simp only [h, and_self, ite_true]
  · simp only [h, ite_false]; exact ⟨fun h => absurd h (by omega), fun h => h.elim⟩

/-- `s'` 是 `s` 或把 `s` 的某些封列换回开放列：匹配 `s'` 的盘也匹配 `s`。 -/
def SCov (s s' : ASt) : Prop :=
  ∀ c, c < 7 → (∀ r, s.B c r = 1 ↔ s'.B c r = 1) ∧ s.h c = s'.h c ∧ FS (s'.f c) (s.f c) ∧ s.m c = s'.m c

def SEq (s s' : ASt) : Prop :=
  ∀ c, c < 7 → (∀ r, s.B c r = 1 ↔ s'.B c r = 1) ∧ s.h c = s'.h c ∧ s.f c = s'.f c ∧ s.m c = s'.m c

theorem SEq.cov {s s' : ASt} (h : SEq s s') : SCov s s' := fun c hc =>
  ⟨(h c hc).1, (h c hc).2.1, Or.inl (h c hc).2.2.1, (h c hc).2.2.2⟩

theorem SEq.symm {s s' : ASt} (h : SEq s s') : SEq s' s := fun c hc =>
  ⟨fun r => ((h c hc).1 r).symm, (h c hc).2.1.symm, (h c hc).2.2.1.symm, (h c hc).2.2.2.symm⟩

theorem SEq.trans {s s' s'' : ASt} (h : SEq s s') (h' : SEq s' s'') : SEq s s'' := fun c hc =>
  ⟨fun r => ((h c hc).1 r).trans ((h' c hc).1 r), (h c hc).2.1.trans (h' c hc).2.1,
    (h c hc).2.2.1.trans (h' c hc).2.2.1, (h c hc).2.2.2.trans (h' c hc).2.2.2⟩

theorem matches_cov {g : BCfg} {k H : Nat} {s s' : ASt} {b : Board} (h : SCov s s') (hM : Matches g k H s' b) :
    Matches g k H s b := by
  intro c hc
  obtain ⟨h1, h2, h3, h4⟩ := h c hc
  rw [h2, h4]
  exact (hM c hc).fs h1 h3

theorem WinN.cov {g : BCfg} {N : Nat} {s s' : ASt} (h : SCov s s') (hw : WinN g N s) : WinN g N s' :=
  fun k H b hH hM ht hnw hN => hw k H b hH (matches_cov h hM) ht hnw hN

theorem SEq.mir {s s' : ASt} (h : SEq s s') : SEq (mirS s) (mirS s') := fun c hc => h (6 - c) (by omega)

/-- 196 位状态的解码。 -/
def dec196 (x : Nat) : ASt := dec (state196B x) (state196HFM x)

theorem bd_133 {B : Nat} (h : Bd B) {i : Nat} (hi : 133 ≤ i) : B.testBit i = false := by
  cases hb : B.testBit i
  · rfl
  · have := h i hb; omega

theorem dec_pack {B x : Nat} (h : ∀ i, 133 ≤ i → B.testBit i = false) : SEq (dec196 (packState196 B x)) (dec B x) := by
  have hB : ∀ c r, c < 7 → (Cs (state196B (packState196 B x)) c r ↔ Cs B c r) := by
    intro c r hc
    unfold Cs state196B packState196
    rw [testBit_land, testBit_mask133, testBit_lor, testBit_shiftLeft]
    constructor
    · rintro ⟨hr, h1⟩
      rw [decide_eq_false (by omega : ¬ 133 ≤ 19 * c + r)] at h1
      simp at h1; exact ⟨hr, h1.1⟩
    · rintro ⟨hr, h1⟩
      rw [h1, decide_eq_true (by omega : 19 * c + r < 133)]; exact ⟨hr, rfl⟩
  have hx : ∀ i, i < 63 → (state196HFM (packState196 B x)).testBit i = x.testBit i := by
    intro i hi
    unfold state196HFM packState196
    rw [testBit_land, testBit_mask63, testBit_shiftRight, testBit_lor, testBit_shiftLeft, h (133 + i) (by omega),
      decide_eq_true hi, decide_eq_true (by omega : 133 ≤ 133 + i)]
    have e : 133 + i - 133 = i := by omega
    rw [e]; simp
  intro c hc
  refine ⟨fun r => ?_, ?_, ?_, ?_⟩
  · unfold dec196; rw [dec_B, dec_B]; exact hB c r hc
  · show colH9 _ c = colH9 _ c
    apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_colH9, testBit_colH9]
    by_cases hi : i < 5
    · rw [hx _ (by omega)]
    · rw [decide_eq_false hi]; rfl
  · show colF9 _ c = colF9 _ c
    apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_colF9, testBit_colF9]
    by_cases hi : i < 2
    · rw [hx _ (by omega)]
    · rw [decide_eq_false hi]; rfl
  · show colM9 _ c = colM9 _ c
    apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_colM9, testBit_colM9]
    by_cases hi : i < 2
    · rw [hx _ (by omega)]
    · rw [decide_eq_false hi]; rfl

theorem mirrorB_or7 (B : Nat) : mirrorB19 B =
    or7 fun i => Nat.shiftLeft (Nat.land (Nat.shiftRight B (Nat.mul 19 (6 - i))) mask19) (Nat.mul 19 i) := rfl

theorem mirrorH_or7 (x : Nat) : mirrorHFM x =
    or7 fun i => Nat.shiftLeft (Nat.land (Nat.shiftRight x (Nat.mul 9 (6 - i))) 511) (Nat.mul 9 i) := rfl

theorem cs_mirrorB {B c r : Nat} : Cs (mirrorB19 B) c r ↔ c < 7 ∧ Cs B (6 - c) r := by
  rw [mirrorB_or7, cs_or7_col fun i _ => low_land' fun j hj => by rw [testBit_mask19, decide_eq_true_iff] at hj; exact hj]
  rw [testBit_land, testBit_mask19, testBit_shiftRight, Bool.and_eq_true, decide_eq_true_iff]
  unfold Cs
  constructor
  · rintro ⟨a, b, d⟩; exact ⟨a, d, b⟩
  · rintro ⟨a, d, b⟩; exact ⟨a, b, d⟩

theorem testBit_mirrorH {x c j : Nat} (hc : c < 7) (hj : j < 9) :
    (mirrorHFM x).testBit (9 * c + j) = x.testBit (9 * (6 - c) + j) := by
  have key : ∀ i, i < 7 → (Nat.shiftLeft (Nat.land (Nat.shiftRight x (Nat.mul 9 (6 - i))) 511) (Nat.mul 9 i)).testBit (9 * c + j) =
      (decide (i = c) && x.testBit (9 * (6 - c) + j)) := by
    intro i hi
    rw [testBit_shiftLeft, testBit_land, testBit_511, testBit_shiftRight]
    have e : Nat.mul 9 i = 9 * i := rfl
    have e2 : Nat.mul 9 (6 - i) = 9 * (6 - i) := rfl
    rw [e, e2]
    by_cases h : i = c
    · subst h
      have e3 : 9 * i + j - 9 * i = j := by omega
      rw [decide_eq_true (by omega : 9 * i ≤ 9 * i + j), e3, decide_eq_true hj]; simp
    · rw [decide_eq_false h]
      by_cases h1 : 9 * i ≤ 9 * c + j
      · rw [decide_eq_false (by omega : ¬ 9 * c + j - 9 * i < 9)]; simp
      · rw [decide_eq_false h1]; simp
  cases hb : x.testBit (9 * (6 - c) + j)
  · cases hm : (mirrorHFM x).testBit (9 * c + j)
    · rfl
    · rw [mirrorH_or7] at hm
      obtain ⟨i, hi, h1⟩ := or7_testBit.mp hm
      rw [key i hi, hb] at h1; simp at h1
  · rw [mirrorH_or7]
    refine or7_testBit.mpr ⟨c, hc, ?_⟩
    rw [key c hc, hb]; simp

theorem dec_mirror (x : Nat) : SEq (dec196 (mirrorState196 x)) (mirS (dec196 x)) := by
  have hbd : ∀ i, 133 ≤ i → (mirrorB19 (state196B x)).testBit i = false := by
    intro p hp
    cases hb : (mirrorB19 (state196B x)).testBit p
    · rfl
    · exfalso
      rw [mirrorB_or7] at hb
      obtain ⟨i, hi, h1⟩ := or7_testBit.mp hb
      rw [testBit_shiftLeft, testBit_land, testBit_mask19] at h1
      have e : Nat.mul 19 i = 19 * i := rfl
      rw [e] at h1
      simp only [Bool.and_eq_true, decide_eq_true_iff] at h1
      omega
  refine SEq.trans (dec_pack hbd) ?_
  intro c hc
  refine ⟨fun r => ?_, ?_, ?_, ?_⟩
  · rw [dec_B, cs_mirrorB]
    have e : ((mirS (dec196 x)).B c r = 1) = ((dec (state196B x) (state196HFM x)).B (6 - c) r = 1) := rfl
    rw [e, dec_B]; exact ⟨fun h => h.2, fun h => ⟨hc, h⟩⟩
  · show colH9 _ c = colH9 _ (6 - c)
    apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_colH9, testBit_colH9]
    by_cases hi : i < 5
    · rw [testBit_mirrorH hc (by omega)]
    · rw [decide_eq_false hi]; rfl
  · show colF9 _ c = colF9 _ (6 - c)
    apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_colF9, testBit_colF9]
    by_cases hi : i < 2
    · have := @testBit_mirrorH (state196HFM x) c (5 + i) hc (by omega)
      rw [Nat.add_assoc, this, ← Nat.add_assoc]
    · rw [decide_eq_false hi]; rfl
  · show colM9 _ c = colM9 _ (6 - c)
    apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_colM9, testBit_colM9]
    by_cases hi : i < 2
    · have := @testBit_mirrorH (state196HFM x) c (7 + i) hc (by omega)
      rw [Nat.add_assoc, this, ← Nat.add_assoc]
    · rw [decide_eq_false hi]; rfl

end C4W7.Block
