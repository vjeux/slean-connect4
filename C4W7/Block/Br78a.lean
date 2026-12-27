import C4W7.Block.Dec
import C4W7.Block.Plan

/-!
# 接检查器（一）：黑方的格子、毒格、立即胜 (`C4W7.Block.Br78a`)
-/

namespace C4W7.Block

open C4W7 C4W7.PackTree C4W7.Check78Core

theorem ble_t {a b : Nat} : Nat.ble a b = true ↔ a ≤ b := ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩
theorem ble_f {a b : Nat} : Nat.ble a b = false ↔ b < a := by
  cases h : Nat.ble a b
  · exact ⟨fun _ => nat_ble_false h, fun _ => rfl⟩
  · exact ⟨fun h => (by cases h), fun h1 => (by have := ble_t.mp h; omega)⟩
theorem beq_t {a b : Nat} : Nat.beq a b = true ↔ a = b := ⟨Nat.eq_of_beq_eq_true, fun h => by subst h; exact Nat.beq_refl a⟩
theorem beq_f {a b : Nat} : Nat.beq a b = false ↔ a ≠ b := by
  cases h : Nat.beq a b
  · exact ⟨fun _ he => (by rw [beq_t.mpr he] at h; cases h), fun _ => rfl⟩
  · exact ⟨fun h => (by cases h), fun h1 => absurd (beq_t.mp h) h1⟩
theorem odd_t {a : Nat} : isOddN a = true ↔ a % 2 = 1 := by rw [isOddN_eq_mod, decide_eq_true_iff]
theorem odd_f {a : Nat} : isOddN a = false ↔ a % 2 = 0 := by
  rw [isOddN_eq_mod, decide_eq_false_iff_not]; omega

theorem cs_ite {b : Bool} {x c r : Nat} : Cs (if b then x else 0) c r ↔ b = true ∧ Cs x c r := by
  cases b
  · simp only [Bool.false_eq_true, ite_false, false_and, iff_false]; exact cs_zero
  · simp

theorem cs_hasBit {x c r : Nat} (hr : r < 19) : hasBit19 x c r = true ↔ Cs x c r := by
  unfold hasBit19 Cs
  rw [beq_t, land_one_eq_mod]
  have e : (x.testBit (19 * c + r) = true) ↔ Nat.shiftRight x (Nat.add (Nat.mul 19 c) r) % 2 = 1 := by
    have h : (Nat.shiftRight x (Nat.add (Nat.mul 19 c) r)).testBit 0 = x.testBit (19 * c + r + 0) := testBit_shiftRight x (19 * c + r) 0
    rw [Nat.add_zero] at h
    rw [← h, Nat.testBit_zero, decide_eq_true_iff]
  rw [e]; exact ⟨fun h => ⟨hr, h⟩, fun h => h.2⟩

theorem cs_two {x c R : Nat} (hR : R + 1 < 19) : twoBlackCol x R c = true ↔ Cs x c R ∧ Cs x c (R + 1) := by
  unfold twoBlackCol
  rw [beq_t]
  have hb : ∀ i, (Nat.land (Nat.shiftRight x (Nat.add (Nat.mul 19 c) R)) 3).testBit i = (x.testBit (19 * c + R + i) && decide (i < 2)) := by
    intro i; rw [testBit_land, testBit_3, testBit_shiftRight]; rfl
  constructor
  · intro h
    have h0 := hb 0; have h1 := hb 1
    rw [h] at h0 h1
    have e3 : (3 : Nat).testBit 0 = true := rfl
    have e4 : (3 : Nat).testBit 1 = true := rfl
    rw [e3] at h0; rw [e4] at h1
    have h0 := h0.symm; have h1 := h1.symm
    rw [Bool.and_eq_true] at h0 h1
    exact ⟨⟨by omega, h0.1⟩, by omega, h1.1⟩
  · rintro ⟨⟨_, h0⟩, _, h1⟩
    apply Nat.eq_of_testBit_eq; intro i
    rw [hb, testBit_3]
    match i with
    | 0 => rw [Nat.add_zero, h0]; rfl
    | 1 => rw [show 19 * c + R + 1 = 19 * c + (R + 1) by omega, h1]; rfl
    | i + 2 => rw [decide_eq_false (by omega)]; simp

/-! ## 线的上下两半 -/

theorem four_split0 {A : Nat → Nat → Prop} (R : Nat) (h : Four A) :
    Four (fun c r => A c r ∧ r ≤ R + 3) ∨ Four (fun c r => A c r ∧ R + 1 ≤ r) := by
  rcases h with ⟨c, r, hc, h⟩ | ⟨d, c, r, hc, h⟩
  · by_cases hr : r ≤ R
    · exact Or.inl (Or.inl ⟨c, r, hc, fun i hi => ⟨h i hi, by omega⟩⟩)
    · exact Or.inr (Or.inl ⟨c, r, hc, fun i hi => ⟨h i hi, by omega⟩⟩)
  · by_cases hr : r ≤ R
    · exact Or.inl (Or.inr ⟨d, c, r, hc, fun i hi => ⟨h i hi, by have := rowOf_le (d := d) (r := r) hi; omega⟩⟩)
    · exact Or.inr (Or.inr ⟨d, c, r, hc, fun i hi => ⟨h i hi, by have := rowOf_ge (d := d) (r := r) hi; omega⟩⟩)

theorem four_split {A : Nat → Nat → Prop} (R c0 r0 : Nat) (h : Four (fun c r => A c r ∨ Cell c0 r0 c r)) :
    Four A ∨ (r0 ≤ R + 3 ∧ Four (fun c r => (A c r ∧ r ≤ R + 3) ∨ Cell c0 r0 c r)) ∨
      (R + 1 ≤ r0 ∧ Four (fun c r => (A c r ∧ R + 1 ≤ r) ∨ Cell c0 r0 c r)) := by
  rcases h with ⟨c, r, hc, h⟩ | ⟨d, c, r, hc, h⟩
  · by_cases hx : ∃ i, i < 4 ∧ Cell c0 r0 c (r + i)
    · obtain ⟨j, hj, _, hj2⟩ := hx
      by_cases hr : r ≤ R
      · refine Or.inr (Or.inl ⟨by omega, Or.inl ⟨c, r, hc, fun i hi => ?_⟩⟩)
        exact (h i hi).imp (fun h => ⟨h, by omega⟩) id
      · refine Or.inr (Or.inr ⟨by omega, Or.inl ⟨c, r, hc, fun i hi => ?_⟩⟩)
        exact (h i hi).imp (fun h => ⟨h, by omega⟩) id
    · exact Or.inl (Or.inl ⟨c, r, hc, fun i hi => (h i hi).elim id fun h => absurd ⟨i, hi, h⟩ hx⟩)
  · by_cases hx : ∃ i, i < 4 ∧ Cell c0 r0 (c + i) (rowOf d r i)
    · obtain ⟨j, hj, _, hj2⟩ := hx
      have a1 := rowOf_le (d := d) (r := r) hj
      have a2 := rowOf_ge (d := d) (r := r) hj
      by_cases hr : r ≤ R
      · refine Or.inr (Or.inl ⟨by omega, Or.inr ⟨d, c, r, hc, fun i hi => ?_⟩⟩)
        exact (h i hi).imp (fun h => ⟨h, by have := rowOf_le (d := d) (r := r) hi; omega⟩) id
      · refine Or.inr (Or.inr ⟨by omega, Or.inr ⟨d, c, r, hc, fun i hi => ?_⟩⟩)
        exact (h i hi).imp (fun h => ⟨h, by have := rowOf_ge (d := d) (r := r) hi; omega⟩) id
    · exact Or.inl (Or.inr ⟨d, c, r, hc, fun i hi => (h i hi).elim id fun h => absurd ⟨i, hi, h⟩ hx⟩)

/-- 孤零零低两行以上的一格帮不上忙。 -/
theorem four_iso {A : Nat → Nat → Prop} {c0 r0 : Nat} (hA : ∀ c r, A c r → r0 + 2 ≤ r)
    (h : Four (fun c r => A c r ∨ Cell c0 r0 c r)) : Four A := by
  rcases h with ⟨c, r, hc, h⟩ | ⟨d, c, r, hc, h⟩
  · have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega); have h3 := h 3 (by omega)
    have key : ∀ i, i < 4 → A c (r + i) := by
      have f0 := fun h => hA c (r + 0) h; have f1 := fun h => hA c (r + 1) h
      have f2 := fun h => hA c (r + 2) h; have f3 := fun h => hA c (r + 3) h
      intro i hi
      refine (h i hi).elim id fun hc => ?_
      exfalso
      unfold Cell at h0 h1 h2 h3 hc
      have g0 : r0 + 2 ≤ r + 0 ∨ r + 0 = r0 := h0.imp f0 And.right
      have g1 : r0 + 2 ≤ r + 1 ∨ r + 1 = r0 := h1.imp f1 And.right
      have g2 : r0 + 2 ≤ r + 2 ∨ r + 2 = r0 := h2.imp f2 And.right
      have g3 : r0 + 2 ≤ r + 3 ∨ r + 3 = r0 := h3.imp f3 And.right
      omega
    exact Or.inl ⟨c, r, hc, key⟩
  · refine Or.inr ⟨d, c, r, hc, fun i hi => ?_⟩
    have g : ∀ j, j < 4 → r0 + 2 ≤ rowOf d r j ∨ (c + j = c0 ∧ rowOf d r j = r0) := fun j hj => (h j hj).imp (hA _ _) id
    refine (h i hi).elim id fun hc => ?_
    exfalso
    unfold Cell at hc
    have g0 := g 0 (by omega); have g1 := g 1 (by omega); have g2 := g 2 (by omega); have g3 := g 3 (by omega)
    unfold rowOf at g0 g1 g2 g3 hc
    by_cases d0 : d = 0
    · simp only [d0, ite_true] at g0 g1 g2 g3 hc; omega
    · by_cases d1 : d = 1
      · simp only [d1, show (1 : Nat) ≠ 0 by omega, ite_true, ite_false] at g0 g1 g2 g3 hc; omega
      · simp only [d0, d1, ite_false] at g0 g1 g2 g3 hc; omega

/-! ## 黑方辅助位板 -/

variable {g : BCfg} {cfg : C78Cfg} {B x : Nat}

/-- `computeEarly19` 的函数式写法。 -/
def earlyF (cfg : C78Cfg) (B : Nat) (h : Nat → Nat) : Nat :=
  if !cfg.hasFreeInBlock then 0
  else or7 fun c => if Nat.beq (h c) (Nat.add cfg.R 2) && twoBlackCol B cfg.R c then
    Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) (Nat.add cfg.R 1)) else 0

theorem early_eq (h : Nat → Nat) : computeEarly19 cfg B (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) = earlyF cfg B h := rfl

/-- 配置对应。 -/
structure CfgR (g : BCfg) (cfg : C78Cfg) : Prop where
  R : cfg.R = g.R
  free : cfg.hasFreeInBlock = g.free
  T : cfg.T = g.T
  R12 : g.R + 6 ≤ 18
  T18 : g.T ≤ 18

theorem cs_early (hc : CfgR g cfg) {h : Nat → Nat} {c r : Nat} :
    Cs (earlyF cfg B h) c r ↔ c < 7 ∧ g.free = true ∧ h c = g.R + 2 ∧ Cs B c g.R ∧ Cs B c (g.R + 1) ∧ r = g.R + 1 := by
  have hR := hc.R12
  unfold earlyF
  rw [hc.free, hc.R]
  cases hf : g.free
  · simp only [Bool.not_false, ite_true, Bool.false_eq_true, false_and, and_false, iff_false]; exact cs_zero
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, true_and]
    rw [cs_or7' (S := fun i r => h i = g.R + 2 ∧ Cs B i g.R ∧ Cs B i (g.R + 1) ∧ r = g.R + 1)]
    intro i _ c r
    rw [cs_ite, Bool.and_eq_true, beq_t, cs_two (by omega), cs_bit (by show g.R + 1 < 19; omega)]
    constructor
    · rintro ⟨⟨a, b, d⟩, e, f⟩; exact ⟨e, a, b, d, f⟩
    · rintro ⟨e, a, b, d, f⟩; exact ⟨⟨a, b, d⟩, e, f⟩

theorem cs_noearly (hc : CfgR g cfg) {h : Nat → Nat} {c r : Nat} (hx : Cs (Nat.xor B (earlyF cfg B h)) c r) :
    Cs B c r ∧ ¬ Cs (earlyF cfg B h) c r := by
  rcases cs_xor.mp hx with h1 | ⟨h1, h2⟩
  · exact h1
  · exfalso
    have := (cs_early hc).mp h2
    rw [this.2.2.2.2.2] at h1; exact h1 this.2.2.2.2.1

theorem bd_xor {a b : Nat} (h : Bd a) (h' : Bd b) : Bd (Nat.xor a b) := by
  intro p hp
  rw [testBit_xor] at hp
  cases ha : a.testBit p
  · rw [ha] at hp; exact h' p (by simpa using hp)
  · exact h p ha

theorem bd_ite {b : Bool} {a : Nat} (h : b = true → Bd a) : Bd (if b then a else 0) := by
  cases b
  · exact bd_zero
  · exact h rfl

theorem bd_noearly (hc : CfgR g cfg) (hB : Bd B) {h : Nat → Nat} : Bd (Nat.xor B (earlyF cfg B h)) := by
  refine bd_xor hB ?_
  have hR := hc.R12
  have e := hc.R
  unfold earlyF
  split
  · exact bd_zero
  · exact bd_or7 fun i hi => bd_ite fun _ => bd_bit hi (by show cfg.R + 1 < 18; omega)

theorem bLow_sound (hc : CfgR g cfg) {c r : Nat} (h : Cs (buildBLow cfg B x) c r) :
    c < 7 ∧ BLc g ((dec B x).B c) (colM9 x c) r := by
  have hR := hc.R12
  have hm := colM9_lt x c
  have e : buildBLow cfg B x = Nat.lor (Nat.land B (rowsMask19 0 (Nat.add cfg.R 4))) (or7 fun c =>
      if Nat.beq (colM9 x c) 0 then 0 else if Nat.beq (colM9 x c) 2 then
        Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) cfg.R)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) (Nat.add cfg.R 2)))
      else Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) (Nat.add cfg.R 1))) := rfl
  rw [e, hc.R] at h
  unfold BLc
  rcases cs_lor.mp h with h | h
  · obtain ⟨h1, h2⟩ := cs_land.mp h
    have h2 := (cs_rows (by show g.R + 4 ≤ 19; omega)).mp h2
    have : r < g.R + 4 := h2.2.2
    exact ⟨h2.1, Or.inl ⟨dec_B.mpr h1, by omega⟩⟩
  · obtain ⟨i, hi, h⟩ := cs_or7.mp h
    by_cases m0 : colM9 x i = 0
    · rw [ite_eq_left (beq_t.mpr m0)] at h; exact absurd h cs_zero
    · rw [ite_eq_right (fun h => m0 (beq_t.mp h))] at h
      by_cases m2 : colM9 x i = 2
      · rw [ite_eq_left (beq_t.mpr m2)] at h
        rcases cs_lor.mp h with h | h
        · obtain ⟨rfl, rfl⟩ := (cs_bit (by omega)).mp h
          exact ⟨hi, Or.inr (Or.inr ⟨m2, Or.inl rfl⟩)⟩
        · obtain ⟨rfl, rfl⟩ := (cs_bit (by show g.R + 2 < 19; omega)).mp h
          exact ⟨hi, Or.inr (Or.inr ⟨m2, Or.inr rfl⟩)⟩
      · rw [ite_eq_right (fun h => m2 (beq_t.mp h))] at h
        obtain ⟨rfl, rfl⟩ := (cs_bit (by show g.R + 1 < 19; omega)).mp h
        exact ⟨hi, Or.inr (Or.inl ⟨by omega, rfl⟩)⟩

theorem early_of (hc : CfgR g cfg) {c r : Nat} (h7 : c < 7) (h : Early g ((dec B x).B c) (colH9 x c) r) :
    Cs (earlyF cfg B (colH9 x)) c r := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact (cs_early hc).mpr ⟨h7, h1, h2, dec_B.mp h3, dec_B.mp h4, h5⟩

theorem bUp_sound (hc : CfgR g cfg) {c r : Nat} (h : Cs (buildBUp cfg B (earlyF cfg B (colH9 x)) x) c r) :
    c < 7 ∧ BUc g ((dec B x).B c) (colH9 x c) (colM9 x c) r := by
  have hR := hc.R12
  have hT := hc.T18
  have e : buildBUp cfg B (earlyF cfg B (colH9 x)) x =
      Nat.lor (Nat.land (Nat.xor B (earlyF cfg B (colH9 x))) (rowsMask19 (Nat.add cfg.R 1) cfg.T)) (or7 fun c =>
      if Nat.ble (Nat.add cfg.R 5) (colH9 x c) && !(Nat.beq (colM9 x c) 0) then
        Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) (if Nat.beq (colM9 x c) 1 then Nat.add cfg.R 2 else Nat.add cfg.R 3))
      else 0) := rfl
  rw [e, hc.R, hc.T] at h
  unfold BUc
  rcases cs_lor.mp h with h | h
  · obtain ⟨h1, h2⟩ := cs_land.mp h
    have h2 := (cs_rows (by omega)).mp h2
    have h1 := cs_noearly hc h1
    have : g.R + 1 ≤ r := h2.2.1
    exact ⟨h2.1, Or.inl ⟨dec_B.mpr h1.1, this, fun h => h1.2 (early_of hc h2.1 h)⟩⟩
  · obtain ⟨i, hi, h⟩ := cs_or7.mp h
    obtain ⟨h1, h⟩ := cs_ite.mp h
    rw [Bool.and_eq_true, ble_t, Bool.not_eq_true', beq_f] at h1
    have h5 : g.R + 5 ≤ colH9 x i := h1.1
    by_cases m1 : colM9 x i = 1
    · rw [ite_eq_left (beq_t.mpr m1)] at h
      obtain ⟨rfl, rfl⟩ := (cs_bit (by show g.R + 2 < 19; omega)).mp h
      exact ⟨hi, Or.inr ⟨h5, Or.inl ⟨m1, rfl⟩⟩⟩
    · rw [ite_eq_right (fun h => m1 (beq_t.mp h))] at h
      obtain ⟨rfl, rfl⟩ := (cs_bit (by show g.R + 3 < 19; omega)).mp h
      exact ⟨hi, Or.inr ⟨h5, Or.inr ⟨by omega, rfl⟩⟩⟩

theorem low_blk (hc : CfgR g cfg) {b : Bool} {r : Nat} :
    (if b then Nat.sub (rangeMask cfg.R (Nat.add cfg.R 4)) (Nat.shiftLeft 1 cfg.R) else rangeMask cfg.R (Nat.add cfg.R 4)).testBit r = true ↔
      g.R ≤ r ∧ r < g.R + 4 ∧ ¬ (b = true ∧ r = g.R) := by
  rw [hc.R]
  have e : Nat.add g.R 4 = g.R + 4 := rfl
  cases b
  · simp only [Bool.false_eq_true, ite_false, false_and, not_false_iff, and_true]
    rw [testBit_rangeMask, decide_eq_true_iff, e]
  · simp only [ite_true, true_and]
    rw [testBit_sub_of_subset, testBit_rangeMask, testBit_pow2, Bool.and_eq_true, decide_eq_true_iff, Bool.not_eq_true',
      decide_eq_false_iff_not, e, and_assoc]
    intro i hi
    rw [testBit_pow2, decide_eq_true_iff] at hi
    rw [testBit_rangeMask, decide_eq_true_iff, e]; omega

theorem bMid_sound (hc : CfgR g cfg) {mc c r : Nat} (hmc : mc < 7) (hm : colM9 x mc = 1 ∨ colM9 x mc = 2)
    (h : Cs (buildBMid cfg B x mc) c r) :
    c < 7 ∧ (BPc g ((dec B x).B c) (colH9 x c) r ∨ (c = mc ∧ BXc g (colM9 x mc) r)) := by
  have hR := hc.R12
  have e : buildBMid cfg B x mc = Nat.lor (Nat.land B (or7 fun c =>
        if Nat.ble (Nat.add cfg.R 5) (colH9 x c) then Nat.shiftLeft
          (if cfg.hasFreeInBlock && twoBlackCol B cfg.R c then Nat.sub (rangeMask cfg.R (Nat.add cfg.R 4)) (Nat.shiftLeft 1 cfg.R)
            else rangeMask cfg.R (Nat.add cfg.R 4)) (Nat.mul 19 c) else 0))
      (if Nat.beq (colM9 x mc) 2 then
        Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 mc) (Nat.add cfg.R 2))) (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 mc) (Nat.add cfg.R 3)))
      else Nat.shiftLeft 1 (Nat.add (Nat.mul 19 mc) (Nat.add cfg.R 2))) := rfl
  rw [e] at h
  rcases cs_lor.mp h with h | h
  · obtain ⟨h1, h2⟩ := cs_land.mp h
    obtain ⟨i, hi, h⟩ := cs_or7.mp h2
    obtain ⟨h3, h⟩ := cs_ite.mp h
    have hl : Low19 (if cfg.hasFreeInBlock && twoBlackCol B cfg.R i then Nat.sub (rangeMask cfg.R (Nat.add cfg.R 4)) (Nat.shiftLeft 1 cfg.R)
            else rangeMask cfg.R (Nat.add cfg.R 4)) := fun j hj => by have := (low_blk hc).mp hj; omega
    obtain ⟨rfl, h⟩ := (cs_col hl).mp h
    have h4 := (low_blk hc).mp h
    rw [ble_t, hc.R] at h3
    refine ⟨hi, Or.inl ⟨h3, dec_B.mpr h1, h4.1, h4.2.1, fun h5 => h4.2.2 ⟨?_, h5.2.2.2⟩⟩⟩
    rw [Bool.and_eq_true, hc.free, hc.R, cs_two (by omega)]
    exact ⟨h5.1, dec_B.mp h5.2.1, dec_B.mp h5.2.2.1⟩
  · rw [hc.R] at h
    have e2 : Nat.add g.R 2 = g.R + 2 := rfl
    have e3 : Nat.add g.R 3 = g.R + 3 := rfl
    unfold BXc
    by_cases m2 : colM9 x mc = 2
    · rw [ite_eq_left (beq_t.mpr m2)] at h
      rcases cs_lor.mp h with h | h
      · obtain ⟨rfl, rfl⟩ := (cs_bit (by omega)).mp h
        exact ⟨hmc, Or.inr ⟨rfl, Or.inr ⟨m2, Or.inl rfl⟩⟩⟩
      · obtain ⟨rfl, rfl⟩ := (cs_bit (by omega)).mp h
        exact ⟨hmc, Or.inr ⟨rfl, Or.inr ⟨m2, Or.inr rfl⟩⟩⟩
    · rw [ite_eq_right (fun h => m2 (beq_t.mp h))] at h
      obtain ⟨rfl, rfl⟩ := (cs_bit (by omega)).mp h
      exact ⟨hmc, Or.inr ⟨rfl, Or.inl ⟨by omega, rfl⟩⟩⟩

theorem bd_bLow (hc : CfgR g cfg) (hB : Bd B) : Bd (buildBLow cfg B x) := by
  have hR := hc.R12
  have e := hc.R
  have b0 : ∀ c, c < 7 → ∀ j, j ≤ 5 → Bd (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) (Nat.add cfg.R j))) := fun c h j hj =>
    bd_bit h (by show cfg.R + j < 18; omega)
  refine bd_lor (bd_land hB) (bd_or7 (a := fun c =>
      if Nat.beq (colM9 x c) 0 then 0 else if Nat.beq (colM9 x c) 2 then
        Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) cfg.R)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) (Nat.add cfg.R 2)))
      else Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) (Nat.add cfg.R 1))) fun i hi => ?_)
  split
  · exact bd_zero
  · split
    · exact bd_lor (b0 i hi 0 (by omega)) (b0 i hi 2 (by omega))
    · exact b0 i hi 1 (by omega)

theorem bd_bUp (hc : CfgR g cfg) (hB : Bd B) : Bd (buildBUp cfg B (earlyF cfg B (colH9 x)) x) := by
  have hR := hc.R12
  have e := hc.R
  have b0 : ∀ c, c < 7 → ∀ j, j ≤ 5 → Bd (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) (Nat.add cfg.R j))) := fun c h j hj =>
    bd_bit h (by show cfg.R + j < 18; omega)
  refine bd_lor (bd_land (bd_noearly hc hB)) (bd_or7 (a := fun c =>
      if Nat.ble (Nat.add cfg.R 5) (colH9 x c) && !(Nat.beq (colM9 x c) 0) then
        Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) (if Nat.beq (colM9 x c) 1 then Nat.add cfg.R 2 else Nat.add cfg.R 3))
      else 0) fun i hi => bd_ite fun _ => ?_)
  split
  · exact b0 i hi 2 (by omega)
  · exact b0 i hi 3 (by omega)

theorem bd_bMid (hc : CfgR g cfg) (hB : Bd B) {mc : Nat} (hmc : mc < 7) : Bd (buildBMid cfg B x mc) := by
  have hR := hc.R12
  have e := hc.R
  have b0 : ∀ c, c < 7 → ∀ j, j ≤ 5 → Bd (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) (Nat.add cfg.R j))) := fun c h j hj =>
    bd_bit h (by show cfg.R + j < 18; omega)
  unfold buildBMid
  refine bd_lor (bd_land hB) ?_
  split
  · exact bd_lor (b0 mc hmc 2 (by omega)) (b0 mc hmc 3 (by omega))
  · exact b0 mc hmc 2 (by omega)

/-! ## 证据 -/

theorem src0 (hc : CfgR g cfg) (hB : Bd B) {c r : Nat} (h7 : c < 7) (hr : r < 18)
    (h : realFourLit (Nat.lor (Nat.xor B (earlyF cfg B (colH9 x))) (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) r))) = true) :
    BadB g (dec B x) ∨ (r ≤ g.R + 3 ∧ LowW g (dec B x) c r) ∨ (g.R + 1 ≤ r ∧ UpW g (dec B x) c r) := by
  have h1 := four_true (bd_lor (bd_noearly hc hB) (bd_bit h7 hr)) h
  have h2 : Four (fun c' r' => (c' < 7 ∧ Cs B c' r' ∧ ¬ Early g ((dec B x).B c') (colH9 x c') r') ∨ Cell c r c' r') := by
    refine h1.mono fun c' r' hc' h => ?_
    rcases cs_lor.mp h with h | h
    · have := cs_noearly hc h
      exact Or.inl ⟨hc', this.1, fun h => this.2 (early_of hc hc' h)⟩
    · exact Or.inr ((cs_bit (by omega)).mp h)
  rcases four_split g.R c r h2 with h3 | ⟨hr, h3⟩ | ⟨hr, h3⟩
  · rcases four_split0 g.R h3 with h4 | h4
    · exact Or.inl (Or.inl (h4.mono fun c' r' _ h => Or.inl ⟨dec_B.mpr h.1.2.1, h.2⟩))
    · exact Or.inl (Or.inr (h4.mono fun c' r' _ h => Or.inl ⟨dec_B.mpr h.1.2.1, h.2, h.1.2.2⟩))
  · exact Or.inr (Or.inl ⟨hr, h3.mono fun c' r' _ h => h.imp (fun h => Or.inl ⟨dec_B.mpr h.1.2.1, h.2⟩) id⟩)
  · exact Or.inr (Or.inr ⟨hr, h3.mono fun c' r' _ h => h.imp (fun h => Or.inl ⟨dec_B.mpr h.1.2.1, h.2, h.1.2.2⟩) id⟩)

theorem src1 (hc : CfgR g cfg) (hB : Bd B) {c r dir off : Nat} (h7 : c < 7) (hr : r < 18)
    (h : checkAt3 (buildBLow cfg B x) (Nat.add (Nat.mul 19 c) r) dir off = true) : LowW g (dec B x) c r :=
  (check3 (bd_bLow hc hB) h7 hr h).mono fun _ _ _ h => h.imp (fun h => (bLow_sound hc h).2) id

theorem src2 (hc : CfgR g cfg) (hB : Bd B) {c r dir off : Nat} (h7 : c < 7) (hr : r < 18)
    (h : checkAt3 (buildBUp cfg B (earlyF cfg B (colH9 x)) x) (Nat.add (Nat.mul 19 c) r) dir off = true) : UpW g (dec B x) c r :=
  (check3 (bd_bUp hc hB) h7 hr h).mono fun _ _ _ h => h.imp (fun h => (bUp_sound hc h).2) id

theorem src3 (hc : CfgR g cfg) (hB : Bd B) {c r dir off mc : Nat} (h7 : c < 7) (hr : r < 18) (hmc : mc < 7)
    (hm : colM9 x mc = 1 ∨ colM9 x mc = 2)
    (h : checkAt3 (buildBMid cfg B x mc) (Nat.add (Nat.mul 19 c) r) dir off = true) : MidW g (dec B x) c r :=
  ⟨mc, hmc, hm, (check3 (bd_bMid hc hB hmc) h7 hr h).mono fun _ _ _ h => by
    rcases h with h | h
    · exact (bMid_sound hc hmc hm h).2.imp id Or.inl
    · exact Or.inr (Or.inr h)⟩

theorem upW_low {s : ASt} {c r : Nat} (hr : r + 1 ≤ g.R) (h : UpW g s c r) : BadB g s := by
  refine Or.inr (four_iso (r0 := r) (c0 := c) (fun c' r' h' => ?_) h)
  unfold BUc at h'; omega

theorem now_of {s : ASt} {c r : Nat} (hr : r ≤ g.R ∨ g.R + 4 ≤ r)
    (h : BadB g s ∨ (r ≤ g.R + 3 ∧ LowW g s c r) ∨ (g.R + 1 ≤ r ∧ UpW g s c r)) : NowW g s c r := by
  rcases h with h | ⟨h1, h⟩ | ⟨h1, h⟩
  · exact Or.inr (Or.inr h)
  · exact Or.inl ⟨by omega, h⟩
  · exact Or.inr (Or.inl ⟨by omega, h⟩)

theorem bw_of {s : ASt} {c r : Nat}
    (h : BadB g s ∨ (r ≤ g.R + 3 ∧ LowW g s c r) ∨ (g.R + 1 ≤ r ∧ UpW g s c r)) : BW g s c r := by
  rcases h with h | h | ⟨h1, h⟩
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

theorem vNow (hc : CfgR g cfg) (hB : Bd B) {am : Bool} {c r ps : Nat} {o : Nat × Nat} (h7 : c < 7)
    (h : verifyBlackCell78 cfg B (earlyF cfg B (colH9 x)) x am true c r ps = some o) (hr : r ≤ g.R ∨ g.R + 4 ≤ r) :
    colH9 x c ≤ r ∧ r < g.T ∧ NowW g (dec B x) c r := by
  have hT := hc.T18
  unfold verifyBlackCell78 at h
  simp only [ite_true] at h
  split at h
  · cases h
  · rename_i h0
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, ble_f, hc.T] at h0
    have h1 : r < g.T := h0.1.1
    have h2 : colH9 x c < r + 1 := h0.1.2
    refine ⟨by omega, h1, ?_⟩
    split at h
    · split at h
      · rename_i h3
        exact now_of hr (src0 hc hB h7 (by omega) h3)
      · cases h
    · split at h
      · split at h
        · rename_i h3
          rw [Bool.and_eq_true, ble_t, hc.R] at h3
          have h4 : r + 1 ≤ g.R + 4 := h3.1
          exact Or.inl ⟨by omega, src1 hc hB h7 (by omega) h3.2⟩
        · cases h
      · split at h
        · split at h
          · rename_i h3
            simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, ble_t, hc.R] at h3
            have h4 := src2 hc hB h7 (by omega) h3.2
            rcases h3.1.2 with h5 | h5
            · exact Or.inr (Or.inr (upW_low h5 h4))
            · exact Or.inr (Or.inl ⟨h5, h4⟩)
          · cases h
        · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false] at h
          cases h

theorem vAny (hc : CfgR g cfg) (hB : Bd B) {am : Bool} {c r ps src ps' : Nat} (h7 : c < 7)
    (h : verifyBlackCell78 cfg B (earlyF cfg B (colH9 x)) x am false c r ps = some (src, ps')) :
    colH9 x c ≤ r ∧ r < g.T ∧ ¬ (colM9 x c ≠ 0 ∧ g.R ≤ r ∧ r < g.R + 4) ∧ BW g (dec B x) c r ∧
      (src = 1 → r ≤ g.R + 3 ∧ LowW g (dec B x) c r) := by
  have hT := hc.T18
  unfold verifyBlackCell78 at h
  simp only [Bool.false_eq_true, ite_false] at h
  split at h
  · cases h
  · rename_i h0
    simp only [Bool.or_eq_true, not_or, hc.T, hc.R, Bool.and_eq_true, Bool.not_eq_true', beq_f, ble_t] at h0
    have h1 : r < g.T := Nat.lt_of_not_le h0.1.1
    have h2 : colH9 x c < r + 1 := Nat.lt_of_not_le h0.1.2
    have h2' : ¬ (colM9 x c ≠ 0 ∧ g.R ≤ r ∧ r < g.R + 4) := fun h => h0.2 ⟨⟨h.1, h.2.1⟩, h.2.2⟩
    refine ⟨by omega, h1, h2', ?_⟩
    split at h
    · split at h
      · rename_i h3
        cases h
        exact ⟨bw_of (src0 hc hB h7 (by omega) h3), fun h => by cases h⟩
      · cases h
    · split at h
      · split at h
        · rename_i h3
          rw [Bool.and_eq_true, ble_t, hc.R] at h3
          have h4 : r + 1 ≤ g.R + 4 := h3.1
          have h5 : r ≤ g.R + 3 ∧ LowW g (dec B x) c r := ⟨by omega, src1 hc hB h7 (by omega) h3.2⟩
          exact ⟨Or.inl h5, fun _ => h5⟩
        · cases h
      · rename_i hs1
        split at h
        · split at h
          · rename_i h3
            simp only [Bool.and_eq_true] at h3
            cases h
            exact ⟨Or.inr (Or.inl (src2 hc hB h7 (by omega) h3.2)), fun h => by cases h⟩
          · cases h
        · split at h
          · rename_i h6
            split at h
            · rename_i h3
              simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true, ble_t, beq_t, hc.R] at h3 h6
              cases h
              have h4 : g.R ≤ r ∧ r < g.R + 4 := ⟨h3.1.1.2, h3.1.2⟩
              have h9 : Nat.land ps 15 ≤ 9 := h6.2
              refine ⟨Or.inr (Or.inr (Or.inl ⟨h4.1, h4.2, src3 hc hB h7 (by omega) ?_ ?_ h3.2⟩)), fun h => absurd (beq_t.mpr h) hs1⟩
              · show Nat.land ps 15 - 3 < 7; omega
              · exact h3.1.1.1.imp id And.right
            · cases h
          · cases h

theorem fast_ok (hc : CfgR g cfg) {c py : Nat} (hL : py < g.T → py < g.LOW) (hB : Bd B) (h7 : c < 7)
    (h : fastPoisonValid78 cfg B (earlyF cfg B (colH9 x)) c (colH9 x c) (colF9 x c) (colM9 x c) py = true) :
    PoiOK g (dec B x) c py py := by
  have hT := hc.T18
  unfold fastPoisonValid78 at h
  by_cases h0 : py = 0
  · subst h0; exact ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩
  · rw [ite_eq_right (fun h => h0 (beq_t.mp h))] at h
    dsimp only at h
    split at h
    · cases h
    · rename_i h1
      unfold live78 at h1
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false, hc.T, hc.R, Bool.and_eq_true, beq_f, ble_t, beq_t, land_one_eq_mod] at h1
      obtain ⟨⟨⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, h6⟩, h7'⟩ := h1
      have h4 : colH9 x c < py := Nat.lt_of_not_le h4
      have h8 : ¬ (colM9 x c ≠ 0 ∧ g.R ≤ py ∧ py < g.R + 4) := fun h => h7' ⟨⟨h.1, h.2.1⟩, h.2.2⟩
      by_cases hl : py ≤ g.R + 3
      · have hl' : LowW g (dec B x) c py ∨ BadB g (dec B x) := by
          rw [ite_eq_left (ble_t.mpr (by rw [hc.R]; show py + 1 ≤ g.R + 4; omega))] at h
          have h9 := four_true (bd_lor (bd_land hB) (bd_bit h7 (by omega))) h
          rw [hc.R] at h9
          refine Or.inl (h9.mono fun c' r' _ h => ?_)
          rcases cs_lor.mp h with h | h
          · obtain ⟨a, b⟩ := cs_land.mp h
            have b := (cs_rows (by have := hc.R12; show g.R + 4 ≤ 19; omega)).mp b
            have : r' < g.R + 4 := b.2.2
            exact Or.inl (Or.inl ⟨dec_B.mpr a, by omega⟩)
          · exact Or.inr ((cs_bit (by omega)).mp h)
        refine ⟨fun _ => ⟨h4, fun h => h6 h, by omega, h2, h8, ?_⟩, fun _ => ⟨h0, h4, fun h => h6 h, h8, fun _ => ⟨hl, hl'⟩⟩⟩
        rcases hl' with h | h
        · exact Or.inl ⟨hl, h⟩
        · exact Or.inr (Or.inr (Or.inr h))
      · rw [ite_eq_right (fun h => by have h := ble_t.mp h; rw [hc.R] at h; have : py + 1 ≤ g.R + 4 := h; omega)] at h
        have h9 := src0 hc hB h7 (by omega) h
        exact ⟨fun _ => ⟨h4, fun h => h6 h, by omega, h2, h8, bw_of h9⟩, fun _ => ⟨h0, h4, fun h => h6 h, h8, fun h => by omega⟩⟩

theorem ext_ok (hc : CfgR g cfg) (hB : Bd B) {am : Bool} {c ps pa pl ps' : Nat} (hL : pa < g.T → pa < g.LOW) (h7 : c < 7)
    (h : readExtPoisonCol78 cfg B (earlyF cfg B (colH9 x)) x am c (colH9 x c) (colF9 x c) (colM9 x c) ps = some (pa, pl, ps')) :
    PoiOK g (dec B x) c pa pl := by
  have hT := hc.T18
  have hR := hc.R12
  unfold readExtPoisonCol78 at h
  dsimp only at h
  generalize Nat.land ps 31 = py at h
  split at h
  · cases h; exact ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩
  · rename_i h0
    rw [beq_t] at h0
    split at h
    · cases h
    · rename_i h1
      unfold live78 at h1
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false, hc.T, Bool.and_eq_true, ble_t, beq_t, land_one_eq_mod] at h1
      obtain ⟨⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, h6⟩ := h1
      have h4 : colH9 x c < py := Nat.lt_of_not_le h4
      split at h
      · cases h
      · rename_i src ps2 hv
        obtain ⟨_, a2, a3, a4, a5⟩ := vAny hc hB h7 hv
        have ha : py < g.LOW → ∀ pl, (pl ≠ 0 → colH9 x c < pl ∧ pl % 2 ≠ colH9 x c % 2 ∧ ¬ (colM9 x c ≠ 0 ∧ g.R ≤ pl ∧ pl < g.R + 4) ∧
            (py < g.R + 4 → pl ≤ g.R + 3 ∧ (LowW g (dec B x) c pl ∨ BadB g (dec B x)))) → PoiOK g (dec B x) c py pl :=
          fun hLy pl hp => ⟨fun _ => ⟨h4, h6, hLy, h2, a3, a4⟩, fun h => ⟨h0, hp h⟩⟩
        split at h
        · rename_i h7'
          rw [ble_t, hc.R] at h7'
          have h7' : g.R + 4 ≤ py := h7'
          cases h; exact ha (hL a2) _ fun _ => ⟨h4, h6, a3, fun h => by omega⟩
        · split at h
          · rename_i h8
            have := a5 (beq_t.mp h8)
            cases h; exact ha (hL a2) _ fun _ => ⟨h4, h6, a3, fun h => ⟨this.1, Or.inl this.2⟩⟩
          · split at h
            · rename_i h9
              cases h
              exact ha (hL a2) _ fun h => absurd rfl h
            · generalize Nat.land ps2 31 = pyL at h
              split at h
              · cases h
              · rename_i h10
                simp only [Bool.or_eq_true, not_or, hc.R, Bool.and_eq_true, Bool.not_eq_true', beq_f, ble_t, beq_t, land_one_eq_mod] at h10
                obtain ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩ := h10
                have b1 : colH9 x c < pyL := Nat.lt_of_not_le b1
                have b2 : pyL < g.R + 4 := Nat.lt_of_not_le b2
                have b4 : ¬ (colM9 x c ≠ 0 ∧ g.R ≤ pyL ∧ pyL < g.R + 4) := fun h => b4 ⟨⟨h.1, h.2.1⟩, h.2.2⟩
                split at h
                · split at h
                  · rename_i h11
                    cases h
                    refine ha (hL a2) _ fun _ => ⟨b1, b3, b4, fun _ => ⟨by omega, Or.inl ?_⟩⟩
                    have h9 := four_true (bd_lor (bd_land hB) (bd_bit h7 (by omega))) h11
                    rw [hc.R] at h9
                    refine h9.mono fun c' r' _ h => ?_
                    rcases cs_lor.mp h with h | h
                    · obtain ⟨a, b⟩ := cs_land.mp h
                      have b := (cs_rows (by show g.R + 4 ≤ 19; omega)).mp b
                      have : r' < g.R + 4 := b.2.2
                      exact Or.inl (Or.inl ⟨dec_B.mpr a, by omega⟩)
                    · exact Or.inr ((cs_bit (by omega)).mp h)
                  · cases h
                · split at h
                  · rename_i h11
                    cases h
                    exact ha (hL a2) _ fun _ => ⟨b1, b3, b4, fun _ => ⟨by omega, Or.inl (src1 hc hB h7 (by omega) h11)⟩⟩
                  · cases h

end C4W7.Block
