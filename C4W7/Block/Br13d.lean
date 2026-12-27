import C4W7.Block.Br13c

/-!
# 接 `check13`（四）：`inBlockModel13` 就是中心对之后的换写 (`C4W7.Block.Br13d`)
-/

namespace C4W7.Block

open C4W7 C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core
open C4W7.Check5Core (colH colF setColHF packState175 stateB stateHF isLive5 isSealed5 nextCellCol19 mirrorState175
  applySealMask boardMask19Fast mask42)

variable {B x : Nat}

section
variable {bc h f : Nat} {Bc : Nat → Nat} {b' h' f' m' : Nat}

theorem up_bit (hbc : ∀ r, bc.testBit r = true ↔ Bc r = 1) {v : Nat} (h : Nat.shiftRight bc 6 = v) (i : Nat) :
    Bc (6 + i) = 1 ↔ v.testBit i = true := by
  rw [← hbc, ← h, testBit_shiftRight]

theorem up_bit4 (hbc : ∀ r, bc.testBit r = true ↔ Bc r = 1) {v : Nat} (h : Nat.land (Nat.shiftRight bc 6) 15 = v) {i : Nat} (hi : i < 4) :
    Bc (6 + i) = 1 ↔ v.testBit i = true := by
  rw [← hbc, ← h, testBit_land, testBit_15, decide_eq_true hi, Bool.and_true, testBit_shiftRight]

theorem up_bit6 (hbc : ∀ r, bc.testBit r = true ↔ Bc r = 1) {v : Nat} (h : Nat.land (Nat.shiftRight bc 6) 63 = v) {i : Nat} (hi : i < 6) :
    Bc (6 + i) = 1 ↔ v.testBit i = true := by
  rw [← hbc, ← h, testBit_land, testBit_63, decide_eq_true hi, Bool.and_true, testBit_shiftRight]

theorem pat4_of (hbc : ∀ r, bc.testBit r = true ↔ Bc r = 1)
    (h : Nat.land (Nat.shiftRight bc 6) 15 = 10 ∨ Nat.land (Nat.shiftRight bc 6) 15 = 5) : Pat4 Bc := by
  rcases h with h | h
  · exact Or.inl ⟨fun a => absurd ((up_bit4 hbc h (i := 0) (by omega)).mp a) (by decide), (up_bit4 hbc h (i := 1) (by omega)).mpr (by decide),
      fun a => absurd ((up_bit4 hbc h (i := 2) (by omega)).mp a) (by decide), (up_bit4 hbc h (i := 3) (by omega)).mpr (by decide)⟩
  · exact Or.inr ⟨(up_bit4 hbc h (i := 0) (by omega)).mpr (by decide), fun a => absurd ((up_bit4 hbc h (i := 1) (by omega)).mp a) (by decide),
      (up_bit4 hbc h (i := 2) (by omega)).mpr (by decide), fun a => absurd ((up_bit4 hbc h (i := 3) (by omega)).mp a) (by decide)⟩

theorem low6 (hbc : ∀ r, bc.testBit r = true ↔ Bc r = 1) (r : Nat) : (Nat.land bc 63).testBit r = true ↔ r < 6 ∧ Bc r = 1 := by
  rw [testBit_land, testBit_63, Bool.and_eq_true, decide_eq_true_iff, hbc]; exact And.comm

theorem ff3_eq {f : Nat} (hf4 : f < 4) : ((f = 0 ∧ (if Nat.beq f 0 = true then 3 else f) = 3) ∨ (f ≠ 0 ∧ (if Nat.beq f 0 = true then 3 else f) = f)) ∧
    (if Nat.beq f 0 = true then 3 else f) < 4 := by
  by_cases h : f = 0
  · rw [ite_eq_left (beq_t.mpr h)]; exact ⟨Or.inl ⟨h, rfl⟩, by omega⟩
  · rw [ite_eq_right (fun h' => h (beq_t.mp h'))]; exact ⟨Or.inr ⟨h, rfl⟩, hf4⟩

theorem model_col {c : Nat} (hbc : ∀ r, (Nat.land (Nat.shiftRight B (Nat.mul 19 c)) mask19).testBit r = true ↔ Bc r = 1)
    (hocc : ∀ r, Bc r = 1 → r < colH x c) (h13 : colH x c ≤ 13)
    (hm : inBlockModelCol13 B x c = some (b', h', f', m')) :
    (h' < 32 ∧ f' < 4 ∧ m' < 4 ∧ ∀ j, b'.testBit j = true → j < 18) ∧ Low13 Bc (colH x c) (colF x c) (bitB b') h' f' m' := by
  have hf4 := colF_lt x c
  unfold inBlockModelCol13 at hm
  dsimp only at hm
  generalize Nat.land (Nat.shiftRight B (Nat.mul 19 c)) mask19 = bc at hm hbc
  generalize colH x c = h at hm hocc h13 ⊢
  generalize colF x c = f at hm hf4 ⊢
  have hl6 := low6 hbc
  have hb18 : ∀ j, bc.testBit j = true → j < 18 := fun j hj => by have := hocc j ((hbc j).mp hj); omega
  have hl18 : ∀ j, (Nat.land bc 63).testBit j = true → j < 18 := fun j hj => by have := ((hl6 j).mp hj).1; omega
  -- `upLen`
  have hup : ∀ n, 1 ≤ n → (if Nat.ble 6 h = true then Nat.sub h 6 else 0) = n → h = 6 + n := by
    intro n hn e
    split at e
    · rename_i h6; have := ble_t.mp h6; have e : h - 6 = n := e; omega
    · omega
  have hup0 : (if Nat.ble 6 h = true then Nat.sub h 6 else 0) = 0 → h ≤ 6 := by
    intro e
    split at e
    · have e : h - 6 = 0 := e; omega
    · rename_i h6; have : ¬ 6 ≤ h := fun h' => h6 (ble_t.mpr h'); omega
  generalize (if Nat.ble 6 h = true then Nat.sub h 6 else 0) = upLen at hm hup hup0
  split at hm
  · -- 用尽
    rename_i hf
    have hf := beq_t.mp hf
    split at hm
    · rename_i hq
      rw [Bool.and_eq_true, Bool.or_eq_true, beq_t, beq_t] at hq
      have hp := pat4_of hbc hq.2
      injection hm with hm; injection hm with e1 hm; injection hm with e2 hm; injection hm with e3 e4
      subst e2 e3 e4
      have hB : ∀ r, b'.testBit r = true ↔ Bc r = 1 ∨ (h ≤ 12 ∧ r = 12) := by
        intro r; rw [← e1]
        by_cases h12 : h ≤ 12
        · rw [ite_eq_left (ble_t.mpr h12), testBit_lor, testBit_pow2, Bool.or_eq_true, decide_eq_true_iff, hbc]
          exact ⟨fun a => a.imp id fun a => ⟨h12, a⟩, fun a => a.imp id fun a => a.2⟩
        · rw [ite_eq_right (fun h' => h12 (ble_t.mp h')), hbc]
          exact ⟨Or.inl, fun a => a.resolve_right fun a => h12 a.1⟩
      refine ⟨⟨by omega, by omega, by omega, fun j hj => ?_⟩, .g hf hp fun r => by rw [bitB_one]; exact hB r⟩
      rcases (hB j).mp hj with a | a
      · have := hocc j a; omega
      · omega
    · cases hm
  · rename_i hf
    have hf : f ≠ 1 := fun h => hf (beq_t.mpr h)
    split at hm
    · -- 块口以下
      rename_i h0
      have h6 := hup0 (beq_t.mp h0)
      injection hm with hm; injection hm with e1 hm; injection hm with e2 hm; injection hm with e3 e4; subst e1 e2 e3 e4
      exact ⟨⟨by omega, hf4, by omega, hl18⟩, .a hf h6 fun r => by
        rw [bitB_one, hl6]; exact ⟨fun a => a.2, fun a => ⟨by have := hocc r a; omega, a⟩⟩⟩
    split at hm
    · -- 已知黑
      rename_i hq
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_t] at hq
      injection hm with hm; injection hm with e1 hm; injection hm with e2 hm; injection hm with e3 e4; subst e1 e2 e3 e4
      have hB : Bc 6 = 1 → ∀ r, (Nat.lor (Nat.land bc 63) (Nat.shiftLeft 1 6)).testBit r = true ↔ r < 7 ∧ Bc r = 1 := by
        intro h6 r
        rw [testBit_lor, testBit_pow2, Bool.or_eq_true, decide_eq_true_iff, hl6]
        constructor
        · rintro (a | a)
          · exact ⟨by omega, a.2⟩
          · rw [a]; exact ⟨by omega, h6⟩
        · rintro ⟨a, b⟩
          by_cases c : r = 6
          · exact Or.inr c
          · exact Or.inl ⟨by omega, b⟩
      have fin : Bc 6 = 1 → (h = 7 ∨ h = 9 ∨ h = 11) → (9 ≤ h → Bc 7 ≠ 1 ∧ Bc 8 = 1) → (11 ≤ h → Bc 9 ≠ 1 ∧ Bc 10 = 1) → _ :=
        fun h6 hh h9 h11 => (⟨⟨by omega, hf4, by omega, fun j hj => by have := ((hB h6 j).mp hj).1; omega⟩,
          .b hf hh h6 h9 h11 fun r => by rw [bitB_one]; exact hB h6 r⟩ :
          (7 < 32 ∧ f < 4 ∧ 0 < 4 ∧ ∀ j, (Nat.lor (Nat.land bc 63) (Nat.shiftLeft 1 6)).testBit j = true → j < 18) ∧
            Low13 Bc h f (bitB (Nat.lor (Nat.land bc 63) (Nat.shiftLeft 1 6))) 7 f 0)
      rcases hq with (⟨u, v⟩ | ⟨u, v⟩) | ⟨u, v⟩
      · have hh := hup 1 (by omega) u
        exact fin ((up_bit hbc v 0).mpr (by decide)) (by omega) (fun a => by omega) (fun a => by omega)
      · have hh := hup 3 (by omega) u
        exact fin ((up_bit hbc v 0).mpr (by decide)) (by omega)
          (fun _ => ⟨fun a => absurd ((up_bit hbc v 1).mp a) (by decide), (up_bit hbc v 2).mpr (by decide)⟩) (fun a => by omega)
      · have hh := hup 5 (by omega) u
        exact fin ((up_bit hbc v 0).mpr (by decide)) (by omega)
          (fun _ => ⟨fun a => absurd ((up_bit hbc v 1).mp a) (by decide), (up_bit hbc v 2).mpr (by decide)⟩)
          (fun _ => ⟨fun a => absurd ((up_bit hbc v 3).mp a) (by decide), (up_bit hbc v 4).mpr (by decide)⟩)
    split at hm
    · -- 停在块口
      rename_i hq
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_t] at hq
      injection hm with hm; injection hm with e1 hm; injection hm with e2 hm; injection hm with e3 e4; subst e1 e2 e3 e4
      have hB : ∀ r, bitB (Nat.land bc 63) r = 1 ↔ r < 6 ∧ Bc r = 1 := fun r => by rw [bitB_one]; exact hl6 r
      rcases hq with ⟨u, v⟩ | ⟨u, v⟩
      · have hh := hup 2 (by omega) u
        exact ⟨⟨by omega, hf4, by omega, hl18⟩, .c hf (by omega) (fun a => absurd ((up_bit hbc v 0).mp a) (by decide)) ((up_bit hbc v 1).mpr (by decide))
          (fun a => by omega) hB⟩
      · have hh := hup 4 (by omega) u
        exact ⟨⟨by omega, hf4, by omega, hl18⟩, .c hf (by omega) (fun a => absurd ((up_bit hbc v 0).mp a) (by decide)) ((up_bit hbc v 1).mpr (by decide))
          (fun _ => ⟨fun a => absurd ((up_bit hbc v 2).mp a) (by decide), (up_bit hbc v 3).mpr (by decide)⟩) hB⟩
    split at hm
    · -- 混合
      rename_i hq
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_t] at hq
      injection hm with hm; injection hm with e1 hm; injection hm with e2 hm; injection hm with e3 e4; subst e1 e2 e3 e4
      have hB : ∀ r, bitB (Nat.land bc 63) r = 1 ↔ r < 6 ∧ Bc r = 1 := fun r => by rw [bitB_one]; exact hl6 r
      rcases hq with ⟨u, v⟩ | ⟨u, v⟩
      · have hh := hup 3 (by omega) u
        exact ⟨⟨by omega, hf4, by omega, hl18⟩, .d hf (by omega) (fun a => absurd ((up_bit hbc v 0).mp a) (by decide)) ((up_bit hbc v 1).mpr (by decide))
          ((up_bit hbc v 2).mpr (by decide)) (fun a => by omega) hB⟩
      · have hh := hup 5 (by omega) u
        exact ⟨⟨by omega, hf4, by omega, hl18⟩, .d hf (by omega) (fun a => absurd ((up_bit hbc v 0).mp a) (by decide)) ((up_bit hbc v 1).mpr (by decide))
          ((up_bit hbc v 2).mpr (by decide)) (fun _ => ⟨fun a => absurd ((up_bit hbc v 3).mp a) (by decide), (up_bit hbc v 4).mpr (by decide)⟩) hB⟩
    have hBB : ∀ r, bitB bc r = 1 ↔ Bc r = 1 := fun r => by rw [bitB_one]; exact hbc r
    split at hm
    · rename_i hq
      rw [Bool.and_eq_true, beq_t, beq_t] at hq
      injection hm with hm; injection hm with e1 hm; injection hm with e2 hm; injection hm with e3 e4; subst e1 e2 e3 e4
      exact ⟨⟨by omega, hf4, by omega, hb18⟩, by
        have := Low13.e (Bc := Bc) (Bc' := bitB bc) (h := h) f hf (by omega) (Or.inl ⟨hq.1, rfl⟩) (pat4_of hbc (Or.inl hq.2)) hBB
        rw [hq.1] at this ⊢; exact this⟩
    split at hm
    · rename_i h12
      have h12 := ble_t.mp h12
      obtain ⟨g1, g2⟩ := ff3_eq hf4
      generalize (if Nat.beq f 0 = true then 3 else f) = F at hm g1 g2
      split at hm
      · rename_i hq
        rw [Bool.or_eq_true, beq_t, beq_t] at hq
        injection hm with hm; injection hm with e1 hm; injection hm with e2 hm; injection hm with e3 e4; subst e1 e2 e3 e4
        refine ⟨⟨by omega, g2, by omega, hb18⟩, .e _ hf (by omega) (Or.inr ⟨h12, g1⟩) ?_ hBB⟩
        rcases hq with v | v
        · exact pat4_of hbc (Or.inl v)
        · exact Or.inr ⟨(up_bit6 hbc v (i := 0) (by omega)).mpr (by decide), fun a => absurd ((up_bit6 hbc v (i := 1) (by omega)).mp a) (by decide),
            (up_bit6 hbc v (i := 2) (by omega)).mpr (by decide), fun a => absurd ((up_bit6 hbc v (i := 3) (by omega)).mp a) (by decide)⟩
      · split at hm
        · rename_i v
          have v := beq_t.mp v
          injection hm with hm; injection hm with e1 hm; injection hm with e2 hm; injection hm with e3 e4; subst e1 e2 e3 e4
          have hB : ∀ r, (Nat.sub bc (Nat.land bc 0x3C0)).testBit r = true ↔ Bc r = 1 ∧ ¬ (6 ≤ r ∧ r < 10) := by
            intro r
            have e : (0x3C0 : Nat).testBit r = decide (6 ≤ r ∧ r < 10) := by
              have : (0x3C0 : Nat) = rangeMask 6 10 := by decide
              rw [this, testBit_rangeMask]
            rw [testBit_sub_land, e, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, hbc]
          exact ⟨⟨by omega, g2, by omega, fun j hj => by have := hocc j ((hB j).mp hj).1; omega⟩,
            .f _ hf h12 g1 (fun a => absurd ((up_bit6 hbc v (i := 0) (by omega)).mp a) (by decide)) ((up_bit6 hbc v (i := 1) (by omega)).mpr (by decide))
              ((up_bit6 hbc v (i := 2) (by omega)).mpr (by decide)) (fun a => absurd ((up_bit6 hbc v (i := 3) (by omega)).mp a) (by decide))
              ((up_bit6 hbc v (i := 4) (by omega)).mpr (by decide)) fun r => by rw [bitB_one]; exact hB r⟩
        · cases hm
    · cases hm

end

end C4W7.Block
