import C4W7.Block.Br12g

/-!
# 接 `check12`（八）：`lowered196` 就是整盘降两行 (`C4W7.Block.Br12h`)
-/

namespace C4W7.Block

open C4W7 C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

variable {g : BCfg} {cfg : C12Cfg} {B x : Nat}

def bitB (b r : Nat) : Nat := if b.testBit r = true then 1 else 0

theorem bitB_one {b r : Nat} : bitB b r = 1 ↔ b.testBit r = true := by
  unfold bitB; split <;> rename_i h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h' => (by cases h'), fun h' => absurd h' h⟩

theorem bit1 (a i : Nat) : Nat.beq (Nat.land (Nat.shiftRight a i) 1) 1 = a.testBit i := by
  have h : Nat.land (Nat.shiftRight a i) 1 = (Nat.shiftRight a i) % 2 := land_one_eq_mod _
  rw [h]
  have h2 : a.testBit i = (Nat.shiftRight a i).testBit 0 := by rw [testBit_shiftRight]; rfl
  rw [h2, Nat.testBit_zero]
  cases hb : decide ((Nat.shiftRight a i) % 2 = 1)
  · exact beq_f.mpr (of_decide_eq_false hb)
  · exact beq_t.mpr (of_decide_eq_true hb)

theorem bit0 (a i : Nat) : Nat.beq (Nat.land (Nat.shiftRight a i) 1) 0 = !a.testBit i := by
  rw [← bit1]
  have h : Nat.land (Nat.shiftRight a i) 1 = (Nat.shiftRight a i) % 2 := land_one_eq_mod _
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one (Nat.shiftRight a i) with e | e <;> rw [e] <;> rfl

theorem tb_lowmask (n i : Nat) : (Nat.sub (Nat.shiftLeft 1 n) 1).testBit i = decide (i < n) := testBit_pow2_sub_one' n i

section
variable {bc h0 f0 m0 : Nat} {Bc : Nat → Nat} {b' h' f' m' : Nat} {ob : Bool} {R CAP : Nat}

theorem tb_low (hbc : ∀ r, bc.testBit r = true ↔ Bc r = 1) (n r : Nat) :
    (Nat.land bc (Nat.sub (Nat.shiftLeft 1 n) 1)).testBit r = true ↔ r < n ∧ Bc r = 1 := by
  rw [testBit_land, tb_lowmask, Bool.and_eq_true, decide_eq_true_iff, hbc]; exact And.comm

theorem tb_old (hbc : ∀ r, bc.testBit r = true ↔ Bc r = 1) (A n r : Nat) :
    (Nat.land (Nat.shiftRight bc 2) (rangeMask A n)).testBit r = true ↔ A ≤ r ∧ r < n ∧ Bc (r + 2) = 1 := by
  rw [testBit_land, testBit_rangeMask, testBit_shiftRight, Bool.and_eq_true, decide_eq_true_iff, Nat.add_comm 2 r, hbc]
  exact ⟨fun a => ⟨a.2.1, a.2.2, a.1⟩, fun a => ⟨a.2.2, a.1, a.2.1⟩⟩

/-- 封列降两行。 -/
theorem low_fill (h14 : CAP ≤ 14) (hbc : ∀ r, bc.testBit r = true ↔ Bc r = 1) (hcap : h0 ≤ CAP + 1) (hh : R + 6 ≤ h0) :
    ∃ H', H' = (if Nat.ble CAP (h0 - 2) = true then h0 - 2 else CAP) ∧ H' ≤ 14 ∧ (h0 - 2 ≤ CAP → H' = CAP) ∧ (CAP ≤ h0 - 2 → H' = h0 - 2) ∧
      ∀ r, (Nat.lor (Nat.lor (Nat.land bc (Nat.sub (Nat.shiftLeft 1 (R + 4)) 1)) (Nat.land (Nat.shiftRight bc 2) (rangeMask (R + 4) (h0 - 2))))
          (Nat.land evenColMask (rangeMask (h0 - 2) H'))).testBit r = true ↔
        (r < R + 4 ∧ Bc r = 1) ∨ (R + 4 ≤ r ∧ r < h0 - 2 ∧ Bc (r + 2) = 1) ∨ (h0 - 2 ≤ r ∧ r < H' ∧ r % 2 = 0) := by
  have hc : ¬ Nat.ble CAP (h0 - 2) = true := fun h => by have := ble_t.mp h; omega
  rw [ite_eq_right hc]
  refine ⟨CAP, rfl, h14, fun _ => rfl, fun h => by omega, fun r => ?_⟩
  rw [testBit_lor, testBit_lor, Bool.or_eq_true, Bool.or_eq_true, tb_low hbc, tb_old hbc, or_assoc]
  have : (Nat.land evenColMask (rangeMask (h0 - 2) CAP)).testBit r = true ↔ (h0 - 2 ≤ r ∧ r < CAP ∧ r % 2 = 0) := by
    rw [testBit_land, testBit_rangeMask, testBit_evenColMask, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]
    omega
  rw [this]

/-- 开放列降两行。 -/
theorem low_open {F : Nat} (h14 : CAP ≤ 14) (hblk : R + 6 ≤ CAP) (hbc : ∀ r, bc.testBit r = true ↔ Bc r = 1) (hcap : h0 ≤ CAP + 1) (hh : R + 6 ≤ h0)
    (hon : ob = true ↔ (m0 ≠ 0 ∨ Bc R = 1)) (h7 : (m0 ≠ 0 ∨ Bc R = 1) → R + 7 ≤ h0)
    (h : (if Nat.beq (h0 - 2) (if ob = true then R + 5 else R + 4) = true then
        some (Nat.land bc (Nat.sub (Nat.shiftLeft 1 (if ob = true then R + 1 else R)) 1), (if ob = true then R + 1 else R), F, m0)
      else some (Nat.lor (Nat.land bc (Nat.sub (Nat.shiftLeft 1 (R + 4)) 1)) (Nat.land (Nat.shiftRight bc 2) (rangeMask (R + 4) (h0 - 2))), h0 - 2, F, m0)) =
      some (b', h', f', m')) :
    f' = F ∧ m' = m0 ∧ h' ≤ 13 ∧ (∀ j, b'.testBit j = true → j < 14) ∧
      ((h' = R + 1 ∧ h0 = R + 7 ∧ (m0 ≠ 0 ∨ Bc R = 1) ∧ ∀ r, bitB b' r = 1 ↔ r < h' ∧ Bc r = 1) ∨
       (h' = R ∧ h0 = R + 6 ∧ ¬ (m0 ≠ 0 ∨ Bc R = 1) ∧ ∀ r, bitB b' r = 1 ↔ r < h' ∧ Bc r = 1) ∨
       (h' = h0 - 2 ∧ (¬ (m0 ≠ 0 ∨ Bc R = 1) → R + 7 ≤ h0) ∧ ((m0 ≠ 0 ∨ Bc R = 1) → R + 8 ≤ h0) ∧
          ∀ r, bitB b' r = 1 ↔ (r < R + 4 ∧ Bc r = 1) ∨ (R + 4 ≤ r ∧ r < h0 - 2 ∧ Bc (r + 2) = 1))) := by
  have gen : (∀ r, (Nat.lor (Nat.land bc (Nat.sub (Nat.shiftLeft 1 (R + 4)) 1)) (Nat.land (Nat.shiftRight bc 2) (rangeMask (R + 4) (h0 - 2)))).testBit r = true ↔
      (r < R + 4 ∧ Bc r = 1) ∨ (R + 4 ≤ r ∧ r < h0 - 2 ∧ Bc (r + 2) = 1)) := by
    intro r; rw [testBit_lor, Bool.or_eq_true, tb_low hbc, tb_old hbc]
  by_cases h6 : Nat.beq (h0 - 2) (if ob = true then R + 5 else R + 4) = true
  · rw [ite_eq_left h6] at h
    have h6 := beq_t.mp h6
    injection h with h; injection h with e1 h; injection h with e2 h; injection h with e3 e4
    refine ⟨e3.symm, e4.symm, ?_⟩
    rw [e2] at e1
    have tb : ∀ r, b'.testBit r = true ↔ r < h' ∧ Bc r = 1 := fun r => by rw [← e1]; exact tb_low hbc _ _
    cases ob
    · have hno : ¬ (m0 ≠ 0 ∨ Bc R = 1) := fun h => by have := hon.mpr h; cases this
      rw [ite_eq_right (by decide)] at h6 e2
      refine ⟨by omega, fun j hj => by have := ((tb j).mp hj).1; omega, Or.inr (Or.inl ⟨e2.symm, by omega, hno, fun r => by rw [bitB_one]; exact tb r⟩)⟩
    · rw [ite_eq_left rfl] at h6 e2
      refine ⟨by omega, fun j hj => by have := ((tb j).mp hj).1; omega, Or.inl ⟨e2.symm, by omega, hon.mp rfl, fun r => by rw [bitB_one]; exact tb r⟩⟩
  · rw [ite_eq_right h6] at h
    have h6 : h0 - 2 ≠ (if ob = true then R + 5 else R + 4) := fun h => h6 (beq_t.mpr h)
    injection h with h; injection h with e1 h; injection h with e2 h; injection h with e3 e4
    refine ⟨e3.symm, e4.symm, by omega, fun j hj => ?_, Or.inr (Or.inr ⟨e2.symm, fun hno => ?_, fun hy => ?_, fun r => ?_⟩)⟩
    · rw [← e1] at hj; rcases (gen j).mp hj with a | a <;> omega
    · rw [ite_eq_right (fun h => hno (hon.mp h))] at h6; omega
    · rw [ite_eq_left (hon.mpr hy)] at h6; have := h7 hy; omega
    · rw [bitB_one, ← e1]; exact gen r

end

/-- 一列降两行。 -/
theorem low_col (hR : cfg.R = g.R) (hCC : cfg.cap = g.CAP) (hblk : g.R + 6 ≤ g.CAP) (h14 : g.CAP ≤ 14) (hB : Bd B) {c : Nat}
    (hcap : colH9 x c ≤ g.CAP + 1) {b' h' f' m' : Nat} (h : loweredCol12 cfg B x c = some (b', h', f', m')) :
    (h' < 32 ∧ f' < 4 ∧ m' < 4 ∧ ∀ j, b'.testBit j = true → j < 18) ∧
      LowC g.R g.CAP ((dec B x).B c) (colH9 x c) (colF9 x c) (colM9 x c) (bitB b') h' f' m' := by
  have hf4 := colF9_lt x c
  have hm4 := colM9_lt x c
  have hbc : ∀ r, (Nat.land (Nat.shiftRight B (Nat.mul 19 c)) mask19).testBit r = true ↔ (dec B x).B c r = 1 := by
    intro r
    rw [dec_B, testBit_land, testBit_mask19, testBit_shiftRight, Bool.and_eq_true, decide_eq_true_iff]
    exact ⟨fun a => ⟨a.2, a.1⟩, fun a => ⟨a.2, a.1⟩⟩
  have h18 : ∀ r, (dec B x).B c r = 1 → r < 18 := fun r hr => (bd_cs hB (dec_B.mp hr)).2
  unfold loweredCol12 at h
  dsimp only at h
  generalize Nat.land (Nat.shiftRight B (Nat.mul 19 c)) mask19 = bc at h hbc
  generalize (dec B x).B c = Bc at hbc h18 ⊢
  generalize colH9 x c = h0 at h hcap ⊢
  generalize colF9 x c = f0 at h hf4 ⊢
  generalize colM9 x c = m0 at h hm4 ⊢
  rw [hR, hCC] at h
  have a1 : Nat.add g.R 1 = g.R + 1 := rfl
  have a4 : Nat.add g.R 4 = g.R + 4 := rfl
  have a42 : Nat.add (g.R + 4) 2 = g.R + 6 := rfl
  have a41 : Nat.add (g.R + 4) 1 = g.R + 5 := rfl
  have a43 : Nat.add (g.R + 4) 3 = g.R + 7 := rfl
  have a0 : Nat.add h0 1 = h0 + 1 := rfl
  have as : Nat.sub h0 2 = h0 - 2 := rfl
  rw [a1, a4, a42, a41, a43, a0, as] at h
  clear a1 a4 a42 a41 a43 a0 as
  split at h
  · rename_i h1
    rw [Bool.and_eq_true, Bool.not_eq_true', beq_f, ble_t] at h1
    cases h
    exact ⟨⟨by omega, hf4, hm4, fun j hj => h18 j ((hbc j).mp hj)⟩,
      Or.inl ⟨h1.1, h1.2, rfl, rfl, rfl, fun r => by rw [bitB_one]; exact hbc r⟩⟩
  split at h; · cases h
  rename_i h2
  rw [ble_t] at h2
  have hh : g.R + 6 ≤ h0 := by omega
  rw [bit1, bit1, bit0, bit0, bit1, bit1, ble_t.mpr (by omega : g.R + 1 ≤ h0), Bool.true_and] at h
  -- 看不看得出 `R` 行是黑
  have hon : (!(Nat.beq m0 0) || bc.testBit g.R) = true ↔ (m0 ≠ 0 ∨ Bc g.R = 1) := by
    rw [Bool.or_eq_true, Bool.not_eq_true', beq_f, hbc]
  generalize (!(Nat.beq m0 0) || bc.testBit g.R) = ob at h hon
  generalize h3 : (if ob = true then bc.testBit (g.R + 4) && !bc.testBit (g.R + 5) else !bc.testBit (g.R + 4) && bc.testBit (g.R + 5)) = pk at h
  cases pk
  · cases h
  rw [ite_eq_right (by decide)] at h
  have hpat : ((m0 ≠ 0 ∨ Bc g.R = 1) ∧ Bc (g.R + 4) = 1 ∧ Bc (g.R + 5) ≠ 1) ∨ (m0 = 0 ∧ Bc g.R ≠ 1 ∧ Bc (g.R + 4) ≠ 1 ∧ Bc (g.R + 5) = 1) := by
    cases ob
    · rw [ite_eq_right (by decide), Bool.and_eq_true, Bool.not_eq_true', hbc] at h3
      have h4 : ¬ (m0 ≠ 0 ∨ Bc g.R = 1) := fun h => by have := hon.mpr h; cases this
      rw [not_or] at h4
      exact Or.inr ⟨Classical.byContradiction h4.1, h4.2, fun h => (by rw [(hbc _).mpr h] at h3; cases h3.1), h3.2⟩
    · rw [ite_eq_left rfl, Bool.and_eq_true, Bool.not_eq_true', hbc] at h3
      exact Or.inl ⟨hon.mp rfl, h3.1, fun h => by rw [(hbc _).mpr h] at h3; cases h3.2⟩
  split at h
  · rename_i h4
    have h4 := beq_t.mp h4
    obtain ⟨H', q0, q1, q2, q3, q4⟩ := low_fill h14 hbc hcap hh
    rw [← q0] at h
    injection h with h; injection h with e1 h; injection h with e2 h; injection h with e3 e4
    subst e2 e3 e4
    rw [e1] at q4
    refine ⟨⟨by omega, by omega, hm4, fun j hj => ?_⟩, Or.inr ⟨hh, rfl, hpat, Or.inl ⟨h4, rfl, q2, q3, fun r => by rw [bitB_one]; exact q4 r⟩⟩⟩
    rcases (q4 j).mp hj with a | a | a <;> omega
  · rename_i h4
    have h4 : f0 ≠ 1 := fun h => h4 (beq_t.mpr h)
    generalize h5 : (if ob = true then Nat.ble (g.R + 7) h0 && bc.testBit (g.R + 6) else true) = pk at h
    cases pk
    · cases h
    rw [ite_eq_right (by decide)] at h
    have h5' : (m0 ≠ 0 ∨ Bc g.R = 1) → g.R + 7 ≤ h0 ∧ Bc (g.R + 6) = 1 := by
      intro h
      rw [ite_eq_left (hon.mpr h), Bool.and_eq_true, ble_t, hbc] at h5; exact h5
    generalize hfe : (if (Nat.ble g.CAP h0 && Nat.beq f0 0) = true then 3 else f0) = F at h
    have hF : ((g.CAP ≤ h0 ∧ f0 = 0 ∧ F = 3) ∨ (¬ (g.CAP ≤ h0 ∧ f0 = 0) ∧ F = f0)) ∧ F < 4 := by
      split at hfe
      · rename_i hx; rw [Bool.and_eq_true, ble_t, beq_t] at hx; exact ⟨Or.inl ⟨hx.1, hx.2, hfe.symm⟩, by omega⟩
      · rename_i hx; rw [Bool.and_eq_true, ble_t, beq_t] at hx; exact ⟨Or.inr ⟨hx, hfe.symm⟩, by omega⟩
    obtain ⟨e1, e2, e3, e4, e5⟩ := low_open h14 hblk hbc hcap hh hon (fun h => (h5' h).1) h
    subst e1 e2
    exact ⟨⟨by omega, hF.2, hm4, fun j hj => by have := e4 j hj; omega⟩, Or.inr ⟨hh, rfl, hpat, Or.inr ⟨h4, h5', hF.1, e5⟩⟩⟩

/-! ## 拼装 -/

theorem asm_B {bs : Nat → Nat} (h : ∀ i, i < 7 → ∀ j, (bs i).testBit j = true → j < 18) :
    Bd (or7 fun i => Nat.shiftLeft (bs i) (Nat.mul 19 i)) ∧
      ∀ c, c < 7 → ∀ r, Cs (or7 fun i => Nat.shiftLeft (bs i) (Nat.mul 19 i)) c r ↔ (bs c).testBit r = true := by
  constructor
  · refine bd_or7 fun i hi p hp => ?_
    rw [testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff] at hp
    have h1 := h i hi _ hp.2
    have h2 := hp.1
    have e : Nat.mul 19 i = 19 * i := rfl
    rw [e] at h1 h2
    omega
  · intro c hc r
    rw [cs_or7_col fun i hi j hj => by have := h i hi j hj; omega]
    exact ⟨fun h => h.2, fun h => ⟨hc, h⟩⟩

theorem asm_H {ps : Nat → Nat} (h : ∀ i, i < 7 → ps i < 2 ^ 9) {c j : Nat} (hc : c < 7) (hj : j < 9) :
    (or7 fun i => Nat.shiftLeft (ps i) (Nat.mul 9 i)).testBit (9 * c + j) = (ps c).testBit j := by
  have key : ∀ i, i < 7 → (Nat.shiftLeft (ps i) (Nat.mul 9 i)).testBit (9 * c + j) = (decide (i = c) && (ps c).testBit j) := by
    intro i hi
    rw [testBit_shiftLeft]
    have e : Nat.mul 9 i = 9 * i := rfl
    rw [e]
    by_cases h1 : i = c
    · subst h1; rw [show 9 * i + j - 9 * i = j by omega, decide_eq_true (by omega : 9 * i ≤ 9 * i + j)]; simp
    · rw [decide_eq_false h1]
      by_cases h2 : 9 * i ≤ 9 * c + j
      · rw [tb_ge (h i hi) (by omega)]; simp
      · rw [decide_eq_false h2]; simp
  cases hb : (ps c).testBit j
  · cases hm : (or7 fun i => Nat.shiftLeft (ps i) (Nat.mul 9 i)).testBit (9 * c + j)
    · rfl
    · obtain ⟨i, hi, h1⟩ := or7_testBit.mp hm
      rw [key i hi, hb] at h1; simp at h1
  · refine or7_testBit.mpr ⟨c, hc, ?_⟩
    rw [key c hc, hb]; simp

def pk9 (h f m : Nat) : Nat := Nat.lor h (Nat.lor (Nat.shiftLeft f 5) (Nat.shiftLeft m 7))

theorem pk9_lt {h f m : Nat} (hh : h < 32) (hf : f < 4) (hm : m < 4) : pk9 h f m < 2 ^ 9 := by
  refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
  unfold pk9
  rw [testBit_pack9 hh hf, ite_eq_right (by omega), ite_eq_right (by omega), tb_ge (n := 2) hm (by omega)]

theorem asm_hfm {hs fs ms : Nat → Nat} (h : ∀ i, i < 7 → hs i < 32 ∧ fs i < 4 ∧ ms i < 4) {c : Nat} (hc : c < 7) :
    colH9 (or7 fun i => Nat.shiftLeft (pk9 (hs i) (fs i) (ms i)) (Nat.mul 9 i)) c = hs c ∧
    colF9 (or7 fun i => Nat.shiftLeft (pk9 (hs i) (fs i) (ms i)) (Nat.mul 9 i)) c = fs c ∧
    colM9 (or7 fun i => Nat.shiftLeft (pk9 (hs i) (fs i) (ms i)) (Nat.mul 9 i)) c = ms c := by
  have hp : ∀ i, i < 7 → pk9 (hs i) (fs i) (ms i) < 2 ^ 9 := fun i hi => pk9_lt (h i hi).1 (h i hi).2.1 (h i hi).2.2
  obtain ⟨h1, h2, h3⟩ := h c hc
  have key : ∀ j, j < 9 → (or7 fun i => Nat.shiftLeft (pk9 (hs i) (fs i) (ms i)) (Nat.mul 9 i)).testBit (9 * c + j) =
      if j < 5 then (hs c).testBit j else if j < 7 then (fs c).testBit (j - 5) else (ms c).testBit (j - 7) := by
    intro j hj
    rw [asm_H (ps := fun i => pk9 (hs i) (fs i) (ms i)) hp hc hj]
    exact testBit_pack9 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_colH9]
    by_cases hi : i < 5
    · rw [key i (by omega), ite_eq_left hi, decide_eq_true hi]; rfl
    · rw [decide_eq_false hi, tb_ge (n := 5) h1 (by omega)]; rfl
  · apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_colF9]
    by_cases hi : i < 2
    · rw [show 9 * c + 5 + i = 9 * c + (5 + i) by omega, key (5 + i) (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        show 5 + i - 5 = i by omega, decide_eq_true hi]; rfl
    · rw [decide_eq_false hi, tb_ge (n := 2) h2 (by omega)]; rfl
  · apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_colM9]
    by_cases hi : i < 2
    · rw [show 9 * c + 7 + i = 9 * c + (7 + i) by omega, key (7 + i) (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        show 7 + i - 7 = i by omega, decide_eq_true hi]; rfl
    · rw [decide_eq_false hi, tb_ge (n := 2) h3 (by omega)]; rfl

theorem LowC.congr {R CAP : Nat} {Bc B1 B2 : Nat → Nat} {h f m h' f' m' : Nat} (e : ∀ r, B2 r = 1 ↔ B1 r = 1)
    (H : LowC R CAP Bc h f m B1 h' f' m') : LowC R CAP Bc h f m B2 h' f' m' := by
  unfold LowC at H ⊢
  simp only [e]
  exact H

/-- `lowered196` 拆成逐列。 -/
theorem lowered_split {low : Nat} (h : lowered196 cfg B x = some low) :
    (colF9 x 3 = 0 ∧ colH9 x 3 = cfg.R + 7 ∧ colM9 x 3 = 0 ∧ Nat.land (Nat.shiftRight B (57 + cfg.R)) 113 = 81) ∧
    ∃ bs hs fs ms : Nat → Nat, (∀ c, c < 7 → c ≠ 3 → loweredCol12 cfg B x c = some (bs c, hs c, fs c, ms c)) ∧
      bs 3 = Nat.land (Nat.shiftRight B (Nat.mul 19 3)) mask19 ∧ hs 3 = colH9 x 3 ∧ fs 3 = colF9 x 3 ∧ ms 3 = colM9 x 3 ∧
      low = packState196 (or7 fun i => Nat.shiftLeft (bs i) (Nat.mul 19 i)) (or7 fun i => Nat.shiftLeft (pk9 (hs i) (fs i) (ms i)) (Nat.mul 9 i)) := by
  unfold lowered196 at h
  split at h; · cases h
  rename_i h0
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false] at h0
  refine ⟨⟨beq_t.mp h0.1.1.1, beq_t.mp h0.1.1.2, beq_t.mp h0.1.2, beq_t.mp h0.2⟩, ?_⟩
  clear h0
  split at h; · cases h
  rename_i b0 h0 f0 m0 e0
  split at h; · cases h
  rename_i b1 h1 f1 m1 e1
  split at h; · cases h
  rename_i b2 h2 f2 m2 e2
  split at h; · cases h
  rename_i b4 h4 f4 m4 e4
  split at h; · cases h
  rename_i b5 h5 f5 m5 e5
  split at h; · cases h
  rename_i b6 h6 f6 m6 e6
  refine ⟨fun i => match i with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => Nat.land (Nat.shiftRight B (Nat.mul 19 3)) mask19 | 4 => b4 | 5 => b5 | _ => b6,
    fun i => match i with | 0 => h0 | 1 => h1 | 2 => h2 | 3 => colH9 x 3 | 4 => h4 | 5 => h5 | _ => h6,
    fun i => match i with | 0 => f0 | 1 => f1 | 2 => f2 | 3 => colF9 x 3 | 4 => f4 | 5 => f5 | _ => f6,
    fun i => match i with | 0 => m0 | 1 => m1 | 2 => m2 | 3 => colM9 x 3 | 4 => m4 | 5 => m5 | _ => m6, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · intro c hc h3
    match c, hc, h3 with
    | 0, _, _ => exact e0
    | 1, _, _ => exact e1
    | 2, _, _ => exact e2
    | 3, _, h => exact absurd rfl h
    | 4, _, _ => exact e4
    | 5, _, _ => exact e5
    | 6, _, _ => exact e6
    | _ + 7, h, _ => omega
  · injection h with h
    exact h.symm

theorem cen_ok {R : Nat} (hR : R + 6 < 19) (h : Nat.land (Nat.shiftRight B (57 + R)) 113 = 81) : CenOK R ((dec B x).B 3) := by
  have key : ∀ i, (113 : Nat).testBit i = true → (B.testBit (57 + R + i)) = (81 : Nat).testBit i := by
    intro i hi
    have : (Nat.land (Nat.shiftRight B (57 + R)) 113).testBit i = (81 : Nat).testBit i := by rw [h]
    rw [testBit_land, testBit_shiftRight, hi, Bool.and_true] at this
    exact this
  have k0 := key 0 (by decide)
  have k4 := key 4 (by decide)
  have k5 := key 5 (by decide)
  have k6 := key 6 (by decide)
  unfold CenOK
  rw [dec_B, dec_B, Ne, dec_B, dec_B]
  unfold Cs
  refine ⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩, fun h => ?_, ⟨by omega, ?_⟩⟩
  · rw [show 19 * 3 + R = 57 + R + 0 by omega, k0]; decide
  · rw [show 19 * 3 + (R + 4) = 57 + R + 4 by omega, k4]; decide
  · rw [show 19 * 3 + (R + 5) = 57 + R + 5 by omega, k5] at h; exact absurd h.2 (by decide)
  · rw [show 19 * 3 + (R + 6) = 57 + R + 6 by omega, k6]; decide

/-- **`lowered196` 给出的状态就是整盘降两行。** -/
theorem lowered_ok (hR : cfg.R = g.R) (hCC : cfg.cap = g.CAP) (hblk : g.R + 6 ≤ g.CAP) (h14 : g.CAP ≤ 14) (hB : Bd B)
    (hcap : ∀ c, c < 7 → colH9 x c ≤ g.CAP + 1) {low : Nat} (h : lowered196 cfg B x = some low) :
    LowS g (dec B x) (dec196 low) := by
  obtain ⟨⟨c1, c2, c3, c4⟩, bs, hs, fs, ms, k1, k2, k3, k4, k5, rfl⟩ := lowered_split h
  rw [hR] at c2 c4
  have hbc3 : ∀ r, (bs 3).testBit r = true ↔ Cs B 3 r := by
    intro r
    rw [k2, testBit_land, testBit_mask19, testBit_shiftRight, Bool.and_eq_true, decide_eq_true_iff]
    exact ⟨fun a => ⟨a.2, a.1⟩, fun a => ⟨a.2, a.1⟩⟩
  have hcol : ∀ c, c < 7 → c ≠ 3 → _ := fun c hc h3 => low_col hR hCC hblk h14 hB (hcap c hc) (k1 c hc h3)
  have hbs : ∀ i, i < 7 → ∀ j, (bs i).testBit j = true → j < 18 := by
    intro i hi j hj
    by_cases h3 : i = 3
    · subst h3; exact (bd_cs hB ((hbc3 j).mp hj)).2
    · exact (hcol i hi h3).1.2.2.2 j hj
  have hhs : ∀ i, i < 7 → hs i < 32 ∧ fs i < 4 ∧ ms i < 4 := by
    intro i hi
    by_cases h3 : i = 3
    · subst h3; rw [k3, k4, k5]; exact ⟨colH9_lt _ _, colF9_lt _ _, colM9_lt _ _⟩
    · exact ⟨(hcol i hi h3).1.1, (hcol i hi h3).1.2.1, (hcol i hi h3).1.2.2.1⟩
  obtain ⟨b1, b2⟩ := asm_B hbs
  have hS := dec_pack (x := or7 fun i => Nat.shiftLeft (pk9 (hs i) (fs i) (ms i)) (Nat.mul 9 i)) fun i hi => bd_133 b1 hi
  have hc' : ∀ c, c < 7 → (∀ r, (dec196 (packState196 (or7 fun i => Nat.shiftLeft (bs i) (Nat.mul 19 i))
        (or7 fun i => Nat.shiftLeft (pk9 (hs i) (fs i) (ms i)) (Nat.mul 9 i)))).B c r = 1 ↔ (bs c).testBit r = true) ∧
      (dec196 (packState196 (or7 fun i => Nat.shiftLeft (bs i) (Nat.mul 19 i))
        (or7 fun i => Nat.shiftLeft (pk9 (hs i) (fs i) (ms i)) (Nat.mul 9 i)))).h c = hs c ∧
      (dec196 (packState196 (or7 fun i => Nat.shiftLeft (bs i) (Nat.mul 19 i))
        (or7 fun i => Nat.shiftLeft (pk9 (hs i) (fs i) (ms i)) (Nat.mul 9 i)))).f c = fs c ∧
      (dec196 (packState196 (or7 fun i => Nat.shiftLeft (bs i) (Nat.mul 19 i))
        (or7 fun i => Nat.shiftLeft (pk9 (hs i) (fs i) (ms i)) (Nat.mul 9 i)))).m c = ms c := by
    intro c hc
    obtain ⟨s1, s2, s3, s4⟩ := hS c hc
    obtain ⟨t1, t2, t3⟩ := asm_hfm hhs hc
    refine ⟨fun r => ?_, s2.trans t1, s3.trans t2, s4.trans t3⟩
    rw [s1 r, dec_B, b2 c hc r]
  obtain ⟨q1, q2, q3, q4⟩ := hc' 3 (by omega)
  refine ⟨c2, c1, c3, cen_ok (by omega) c4, fun r => ?_, ?_, ?_, ?_, fun c hc h3 => ?_⟩
  · rw [q1, hbc3, dec_B]
  · rw [q2, k3, c2]
  · rw [q3, k4, c1]
  · rw [q4, k5, c3]
  · obtain ⟨p1, p2, p3, p4⟩ := hc' c hc
    rw [p2, p3, p4]
    exact (hcol c hc h3).2.congr fun r => by rw [p1, bitB_one]

end C4W7.Block
