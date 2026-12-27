import C4W7.Block.Br78d

/-!
# 接检查器（五）：`checkPlan78` 通过 ⇒ 计划条件成立 (`C4W7.Block.Br78e`)
-/

namespace C4W7.Block

open C4W7 C4W7.PackTree C4W7.Check78Core

variable {g : BCfg} {cfg : C78Cfg} {B x : Nat}

theorem add7_bit {a : Nat → Nat} (ha : ∀ c i, (a c).testBit i = true → i = c) {i : Nat} :
    (add7 a).testBit i = true ↔ ∃ c, c < 7 ∧ (a c).testBit i = true := by
  have dis : ∀ {u v : Nat} (S : Nat → Prop), (∀ i, u.testBit i = true → S i) → (∀ i, v.testBit i = true → ¬ S i) →
      ∀ i, (Nat.add u v).testBit i = true ↔ (u.testBit i = true ∨ v.testBit i = true) := by
    intro u v S hu hv i
    rw [testBit_add_of_disjoint, Bool.or_eq_true]
    intro j
    cases h1 : u.testBit j
    · rfl
    · cases h2 : v.testBit j
      · rfl
      · exact absurd (hu j h1) (hv j h2)
  have h01 := dis (u := a 0) (v := a 1) (fun i => i = 0) (fun i h => ha 0 i h) (fun i h => by have := ha 1 i h; omega)
  have h23 := dis (u := a 2) (v := a 3) (fun i => i = 2) (fun i h => ha 2 i h) (fun i h => by have := ha 3 i h; omega)
  have h45 := dis (u := a 4) (v := a 5) (fun i => i = 4) (fun i h => ha 4 i h) (fun i h => by have := ha 5 i h; omega)
  have h03 := dis (u := Nat.add (a 0) (a 1)) (v := Nat.add (a 2) (a 3)) (fun i => i < 2)
    (fun i h => by rcases (h01 i).mp h with h | h; have := ha 0 i h; omega; have := ha 1 i h; omega)
    (fun i h => by rcases (h23 i).mp h with h | h; have := ha 2 i h; omega; have := ha 3 i h; omega)
  have h46 := dis (u := Nat.add (a 4) (a 5)) (v := a 6) (fun i => i < 6)
    (fun i h => by rcases (h45 i).mp h with h | h; have := ha 4 i h; omega; have := ha 5 i h; omega)
    (fun i h => by have := ha 6 i h; omega)
  have h06 := dis (u := Nat.add (Nat.add (a 0) (a 1)) (Nat.add (a 2) (a 3))) (v := Nat.add (Nat.add (a 4) (a 5)) (a 6)) (fun i => i < 4)
    (fun i h => by
      rcases (h03 i).mp h with h | h
      · rcases (h01 i).mp h with h | h; have := ha 0 i h; omega; have := ha 1 i h; omega
      · rcases (h23 i).mp h with h | h; have := ha 2 i h; omega; have := ha 3 i h; omega)
    (fun i h => by
      rcases (h46 i).mp h with h | h
      · rcases (h45 i).mp h with h | h; have := ha 4 i h; omega; have := ha 5 i h; omega
      · have := ha 6 i h; omega)
  unfold add7
  rw [h06, h03, h01, h23, h46, h45]
  constructor
  · rintro (((h | h) | (h | h)) | ((h | h) | h))
    · exact ⟨0, by omega, h⟩
    · exact ⟨1, by omega, h⟩
    · exact ⟨2, by omega, h⟩
    · exact ⟨3, by omega, h⟩
    · exact ⟨4, by omega, h⟩
    · exact ⟨5, by omega, h⟩
    · exact ⟨6, by omega, h⟩
  · rintro ⟨c, hc, h⟩
    match c, hc with
    | 0, _ => exact Or.inl (Or.inl (Or.inl h))
    | 1, _ => exact Or.inl (Or.inl (Or.inr h))
    | 2, _ => exact Or.inl (Or.inr (Or.inl h))
    | 3, _ => exact Or.inl (Or.inr (Or.inr h))
    | 4, _ => exact Or.inr (Or.inl (Or.inl h))
    | 5, _ => exact Or.inr (Or.inl (Or.inr h))
    | 6, _ => exact Or.inr (Or.inr h)
    | _ + 7, h => omega

theorem ite_bit {b : Bool} {c i : Nat} : (if b then Nat.shiftLeft 1 c else 0).testBit i = true ↔ b = true ∧ i = c := by
  cases b
  · simp only [Bool.false_eq_true, ite_false, false_and, Nat.zero_testBit]
  · simp only [ite_true, true_and]; rw [testBit_pow2, decide_eq_true_iff]

theorem live_t {T h f : Nat} : live78 T h f = true ↔ (f = 0 ∨ f = 3) ∧ h < T := by
  unfold live78; rw [Bool.and_eq_true, Bool.or_eq_true, beq_t, beq_t, ble_t]; exact Iff.rfl

theorem odd7 {T : Nat} {h f : Nat → Nat} {c : Nat} :
    (add7 (oddF T h f)).testBit c = true ↔ c < 7 ∧ (f c = 0 ∨ f c = 3) ∧ h c < T ∧ h c % 2 = 1 := by
  rw [add7_bit (a := oddF T h f) (fun c i h' => by unfold oddF at h'; exact (ite_bit.mp h').2)]
  constructor
  · rintro ⟨d, hd, h⟩
    obtain ⟨h1, rfl⟩ := ite_bit.mp h
    rw [Bool.and_eq_true, live_t, odd_t] at h1
    exact ⟨hd, h1.1.1, h1.1.2, h1.2⟩
  · rintro ⟨hd, h1, h2, h3⟩
    exact ⟨c, hd, ite_bit.mpr ⟨by rw [Bool.and_eq_true, live_t, odd_t]; exact ⟨⟨h1, h2⟩, h3⟩, rfl⟩⟩

theorem frz7 {T : Nat} {h f pa : Nat → Nat} {c : Nat} :
    (add7 (frzF T h f pa)).testBit c = true ↔ c < 7 ∧ (f c = 0 ∨ f c = 3) ∧ h c < T ∧ h c % 2 = 1 ∧ pa c ≠ 0 := by
  rw [add7_bit (a := frzF T h f pa) (fun c i h' => by unfold frzF at h'; exact (ite_bit.mp h').2)]
  constructor
  · rintro ⟨d, hd, h⟩
    obtain ⟨h1, rfl⟩ := ite_bit.mp h
    rw [Bool.and_eq_true, Bool.and_eq_true, live_t, odd_t, Bool.not_eq_true', beq_f] at h1
    exact ⟨hd, h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩
  · rintro ⟨hd, h1, h2, h3, h4⟩
    exact ⟨c, hd, ite_bit.mpr ⟨by rw [Bool.and_eq_true, Bool.and_eq_true, live_t, odd_t, Bool.not_eq_true', beq_f]; exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, rfl⟩⟩

theorem both7 {T : Nat} {h f pa : Nat → Nat} {c : Nat} :
    (Nat.sub (add7 (oddF T h f)) (add7 (frzF T h f pa))).testBit c = true ↔
      c < 7 ∧ (f c = 0 ∨ f c = 3) ∧ h c < T ∧ h c % 2 = 1 ∧ pa c = 0 := by
  rw [testBit_sub_of_subset, Bool.and_eq_true, Bool.not_eq_true', odd7]
  · constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
      refine ⟨h1, h2, h3, h4, Classical.byContradiction fun h6 => ?_⟩
      rw [frz7.mpr ⟨h1, h2, h3, h4, h6⟩] at h5; cases h5
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨⟨h1, h2, h3, h4⟩, ?_⟩
      cases h6 : (add7 (frzF T h f pa)).testBit c
      · rfl
      · exact absurd h5 (frz7.mp h6).2.2.2.2
  · intro i hi
    have := frz7.mp hi
    exact odd7.mpr ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩

/-- 计划起始时补充格的来源。 -/
def E0s (g : BCfg) (s : ASt) (c r : Nat) : Prop :=
  r = g.R ∧ (TbC g (s.B c) ∨ (s.f c = 2 ∧ s.h c = g.R + 1 ∧ s.B c g.R = 1))

theorem cs_tb (hc : CfgR g cfg) {c r : Nat} (h7 : c < 7) : Cs (computeTbW19 cfg B) c r ↔ r = g.R ∧ TbC g ((dec B x).B c) := by
  have hR := hc.R12
  have e : computeTbW19 cfg B = if !cfg.hasFreeInBlock then 0 else or7 fun c =>
      if twoBlackCol B cfg.R c then Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) cfg.R) else 0 := rfl
  rw [e, hc.free, hc.R]
  unfold TbC
  cases hf : g.free
  · simp only [Bool.not_false, ite_true, Bool.false_eq_true, false_and, and_false, iff_false]; exact cs_zero
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, true_and]
    rw [cs_or7' (S := fun i r => (Cs B i g.R ∧ Cs B i (g.R + 1)) ∧ r = g.R)]
    · rw [dec_B, dec_B]; exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨h7, h.2, h.1⟩⟩
    · intro i _ c r
      rw [cs_ite, cs_two (by omega), cs_bit (by omega)]
      exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩

theorem cs_rowR (hc : CfgR g cfg) {mm c r : Nat} : Cs (or7 (rowRCol78 cfg.R B x mm)) c r ↔
    c < 7 ∧ c ≠ mm ∧ colH9 x c = g.R + 1 ∧ Cs B c g.R ∧ r = g.R := by
  have hR := hc.R12
  rw [cs_or7' (S := fun i r => i ≠ mm ∧ colH9 x i = g.R + 1 ∧ Cs B i g.R ∧ r = g.R)]
  intro i _ c r
  unfold rowRCol78
  rw [cs_ite, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_f, beq_t, hc.R, cs_hasBit (by omega), cs_bit (by omega)]
  exact ⟨fun h => ⟨h.2.1, h.1.1.1, h.1.1.2, h.1.2, h.2.2⟩, fun h => ⟨⟨⟨h.2.1, h.2.2.1⟩, h.2.2.2.1⟩, h.1, h.2.2.2.2⟩⟩

theorem cs_rowN (hc : CfgR g cfg) {mm c r : Nat} : Cs (or7 (rowRNow78 cfg.R B x mm)) c r ↔
    c < 7 ∧ colF9 x c = 2 ∧ c ≠ mm ∧ colH9 x c = g.R + 1 ∧ Cs B c g.R ∧ r = g.R := by
  have hR := hc.R12
  rw [cs_or7' (S := fun i r => colF9 x i = 2 ∧ i ≠ mm ∧ colH9 x i = g.R + 1 ∧ Cs B i g.R ∧ r = g.R)]
  intro i _ c r
  unfold rowRNow78 rowRCol78
  rw [cs_ite, cs_ite, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_f, beq_t, beq_t, hc.R, cs_hasBit (by omega), cs_bit (by omega)]
  exact ⟨fun h => ⟨h.2.2.1, h.1, h.2.1.1.1, h.2.1.1.2, h.2.1.2, h.2.2.2⟩, fun h => ⟨h.2.1, ⟨⟨h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2.1⟩, h.1, h.2.2.2.2.2⟩⟩

theorem getU {U : Nat → Nat} {f : Nat} (hf : f < 7) : tempoGetU (U 0) (U 1) (U 2) (U 3) (U 4) (U 5) (U 6) f = U f := by
  match f, hf with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | _ + 7, h => omega

variable {pa pl : Nat → Nat}

theorem cs_owP (hc : CfgR g cfg) (hk : g.known = true) {c r : Nat}
    (ho : OwnC g (colH9 x c) (colF9 x c) (colM9 x c) (pa c) (pl c) True r) : Cs (owPF cfg B x pa pl c) c r :=
  cs_own hc hk (ib_ok hc) (by simpa using ho)

theorem cs_ul (hc : CfgR g cfg) (hk : g.known = true) {c r : Nat} (h : UUc g (colH9 x c) r) : Cs (ulF cfg.T (colH9 x) c) c r := by
  have h18 := hc.T18
  have T1 : Nat.sub cfg.T 1 = g.T - 1 := by rw [hc.T]; rfl
  unfold ulF
  rw [T1]
  refine (cs_col (low_range (by omega))).mpr ⟨rfl, ?_⟩
  rw [testBit_rangeMask, decide_eq_true_iff]
  have := h.2.2 hk
  exact ⟨h.2.1, by omega⟩

/-- **计划检查通过 ⇒ `PlanD`。** -/
theorem planF_ok (hg : g.Ok) (hc : CfgR g cfg) (hk : g.known = true) (hv : Val g B x) {C ps ps' : Nat} {am : Bool}
    (hCc : ∀ c r, Cs C c r → c < 7 ∧ Cov g (dec B x) c r)
    (h : planF cfg B (wF cfg.R B (colH9 x) (colM9 x)) (xF cfg.R (colH9 x) (colM9 x)) (earlyF cfg B (colH9 x)) x C
      (computeTbW19 cfg B) am pa pl ps = some ps') :
    ∃ mm y both bo E n, PlanD g (dec B x) pa pl mm y both bo E n := by
  obtain ⟨hC, hL, hRT⟩ := hg.kn hk
  have hR := hc.R12
  have h18 := hc.T18
  have hTe : g.T % 2 = 0 := by have := hg.C2; omega
  have hoddT : ∀ c, c < 7 → colH9 x c % 2 = 1 → colH9 x c < g.T := fun c h7 ho => by have := hv.hT c h7; omega
  unfold planF at h
  dsimp only at h
  generalize Nat.land (Nat.shiftRight ps 1) 7 = m at h
  generalize Nat.shiftRight ps 4 = ps1 at h
  split at h
  · cases h
  rename_i hm7
  have hm7 : m < 7 := Nat.lt_of_not_le fun h => hm7 (ble_t.mpr h)
  have eE : ∀ c, c < 7 → TbC g ((dec B x).B c) → E0s g (dec B x) c g.R := fun c _ h => ⟨rfl, Or.inl h⟩
  have eF : ∀ c, c < 7 → (dec B x).f c = 2 → (dec B x).h c = g.R + 1 → (dec B x).B c g.R = 1 → E0s g (dec B x) c g.R :=
    fun c _ h1 h2 h3 => ⟨rfl, Or.inr ⟨h1, h2, h3⟩⟩
  split at h
  · -- 模式一
    split at h
    · cases h
    · rename_i hbm
      have hbm : (add7 (frzF cfg.T (colH9 x) (colF9 x) pa)).testBit m = true := by
        rw [← land_bit]
        cases hz : Nat.beq (Nat.land (add7 (frzF cfg.T (colH9 x) (colF9 x) pa)) (Nat.shiftLeft 1 m)) 0
        · rfl
        · exact absurd hz hbm
      split at h
      · rename_i h1
        rw [Bool.and_eq_true, Bool.not_eq_true'] at h1
        obtain ⟨h1, h2⟩ := h1
        obtain ⟨c1, c2⟩ := can78_f h1
        have hX : ¬ XX g 7 0 := fun h => absurd h.1 (by omega)
        have hCc' : ∀ c r, Cs C c r → C2 g (dec B x) 7 0 c r := fun c r h => ⟨(hCc c r h).2, fun h' => by have := (hCc c r h).1; omega⟩
        have hP : ∀ c r, c < 7 → r < g.T → P0s g (dec B x) pa pl 7 0 c r → Cs (Nat.lor (Nat.lor (wF cfg.R B (colH9 x) (colM9 x))
            (xF cfg.R (colH9 x) (colM9 x))) (or7 (owPF cfg B x pa pl))) c r := by
          rintro c r h7 _ (h | ⟨_, h⟩ | ⟨h, _⟩)
          · exact cs_lor.mpr (Or.inl (cs_wx hc hv h7 h))
          · exact cs_lor.mpr (Or.inr (cs_or7.mpr ⟨c, h7, cs_owP hc hk h⟩))
          · omega
        have hV : ∀ c r, c < 7 → V0s g (dec B x) pa pl 7 0 c r → Cs (Nat.lor (wF cfg.R B (colH9 x) (colM9 x))
            (or7 fun c => Nat.land (owPF cfg B x pa pl c) (nextCell78 cfg c (colH9 x c) (colM9 x c)))) c r := by
          rintro c r h7 (h | ⟨_, h1, h2, h3⟩ | ⟨h, _⟩)
          · exact cs_lor.mpr (Or.inl (cs_w hc hv h7 h))
          · refine cs_lor.mpr (Or.inr (cs_or7.mpr ⟨c, h7, cs_land.mpr ⟨cs_owP hc hk h3, ?_⟩⟩))
            have hT := h3.1
            rw [h1] at hT ⊢
            exact cs_next hc hT h2
          · omega
        refine ⟨7, 0, _, _, E0s g (dec B x), 4, ⟨fun h => absurd h (by omega), fun c r h => h.1, ?_, fun h => absurd h (by omega), ?_, ?_, eE, eF,
          safeP_of hc (by omega) (can_ok c1).1 (can_ok (T := g.T) c1).2 c2 hCc' hP hV (fun h => absurd h hX),
          tempo_ok (s := dec B x) hc (by omega) (fun _ => rfl) hCc' ?_ (fun h => absurd h hX) 4 _ _ _ _ _
            (fun c => (Nat.sub (add7 (oddF cfg.T (colH9 x) (colF9 x))) (add7 (frzF cfg.T (colH9 x) (colF9 x) pa))).testBit c = true)
            (fun c => (Nat.sub (add7 (frzF cfg.T (colH9 x) (colF9 x) pa)) (Nat.shiftLeft 1 m)).testBit c = true) _ _ _ h2
            (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) ?_ ?_ hP hV (fun h => absurd h hX)⟩⟩
        · intro c h7 _ hf ho hpa
          exact both7.mpr ⟨h7, hf, by rw [hc.T]; exact hoddT c h7 ho, ho, hpa⟩
        · rintro c h7 _ (h | h)
          · have := both7.mp h; exact ⟨this.2.1, this.2.2.2.1⟩
          · have := frz7.mp ((sub_bit hbm).mp h).1; exact ⟨this.2.1, this.2.2.2.1⟩
        · intro c h7 h
          exact (frz7.mp ((sub_bit hbm).mp h).1).2.2.2.2
        · rintro f c r hf ⟨rfl, ⟨_, h⟩ | ⟨h, _⟩⟩
          · rw [getU hf]; exact cs_ul hc hk h
          · omega
        · intro c h7 h _; exact (both7.mp h).2.2.2.1
        · intro c h7 h h'
          exact (frz7.mp ((sub_bit hbm).mp h').1).2.2.2.2 (both7.mp h).2.2.2.2
      · cases h
  · -- 模式二
    generalize Nat.land ps1 31 = y at h
    split at h
    · cases h
    rename_i h1
    simp only [Bool.or_eq_true, not_or, Bool.and_eq_true, ble_t, hc.T, hc.R] at h1
    obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ := h1
    have a1 : ¬ ansF cfg B x m = true := a1
    have a1 : ¬ Ans g (colH9 x m) (colF9 x m) := fun h => a1 ((ans_ok hc hC hv hm7).mpr h)
    have a2 : colH9 x m % 2 = 0 := odd_f.mp (by simpa using a2)
    have a3 : ¬ y ≤ colH9 x m + 1 := a3
    have a4 : ¬ g.T ≤ y := a4
    have a5 : y % 2 = 0 := odd_f.mp (by simpa using a5)
    have a6 : ¬ (g.R ≤ y ∧ y + 1 ≤ g.R + 4) := a6
    split at h
    · cases h
    rename_i o ps3 hvb
    have hyr : y < g.R ∨ g.R + 4 ≤ y := by omega
    have hnow := vNow hc hv.bd hm7 hvb (by omega)
    have pm : PM g (dec B x) m y := {
      f0 := Classical.byContradiction fun h => a1 (Or.inl h)
      nc := Nat.lt_of_not_le fun h => a1 (Or.inr (Or.inl h))
      nb := fun h => a1 (Or.inr (Or.inr h))
      he := a2, ye := a5
      hy := by have : (dec B x).h m = colH9 x m := rfl; omega
      yr := hyr, yl := by omega, nw := hnow.2.2 }
    have hf0 : colF9 x m = 0 := pm.f0
    split at h
    · cases h
    rename_i h1
    rw [Bool.not_eq_true] at h1
    split at h
    · rename_i h2
      obtain ⟨c1, c2⟩ := can78_f h1
      have y1 : Nat.sub y 1 = y - 1 := rfl
      have h1' : colH9 x m + 2 ≤ y := by omega
      have hmine : ∀ r, MineC (colH9 x m) y r → Cs (mineF x m y) m r := by
        intro r h
        unfold mineF
        refine (cs_col (low_lor (low_land' (low_range (by omega))) (low_bit (by omega)))).mpr ⟨rfl, ?_⟩
        rw [testBit_lor, testBit_land, testBit_evenColMask, testBit_rangeMask, testBit_pow2, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff, y1]
        unfold MineC at h; omega
      have hC2 : ∀ c r, Cs (Nat.sub C (Nat.land C (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 m) (Nat.sub y 1))))) c r → C2 g (dec B x) m y c r := by
        intro c r h
        obtain ⟨h3, h4⟩ := cs_sub_land.mp h
        refine ⟨(hCc c r h3).2, fun h5 => h4 ((cs_bit (by omega)).mpr ⟨h5.1, by omega⟩)⟩
      have hP : ∀ c r, c < 7 → r < g.T → P0s g (dec B x) pa pl m y c r →
          Cs (qF (wF cfg.R B (colH9 x) (colM9 x)) (xF cfg.R (colH9 x) (colM9 x)) (mineF x m y) m (owPF cfg B x pa pl)) c r := by
        unfold qF
        rintro c r h7 _ (h | ⟨hne, h⟩ | ⟨rfl, h⟩)
        · exact cs_lor.mpr (Or.inl (cs_lor.mpr (Or.inl (cs_wx hc hv h7 h))))
        · refine cs_lor.mpr (Or.inr (cs_or7.mpr ⟨c, h7, ?_⟩))
          rw [ite_eq_right (fun h => hne (beq_t.mp h))]; exact cs_owP hc hk h
        · exact cs_lor.mpr (Or.inl (cs_lor.mpr (Or.inr (hmine r h))))
      have hV : ∀ c r, c < 7 → V0s g (dec B x) pa pl m y c r →
          Cs (vvF (wF cfg.R B (colH9 x) (colM9 x)) (mineF x m y) m (colH9 x m) (owPF cfg B x pa pl)
            (fun c => nextCell78 cfg c (colH9 x c) (colM9 x c))) c r := by
        unfold vvF
        rintro c r h7 (h | ⟨hne, h1, h2, h3⟩ | ⟨rfl, h, h'⟩)
        · exact cs_lor.mpr (Or.inl (cs_lor.mpr (Or.inl (cs_w hc hv h7 h))))
        · refine cs_lor.mpr (Or.inr (cs_or7.mpr ⟨c, h7, ?_⟩))
          rw [ite_eq_right (fun h => hne (beq_t.mp h))]
          refine cs_land.mpr ⟨cs_owP hc hk h3, ?_⟩
          have hT := h3.1
          rw [h1] at hT ⊢
          exact cs_next hc hT h2
        · refine cs_lor.mpr (Or.inl (cs_lor.mpr (Or.inr (cs_land.mpr ⟨hmine r h, cs_lor.mpr ?_⟩))))
          exact h'.imp (fun h => (cs_bit (by omega)).mpr ⟨rfl, h⟩) fun h => (cs_bit (by show colH9 x c + 1 < 19; omega)).mpr ⟨rfl, h⟩
      have hE : XX g m y → ∀ c r, c < 7 → (E0s g (dec B x) c r ↔ Cs (e0F cfg.R B x m y (computeTbW19 cfg B)) c r) := by
        intro hX c r h7
        have hyR := hX.2
        unfold e0F E0s
        rw [ite_eq_left (beq_t.mpr (by rw [hc.R]; exact hyR)), cs_lor, cs_tb (x := x) hc h7, cs_rowN hc]
        have ef : (dec B x).f c = colF9 x c := rfl
        have eh : (dec B x).h c = colH9 x c := rfl
        rw [ef, eh, dec_B]
        constructor
        · rintro ⟨h1, h2 | ⟨h2, h3, h4⟩⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h7, h2, fun h => by rw [h, hf0] at h2; omega, h3, h4, h1⟩
        · rintro (⟨h1, h2⟩ | ⟨_, h2, _, h3, h4, h1⟩)
          · exact ⟨h1, Or.inl h2⟩
          · exact ⟨h1, Or.inr ⟨h2, h3, h4⟩⟩
      have hRw : XX g m y → ∀ f c r, f < 7 → c = f → (RC g (dec B x) m f c r ↔ Cs (rwF cfg.R B x m y) c r) := by
        intro hX f c r hf hcf
        have hyR := hX.2
        subst hcf
        unfold rwF RC
        rw [ite_eq_left (beq_t.mpr (by rw [hc.R]; exact hyR)), cs_rowR hc]
        have eh : (dec B x).h c = colH9 x c := rfl
        rw [eh, dec_B]
        exact ⟨fun h => ⟨hf, h.2⟩, fun h => ⟨rfl, h.2⟩⟩
      have hU : ∀ f c r, f < 7 → UC g (dec B x) m y f c r → Cs (tempoGetU (upF cfg x m y 0) (upF cfg x m y 1) (upF cfg x m y 2)
          (upF cfg x m y 3) (upF cfg x m y 4) (upF cfg x m y 5) (upF cfg x m y 6) f) c r := by
        rintro f c r hf ⟨rfl, h⟩
        rw [getU (U := upF cfg x m y) hf]
        unfold upF
        rcases h with ⟨hne, h⟩ | ⟨rfl, h⟩
        · rw [ite_eq_right (fun h => hne (beq_t.mp h).symm)]; exact cs_ul hc hk h
        · rw [ite_eq_left (beq_t.mpr rfl)]
          refine (cs_col (low_range (by omega))).mpr ⟨rfl, ?_⟩
          rw [testBit_rangeMask, decide_eq_true_iff]; exact h
      have hbo : ∀ c, (Nat.lor (Nat.sub (add7 (oddF cfg.T (colH9 x) (colF9 x))) (add7 (frzF cfg.T (colH9 x) (colF9 x) pa)))
          (Nat.shiftLeft 1 m)).testBit c = true ↔ ((c < 7 ∧ (colF9 x c = 0 ∨ colF9 x c = 3) ∧ colH9 x c < cfg.T ∧ colH9 x c % 2 = 1 ∧ pa c = 0) ∨ c = m) := by
        intro c
        rw [testBit_lor, Bool.or_eq_true, both7, testBit_pow2, decide_eq_true_iff]
      refine ⟨m, y, _, _, E0s g (dec B x), 4, ⟨fun _ => pm, fun c r h => h.1, ?_, ?_, ?_, ?_, eE, eF,
        safeP_of hc (by omega) (can_ok c1).1 (can_ok (T := g.T) c1).2 c2 hC2 hP hV hE,
        tempo_ok (s := dec B x) hc (by omega) (fun _ => rfl) hC2 hU hRw 4 _ _ _ _ _
          (fun c => (Nat.lor (Nat.sub (add7 (oddF cfg.T (colH9 x) (colF9 x))) (add7 (frzF cfg.T (colH9 x) (colF9 x) pa)))
            (Nat.shiftLeft 1 m)).testBit c = true)
          (fun c => (add7 (frzF cfg.T (colH9 x) (colF9 x) pa)).testBit c = true) _ _ _ h2
          (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) ?_ ?_ hP hV hE⟩⟩
      · intro c h7 _ hf ho hpa
        exact (hbo c).mpr (Or.inl ⟨h7, hf, by rw [hc.T]; exact hoddT c h7 ho, ho, hpa⟩)
      · intro _
        refine ⟨(hbo m).mpr (Or.inr rfl), fun h => ?_⟩
        have := (frz7.mp h).2.2.2.1; omega
      · rintro c h7 hne (h | h)
        · have := ((hbo c).mp h).resolve_right hne; exact ⟨this.2.1, this.2.2.2.1⟩
        · have := frz7.mp h; exact ⟨this.2.1, this.2.2.2.1⟩
      · intro c h7 h
        exact (frz7.mp h).2.2.2.2
      · intro c h7 h hne; exact (((hbo c).mp h).resolve_right hne).2.2.2.1
      · intro c h7 h h'
        have h' := frz7.mp h'
        rcases (hbo c).mp h with h | h
        · exact h'.2.2.2.2 h.2.2.2.2
        · rw [h] at h'; omega
    · cases h

end C4W7.Block
