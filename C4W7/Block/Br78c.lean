import C4W7.Block.Br78b

/-!
# 接检查器（三）：白方的格子集合与安全检查 (`C4W7.Block.Br78c`)
-/

namespace C4W7.Block

open C4W7 C4W7.PackTree C4W7.Check78Core

variable {g : BCfg} {cfg : C78Cfg} {B x : Nat}

theorem low_occ {n : Nat} (h : n ≤ 19) : Low19 (Nat.sub (Nat.shiftLeft 1 n) 1) := by
  intro i hi; rw [testBit_pow2_sub_one', decide_eq_true_iff] at hi; omega

theorem cs_occ {h : Nat → Nat} (hh : ∀ c, c < 7 → h c ≤ 18) {c r : Nat} : Cs (occF h) c r ↔ c < 7 ∧ r < h c := by
  unfold occF
  have := @cs_or7_col (fun c => Nat.sub (Nat.shiftLeft 1 (h c)) 1) (fun i hi => low_occ (by have := hh i hi; omega)) c r
  rw [this, testBit_pow2_sub_one', decide_eq_true_iff]

theorem bd_occ {h : Nat → Nat} (hh : ∀ c, c < 7 → h c ≤ 18) : Bd (occF h) := by
  refine bd_or7 fun i hi => ?_
  intro p hp
  rw [testBit_shiftLeft, testBit_pow2_sub_one', Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at hp
  have e : Nat.mul 19 i = 19 * i := rfl
  have := hh i hi
  rw [e] at hp; omega

theorem min_eq (a b : Nat) : minNat a b = min a b := by
  unfold minNat
  by_cases h : a ≤ b
  · rw [ite_eq_left (ble_t.mpr h)]; omega
  · rw [ite_eq_right (fun h' => h (ble_t.mp h'))]; omega

theorem cs_x {R : Nat} (hR : R + 4 ≤ 19) {h m : Nat → Nat} {c r : Nat} :
    Cs (xF R h m) c r ↔ c < 7 ∧ m c ≠ 0 ∧ R ≤ r ∧ r < h c ∧ r < R + 4 := by
  unfold xF
  rw [cs_or7' (S := fun i r => m i ≠ 0 ∧ R ≤ r ∧ r < h i ∧ r < R + 4)]
  intro i _ c r
  unfold xColMask19
  by_cases hm : m i = 0
  · rw [ite_eq_left (beq_t.mpr hm)]; simp only [hm, ne_eq, not_true, false_and, and_false, iff_false]; exact cs_zero
  · have e : Nat.add R 4 = R + 4 := rfl
    rw [ite_eq_right (fun h' => hm (beq_t.mp h')), min_eq, e, cs_col (low_range (by omega)), testBit_rangeMask, decide_eq_true_iff]
    constructor
    · rintro ⟨a, b, d⟩; exact ⟨a, hm, b, by omega, by omega⟩
    · rintro ⟨a, _, b, d, e⟩; exact ⟨a, b, by omega⟩

/-- 检查器的有效性检查给出的事实。 -/
structure Val (g : BCfg) (B x : Nat) : Prop where
  hT : ∀ c, c < 7 → colH9 x c ≤ g.T
  bd : Bd B
  occ : ∀ c r, Cs B c r → r < colH9 x c
  nx : ∀ c r, c < 7 → colM9 x c ≠ 0 → g.R ≤ r → r < colH9 x c → r < g.R + 4 → ¬ Cs B c r
  ib : ∀ c, c < 7 → colF9 x c = 0 → InB g.R (colH9 x c) → ibF ⟨g.T, g.R, g.free⟩ B x c = true
  sh : ∀ c, c < 7 → colF9 x c = 0 → colH9 x c ≤ g.R ∨ g.R + 5 ≤ colH9 x c ∨ ibF ⟨g.T, g.R, g.free⟩ B x c = true
  m2 : ∀ c, c < 7 → 2 ≤ colM9 x c → g.R + 2 ≤ colH9 x c

theorem cfg_eq (hc : CfgR g cfg) : cfg = ⟨g.T, g.R, g.free⟩ := by
  cases cfg; obtain ⟨a, b, c, _, _⟩ := hc; dsimp only at a b c; rw [a, b, c]

theorem and9 {a b c0 c1 c2 c3 c4 c5 c6 : Bool} (h : (a && b && c0 && c1 && c2 && c3 && c4 && c5 && c6) = true) :
    a = true ∧ b = true ∧ ∀ (p : Nat → Bool), p 0 = c0 → p 1 = c1 → p 2 = c2 → p 3 = c3 → p 4 = c4 → p 5 = c5 → p 6 = c6 →
      ∀ c, c < 7 → p c = true := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  refine ⟨h1, h2, fun p e0 e1 e2 e3 e4 e5 e6 => and7_iff.mp ?_⟩
  unfold and7; rw [e0, e1, e2, e3, e4, e5, e6, h3, h4, h5, h6, h7, h8, h9]; rfl

theorem valid_ok (hc : CfgR g cfg) (h : validF cfg B x = true) : Val g B x := by
  have hR := hc.R12
  have hT := hc.T18
  obtain ⟨h1, h2, h3⟩ := and9 h
  have h3 := h3 (fun c => colValid78 cfg B c (colH9 x c) (colF9 x c) (colM9 x c)) rfl rfl rfl rfl rfl rfl rfl
  have hh : ∀ c, c < 7 → colH9 x c ≤ g.T := by
    intro c hc'
    have := h3 c hc'
    unfold colValid78 at this
    simp only [Bool.and_eq_true] at this
    have := this.1.1.1.1.1.1.1
    rw [ble_t, hc.T] at this; exact this
  have hh18 : ∀ c, c < 7 → colH9 x c ≤ 18 := fun c h => Nat.le_trans (hh c h) hT
  have h1 := nat_land_self_iff.mp (beq_t.mp h1)
  have hbd : Bd B := fun p hp => bd_occ hh18 p (h1 p hp)
  have hib : ∀ c, c < 7 → colF9 x c = 0 → InB g.R (colH9 x c) ∨ (g.R + 2 ≤ colH9 x c ∧ colH9 x c ≤ g.R + 4) → ibF ⟨g.T, g.R, g.free⟩ B x c = true := by
    intro c hc' hf hb
    have h4 := h3 c hc'
    rw [cfg_eq hc] at h4
    unfold colValid78 at h4
    simp only [Bool.and_eq_true] at h4
    obtain ⟨⟨_, h5⟩, h6⟩ := h4
    have f0 : Nat.beq (colF9 x c) 0 = true := beq_t.mpr hf
    by_cases h2' : g.R + 2 ≤ colH9 x c ∧ colH9 x c ≤ g.R + 4
    · have e1 : Nat.ble (Nat.add g.R 2) (colH9 x c) = true := ble_t.mpr h2'.1
      have e2 : Nat.ble (colH9 x c) (Nat.add g.R 4) = true := ble_t.mpr h2'.2
      try dsimp only at h5
      rw [f0, e1, e2] at h5
      exact h5
    · unfold ibF inBlock78
      rw [f0]
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      try dsimp only at h6
      try dsimp only
      have hb : colH9 x c = g.R ∨ colH9 x c = g.R + 1 := by unfold InB at hb; omega
      rcases hb with hb | hb
      · rw [ite_eq_left (beq_t.mpr hb)]
      · have e1 : Nat.beq (colH9 x c) (Nat.add g.R 1) = true := beq_t.mpr hb
        have e0 : ¬ Nat.beq (colH9 x c) g.R = true := fun h => by have := beq_t.mp h; omega
        rw [ite_eq_right e0, ite_eq_left e1]
        rw [f0, e1] at h6
        simpa using h6
  refine ⟨hh, hbd, ?_, ?_, fun c hc' hf hb => hib c hc' hf (Or.inl hb), fun c hc' hf => ?_, fun c hc' hm => ?_⟩
  · intro c r h
    exact ((cs_occ hh18).mp ⟨h.1, h1 _ h.2⟩).2
  · intro c r hc' hm a b d hB
    have hx : Cs (xF cfg.R (colH9 x) (colM9 x)) c r := (cs_x (by rw [hc.R]; omega)).mpr ⟨hc', hm, by rw [hc.R]; exact a, b, by rw [hc.R]; exact d⟩
    have := cs_land.mpr ⟨hB, hx⟩
    rw [beq_t.mp h2] at this; exact cs_zero this
  · by_cases h1 : colH9 x c ≤ g.R
    · exact Or.inl h1
    · by_cases h2 : g.R + 5 ≤ colH9 x c
      · exact Or.inr (Or.inl h2)
      · refine Or.inr (Or.inr (hib c hc' hf ?_))
        unfold InB; omega
  · have h4 := h3 c hc'
    unfold colValid78 at h4
    simp only [Bool.and_eq_true] at h4
    have h5 := h4.1.1.1.1.2
    rw [ite_eq_left (ble_t.mpr hm), ble_t, hc.R] at h5
    exact h5

theorem ib_ok (hc : CfgR g cfg) {c : Nat} (h : ibF cfg B x c = true) : InBlk g.R (colH9 x c) (colF9 x c) := by
  unfold ibF inBlock78 at h
  rw [hc.R] at h
  split at h
  · cases h
  · rename_i h1
    rw [Bool.not_eq_true', beq_f] at h1
    refine ⟨Classical.byContradiction h1, ?_⟩
    dsimp only at h
    split at h
    · rename_i h2; exact Or.inl (beq_t.mp h2)
    · split at h
      · rename_i h2; exact Or.inr (Or.inl (beq_t.mp h2))
      · split at h
        · rename_i h2; rw [Bool.and_eq_true] at h2; exact Or.inr (Or.inr (beq_t.mp h2.2))
        · cases h

theorem ans_ok (hc : CfgR g cfg) (hC : g.CAP = g.T) (hv : Val g B x) {c : Nat} (h7 : c < 7) :
    ansF cfg B x c = true ↔ Ans g (colH9 x c) (colF9 x c) := by
  unfold ansF
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_f, ble_t, hc.T]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (ib_ok hc h).2)
  · intro h
    by_cases hf : colF9 x c = 0
    · rcases h with h | h | h
      · exact absurd hf h
      · exact Or.inl (Or.inr (by omega))
      · refine Or.inr ?_
        rw [cfg_eq hc]; exact hv.ib c h7 hf h
    · exact Or.inl (Or.inl hf)

/-! ## 三个格子集合 -/

theorem cs_w (hc : CfgR g cfg) (hv : Val g B x) {c r : Nat} (h7 : c < 7) (h : WW g ((dec B x).B c) (colH9 x c) (colM9 x c) r) :
    Cs (wF cfg.R B (colH9 x) (colM9 x)) c r := by
  have hR := hc.R12
  have hh18 : ∀ c, c < 7 → colH9 x c ≤ 18 := fun c h => Nat.le_trans (hv.hT c h) hc.T18
  obtain ⟨h1, h2, h3⟩ := h
  rw [ne_eq, dec_B] at h2
  unfold wF
  refine cs_xor.mpr (Or.inl ⟨cs_xor.mpr (Or.inl ⟨(cs_occ hh18).mpr ⟨h7, h1⟩, h2⟩), fun h => h3 ?_⟩)
  have := (cs_x (by rw [hc.R]; omega)).mp h
  rw [hc.R] at this
  exact ⟨this.2.1, this.2.2.1, this.2.2.2.2⟩

theorem cs_wx (hc : CfgR g cfg) (hv : Val g B x) {c r : Nat} (h7 : c < 7) (h : WX ((dec B x).B c) (colH9 x c) r) :
    Cs (Nat.lor (wF cfg.R B (colH9 x) (colM9 x)) (xF cfg.R (colH9 x) (colM9 x))) c r := by
  have hR := hc.R12
  by_cases hx : colM9 x c ≠ 0 ∧ g.R ≤ r ∧ r < g.R + 4
  · exact cs_lor.mpr (Or.inr ((cs_x (by rw [hc.R]; omega)).mpr ⟨h7, hx.1, by rw [hc.R]; exact hx.2.1, h.1, by rw [hc.R]; exact hx.2.2⟩))
  · exact cs_lor.mpr (Or.inl (cs_w hc hv h7 ⟨h.1, h.2, hx⟩))

theorem cs_cov (hc : CfgR g cfg) (hv : Val g B x) {mx : Bool} {c r : Nat}
    (h : Cs (covF cfg.T cfg.R B (colH9 x) (colM9 x) mx) c r) : c < 7 ∧ Cov g (dec B x) c r := by
  have hR := hc.R12
  have hT := hc.T18
  unfold covF at h
  rw [hc.T, hc.R] at h
  show c < 7 ∧ CovC g ((dec B x).B c) (colH9 x c) (colM9 x c) r
  unfold CovC
  rcases cs_lor.mp h with h | h
  · obtain ⟨a, b⟩ := cs_land.mp h
    have b := (cs_rows (by omega)).mp b
    refine ⟨b.1, Or.inr (Or.inl ?_)⟩
    obtain ⟨a1, a2⟩ := a
    rw [testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff] at a2
    by_cases hr : 1 ≤ r
    · refine ⟨hr, dec_B.mpr ⟨by omega, ?_⟩⟩
      have e : 19 * c + r - 1 = 19 * c + (r - 1) := by omega
      rw [e] at a2; exact a2.2
    · exfalso
      have := hv.bd _ a2.2
      omega
  · rcases cs_lor.mp h with h | h
    · have := (@cs_or7_col (fun c => rangeMask (Nat.add (colH9 x c) 1) g.T) (fun i _ => low_range (by omega)) c r).mp h
      rw [testBit_rangeMask, decide_eq_true_iff] at this
      have h2 : colH9 x c + 1 ≤ r := this.2.1
      exact ⟨this.1, Or.inl (by omega)⟩
    · split at h
      · exact absurd h cs_zero
      · obtain ⟨i, hi, h⟩ := cs_or7.mp h
        split at h
        · exact absurd h cs_zero
        · rename_i hm
          have hm : colM9 x i ≠ 0 := fun h => hm (beq_t.mpr h)
          obtain ⟨rfl, h'⟩ := (cs_col (low_range (by show g.R + 4 ≤ 19; omega))).mp h
          rw [testBit_rangeMask, decide_eq_true_iff] at h'
          have h1 : g.R + 1 ≤ r := h'.1
          have h2 : r < g.R + 4 := h'.2
          exact ⟨hi, Or.inr (Or.inr ⟨hm, by omega, h2⟩)⟩

/-- `ownCol78` 的一列掩码。 -/
theorem cs_own (hc : CfgR g cfg) (hk : g.known = true) {fin : Bool} {c h f m pa pl r : Nat} {ib : Bool}
    (hib : ib = true → InBlk g.R h f) (h' : OwnC g h f m pa pl (fin = true) r) :
    Cs (ownCol78 cfg c h f m ib pa pl fin) c r := by
  have hR := hc.R12
  have hT := hc.T18
  obtain ⟨h1, h2, h3⟩ := h'
  unfold ownCol78
  rw [hc.T, hc.R]
  have T1 : Nat.sub g.T 1 = g.T - 1 := rfl
  have R4 : Nat.add g.R 4 = g.R + 4 := rfl
  dsimp only
  rw [T1, R4]
  by_cases f1 : f = 1
  · exfalso
    rcases h3 with h | h | h
    · rw [hk] at h; exact absurd h.2.1 (by decide)
    · omega
    · omega
  · rw [ite_eq_right (fun h => f1 (beq_t.mp h))]
    by_cases f2 : f = 2
    · rw [ite_eq_left (beq_t.mpr f2)]
      refine (cs_col (low_range (by omega))).mpr ⟨rfl, ?_⟩
      rw [testBit_rangeMask, decide_eq_true_iff]
      rcases h3 with h | h | h
      · omega
      · have := h.2 hk; omega
      · omega
    · rw [ite_eq_right (fun h => f2 (beq_t.mp h))]
      have h3 : (f = 0 ∨ f = 3) ∧ _ := h3.resolve_left (fun h => f1 h.1) |>.resolve_left (fun h => f2 h.1)
      obtain ⟨hf, h3⟩ := h3
      have par : ∀ {lim : Nat}, (r - h) % 2 = 0 → r < lim →
          (Nat.land (if isOddN h then oddColMask else evenColMask) (rangeMask h lim)).testBit r = true := by
        intro lim hp hl
        rw [testBit_land, testBit_rangeMask, decide_eq_true (⟨h2, hl⟩ : h ≤ r ∧ r < lim), Bool.and_true]
        cases ho : isOddN h
        · have := odd_f.mp ho
          simp only [Bool.false_eq_true, ite_false]
          rw [testBit_evenColMask, decide_eq_true_iff]; omega
        · have := odd_t.mp ho
          simp only [ite_true]
          rw [testBit_oddColMask, decide_eq_true_iff]; omega
      have anyE : (if Nat.beq pa 0 then 99 else pa) = anyV pa := by
        unfold anyV
        by_cases h : pa = 0
        · rw [ite_eq_left (beq_t.mpr h), ite_eq_left h]
        · rw [ite_eq_right (fun h' => h (beq_t.mp h')), ite_eq_right h]
      rw [anyE]
      have lowE : (if Nat.ble (g.R + 4) (anyV pa) then anyV pa else if Nat.beq pl 0 then 99 else pl) = lowV g.R pa pl := by
        unfold lowV
        by_cases h : g.R + 4 ≤ anyV pa
        · rw [ite_eq_left (ble_t.mpr h), ite_eq_left h]
        · rw [ite_eq_right (fun h' => h (ble_t.mp h')), ite_eq_right h]
          by_cases h : pl = 0
          · rw [ite_eq_left (beq_t.mpr h), ite_eq_left h]
          · rw [ite_eq_right (fun h' => h (beq_t.mp h')), ite_eq_right h]
      rw [lowE, min_eq, min_eq]
      have lowp : ∀ lim, lim ≤ 19 → Low19 (Nat.land (if isOddN h then oddColMask else evenColMask) (rangeMask h lim)) :=
        fun lim hl => low_land' (low_range hl)
      have hl1 : min (lowV g.R pa pl) (g.R + 4) ≤ 19 := by omega
      have hl2 : min (anyV pa) g.T ≤ 19 := by omega
      generalize hp1 : (if Nat.ble (g.R + 4) (anyV pa) && (fin || !ib) then
          Nat.lor (Nat.land (if isOddN h then oddColMask else evenColMask) (rangeMask h (min (lowV g.R pa pl) (g.R + 4))))
            (Nat.land (if isOddN h then oddColMask else evenColMask) (rangeMask h (min (anyV pa) g.T)))
        else Nat.land (if isOddN h then oddColMask else evenColMask) (rangeMask h (min (lowV g.R pa pl) (g.R + 4)))) = p1
      have low1 : Low19 p1 := by
        subst hp1; split
        · exact low_lor (lowp _ hl1) (lowp _ hl2)
        · exact lowp _ hl1
      have low2 : Low19 (if live78 g.T h f && isOddN h then Nat.sub p1 (Nat.land p1 (Nat.shiftLeft 1 (g.T - 1))) else p1) := by
        split
        · exact low_sub low1
        · exact low1
      have key : ((r - h) % 2 = 0 ∧ (r < min (lowV g.R pa pl) (g.R + 4) ∨ (g.R + 4 ≤ anyV pa ∧ (fin = true ∨ ¬ InBlk g.R h f) ∧ r < anyV pa)) ∧
            ¬ (g.known = true ∧ h % 2 = 1 ∧ r + 1 = g.T)) →
          (if live78 g.T h f && isOddN h then Nat.sub p1 (Nat.land p1 (Nat.shiftLeft 1 (g.T - 1))) else p1).testBit r = true := by
        rintro ⟨k1, k2, k3⟩
        have t1 : p1.testBit r = true := by
          subst hp1
          rcases k2 with k2 | ⟨k2, k4, k5⟩
          · split
            · rw [testBit_lor, par k1 k2]; rfl
            · exact par k1 k2
          · have hcond : (Nat.ble (g.R + 4) (anyV pa) && (fin || !ib)) = true := by
              rw [ble_t.mpr k2, Bool.true_and, Bool.or_eq_true]
              rcases k4 with k4 | k4
              · exact Or.inl k4
              · right; cases hb : ib
                · rfl
                · exact absurd (hib hb) k4
            rw [ite_eq_left hcond, testBit_lor, par k1 (by omega : r < min (anyV pa) g.T), Bool.or_true]
        split
        · rename_i ho
          rw [Bool.and_eq_true, odd_t] at ho
          rw [testBit_sub_land, t1, testBit_pow2, decide_eq_false (fun he => k3 ⟨hk, ho.2, by omega⟩)]; rfl
        · exact t1
      by_cases m0 : m = 0
      · have : (!(Nat.beq m 0)) = false := by rw [beq_t.mpr m0]; rfl
        rw [ite_eq_right (by rw [this]; decide)]
        refine (cs_col low2).mpr ⟨rfl, key ?_⟩
        rcases h3 with h | h
        · exact h
        · exact absurd m0 h.1
      · have : (!(Nat.beq m 0)) = true := by rw [Bool.not_eq_true', beq_f]; exact m0
        rw [ite_eq_left this]
        refine (cs_col (low_lor low2 (low_range (by omega)))).mpr ⟨rfl, ?_⟩
        rw [testBit_lor, Bool.or_eq_true]
        rcases h3 with h | h
        · exact Or.inl (key h)
        · right; rw [testBit_rangeMask, decide_eq_true_iff]; exact ⟨h2, h.2⟩

/-! ## 安全检查 -/

theorem FlatOK.weaken {T : Nat} {P P' C C' : Nat → Nat → Prop} (h : FlatOK T P C) (hP : ∀ c r, c < 7 → r < T → P' c r → P c r)
    (hC : ∀ c r, c < 7 → C c r → C' c r) : FlatOK T P' C' := by
  intro d c r hc hr hp i hi
  exact hC _ _ (by omega) (h d c r hc hr (fun i hi => hP _ _ (by omega) (hr i hi) (hp i hi)) i hi)

theorem VertOK.weaken {V V' : Nat → Nat → Prop} (h : VertOK V) (hV : ∀ c r, c < 7 → V' c r → V c r) : VertOK V' :=
  fun c r hc a b d e => h c r hc (hV _ _ hc a) (hV _ _ hc b) (hV _ _ hc d) (hV _ _ hc e)

theorem can78_f {P V C E : Nat} (h : can78 cfg P V C E = false) : canLit P V C = false ∧ canUpperExtra78 cfg P E C = false := by
  unfold can78 at h; simp only [forceN_eq, Bool.or_eq_false_iff] at h; exact h

variable {pa pl : Nat → Nat}

theorem cs_ow (hc : CfgR g cfg) (hk : g.known = true) (hC : g.CAP = g.T) (hv : Val g B x) {c r : Nat} (h7 : c < 7)
    (ha : Ans g (colH9 x c) (colF9 x c)) (ho : OwnC g (colH9 x c) (colF9 x c) (colM9 x c) (pa c) (pl c) False r) :
    Cs (owF cfg B x pa pl c) c r := by
  unfold owF
  rw [ite_eq_left ((ans_ok hc hC hv h7).mpr ha)]
  exact cs_own hc hk (ib_ok hc) (by simpa using ho)

theorem wp_ok (hc : CfgR g cfg) (hk : g.known = true) (hC : g.CAP = g.T) (hv : Val g B x) {c r : Nat} (h7 : c < 7)
    (h : WPs g (dec B x) pa pl False c r) : Cs (wpF cfg B x pa pl) c r := by
  unfold wpF
  rcases h with h | ⟨h1, h2⟩
  · exact cs_lor.mpr (Or.inl (cs_wx hc hv h7 h))
  · exact cs_lor.mpr (Or.inr (cs_or7.mpr ⟨c, h7, cs_ow hc hk hC hv h7 (h1.resolve_left id) h2⟩))

/-- 列顶那一格的掩码。 -/
theorem cs_next (hc : CfgR g cfg) {c h m : Nat} (hT : h < g.T) (hm : ¬ (m ≠ 0 ∧ h < g.R + 4)) : Cs (nextCell78 cfg c h m) c h := by
  have h18 := hc.T18
  unfold nextCell78
  rw [hc.T, hc.R, ite_eq_right]
  · exact (cs_bit (by omega)).mpr ⟨rfl, rfl⟩
  · intro h'
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_f, ble_t] at h'
    rcases h' with h' | h'
    · omega
    · exact hm ⟨h'.1, h'.2⟩

theorem wv_ok (hc : CfgR g cfg) (hk : g.known = true) (hC : g.CAP = g.T) (hv : Val g B x) {c r : Nat} (h7 : c < 7)
    (h : WVs g (dec B x) pa pl False c r) : Cs (wvF cfg B x pa pl) c r := by
  unfold wvF
  rcases h with h | ⟨h1, h2, h3, h4⟩
  · exact cs_lor.mpr (Or.inl (cs_w hc hv h7 h))
  · have ha := h1.resolve_left id
    refine cs_lor.mpr (Or.inr (cs_or7.mpr ⟨c, h7, ?_⟩))
    rw [ite_eq_left ((ans_ok hc hC hv h7).mpr ha)]
    refine cs_land.mpr ⟨cs_ow hc hk hC hv h7 ha h4, ?_⟩
    have hT := h4.1
    rw [h2] at hT ⊢
    exact cs_next hc hT h3

theorem bit_ne {n : Nat} : Nat.shiftLeft 1 n ≠ 0 := by
  intro h
  have := testBit_pow2 n n
  rw [h, Nat.zero_testBit] at this; simp at this

theorem exV_zero {c : Nat} (h : exPF cfg B x pa c = 0) : exVF cfg B x pa c = 0 := by
  unfold exPF at h; unfold exVF
  split at h
  · exact absurd h bit_ne
  · rename_i h1
    rw [ite_eq_right h1]
    split at h
    · exact absurd h bit_ne
    · split at h
      · exact absurd h bit_ne
      · rename_i h3
        rw [ite_eq_right]
        intro h4
        apply h3
        simp only [Bool.and_eq_true] at h4 ⊢
        exact ⟨h4.1.1, h4.2⟩

theorem safe_ok {WP WV C E : Nat} {exP exV : Nat → Nat} (h0 : ∀ c, c < 7 → exP c = 0 → exV c = 0)
    (h : safeF cfg WP WV C E exP exV = true) :
    canLit WP WV C = false ∧ ∀ c, c < 7 → ∃ P V, canLit P V C = false ∧ (∀ c' r, Cs WP c' r ∨ Cs (exP c) c' r → Cs P c' r) ∧
      (∀ c' r, Cs WV c' r ∨ Cs (exV c) c' r → Cs V c' r) := by
  unfold safeF at h
  split at h
  · rename_i h1
    rw [Bool.not_eq_true'] at h1
    have h1 := (can78_f h1).1
    refine ⟨?_, fun c hc => ⟨_, _, h1, fun c' r h => cs_lor.mpr (h.imp id fun h => cs_or7.mpr ⟨c, hc, h⟩),
      fun c' r h => cs_lor.mpr (h.imp id fun h => cs_or7.mpr ⟨c, hc, h⟩)⟩⟩
    rw [canLit_eq] at h1 ⊢
    exact canBitPar19_mono (fun i h => by rw [testBit_lor, h]; rfl) (fun i h => by rw [testBit_lor, h]; rfl) h1
  · split at h
    · cases h
    · rename_i h2
      rw [Bool.not_eq_true] at h2
      have h2 := (can78_f h2).1
      refine ⟨h2, fun c hc => ?_⟩
      have h3 := and7_iff.mp h c hc
      split at h3
      · rename_i h4
        have h4 := beq_t.mp h4
        refine ⟨WP, WV, h2, fun c' r h => h.elim id fun h => ?_, fun c' r h => h.elim id fun h => ?_⟩
        · rw [h4] at h; exact absurd h cs_zero
        · rw [h0 c hc h4] at h; exact absurd h cs_zero
      · rw [Bool.not_eq_true'] at h3
        exact ⟨_, _, (can78_f h3).1, fun c' r h => cs_lor.mpr h, fun c' r h => cs_lor.mpr h⟩

/-- 白的动作安全。 -/
theorem safeOK_of (hc : CfgR g cfg) (hk : g.known = true) (hC : g.CAP = g.T) (hTe : g.T % 2 = 0) (hv : Val g B x) {C E : Nat}
    (hCc : ∀ c r, Cs C c r → c < 7 ∧ Cov g (dec B x) c r)
    (h : safeF cfg (wpF cfg B x pa pl) (wvF cfg B x pa pl) C E (exPF cfg B x pa) (exVF cfg B x pa) = true) :
    FlatOK g.T (WPs g (dec B x) pa pl False) (Cov g (dec B x)) ∧ VertOK (WVs g (dec B x) pa pl False) ∧
      ∀ c, c < 7 → SafeOK g (dec B x) pa pl c := by
  have h18 := hc.T18
  have hR := hc.R12
  obtain ⟨h1, h2⟩ := safe_ok (fun c _ h => exV_zero h) h
  have flat : ∀ {P : Nat} {P' : Nat → Nat → Prop}, flatLit P C = false → (∀ c r, c < 7 → r < g.T → P' c r → Cs P c r) →
      FlatOK g.T P' (Cov g (dec B x)) := fun h hP => (flat_ok h).weaken hP fun c r _ h => (hCc c r h).2
  have cf : ∀ {P V : Nat}, canLit P V C = false → flatLit P C = false := fun h => by
    rw [canLit_eq] at h; rw [flatLit_eq]; exact canBitPar19_false_flatBitPar19 h
  refine ⟨flat (cf h1) fun c r hc' _ h => wp_ok hc hk hC hv hc' h, (can_ok (T := g.T) h1).2.weaken fun c r hc' h => wv_ok hc hk hC hv hc' h, ?_⟩
  intro c h7
  obtain ⟨P, V, h3, hP, hV⟩ := h2 c h7
  have hTc := hv.hT c h7
  refine ⟨fun ha => ?_, fun hib hpa => ?_, fun _ hf ho hpa => ?_⟩
  · have hna : (!(ansF cfg B x c)) = true := by
      rw [Bool.not_eq_true']
      cases hb : ansF cfg B x c
      · rfl
      · exact absurd ((ans_ok hc hC hv h7).mp hb) ha
    have e1 : exPF cfg B x pa c = Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) (colH9 x c)) := by unfold exPF; rw [ite_eq_left hna]
    have e2 : exVF cfg B x pa c = Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) (colH9 x c)) := by unfold exVF; rw [ite_eq_left hna]
    rw [e1] at hP; rw [e2] at hV
    refine ⟨flat (cf h3) fun c' r hc' _ h => hP c' r (h.imp (wp_ok hc hk hC hv hc') fun h => (cs_bit (by omega)).mpr h),
      (can_ok (T := g.T) h3).2.weaken fun c' r hc' h => hV c' r (h.imp (wv_ok hc hk hC hv hc') fun h => (cs_bit (by omega)).mpr h)⟩
  · have hibt : ibF cfg B x c = true := by rw [cfg_eq hc]; exact hv.ib c h7 hib.1 hib.2
    have hna : ¬ (!(ansF cfg B x c)) = true := by
      rw [Bool.not_eq_true', Bool.not_eq_false]; exact (ans_ok hc hC hv h7).mpr (Or.inr (Or.inr hib.2))
    have el : leaveTarget78 cfg.R (colH9 x c) = leaveT g.R (colH9 x c) := by
      unfold leaveTarget78 leaveT; rw [hc.R]
      by_cases h : colH9 x c = g.R + 1
      · rw [ite_eq_left h, ite_eq_left (beq_t.mpr h)]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (beq_t.mp h'))]
    have hcl : canLeave78 cfg.R (colH9 x c) (pa c) (ibF cfg B x c) = true := by
      unfold canLeave78
      rw [hibt, ite_eq_right (by decide)]
      dsimp only
      rw [el, Bool.or_eq_true, beq_t, ble_t]; exact hpa
    have e1 : exPF cfg B x pa c = Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) (leaveT g.R (colH9 x c))) := by
      unfold exPF; rw [ite_eq_right hna, ite_eq_left hcl, el]
    rw [e1] at hP
    have hlt : leaveT g.R (colH9 x c) < 19 := by unfold leaveT; split <;> omega
    exact flat (cf h3) fun c' r hc' _ h => hP c' r (h.imp (wp_ok hc hk hC hv hc') fun h => (cs_bit hlt).mpr h)
  · have hf : colF9 x c = 3 := hf
    have ho : colH9 x c % 2 = 1 := ho
    have hna : ¬ (!(ansF cfg B x c)) = true := by
      rw [Bool.not_eq_true', Bool.not_eq_false]; exact (ans_ok hc hC hv h7).mpr (Or.inl (by omega))
    have hcl : ¬ canLeave78 cfg.R (colH9 x c) (pa c) (ibF cfg B x c) = true := by
      have : ibF cfg B x c = false := by
        cases hb : ibF cfg B x c
        · rfl
        · have := (ib_ok hc hb).1; omega
      unfold canLeave78; rw [this]; simp
    have T1 : Nat.sub cfg.T 1 = g.T - 1 := by rw [hc.T]; rfl
    have hlive : live78 cfg.T (colH9 x c) (colF9 x c) = true := by
      unfold live78
      rw [hf, Bool.and_eq_true, ble_t, hc.T]
      exact ⟨rfl, by show colH9 x c + 1 ≤ g.T; omega⟩
    have e1 : exPF cfg B x pa c = Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) (g.T - 1)) := by
      unfold exPF
      rw [ite_eq_right hna, ite_eq_right hcl, ite_eq_left, T1]
      rw [hlive, hf, odd_t.mpr ho, hpa]; rfl
    rw [e1] at hP
    refine ⟨flat (cf h3) fun c' r hc' _ h => hP c' r (h.imp (wp_ok hc hk hC hv hc') fun h => (cs_bit (by omega)).mpr h),
      (can_ok (T := g.T) h3).2.weaken fun c' r hc' h => hV c' r (h.imp (wv_ok hc hk hC hv hc') fun h => ?_)⟩
    have h9 : colH9 x c = g.T - 1 := h.1
    have e2 : exVF cfg B x pa c = Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) (g.T - 1)) := by
      unfold exVF
      rw [ite_eq_right hna, ite_eq_left, T1]
      rw [hlive, hf, odd_t.mpr ho, hpa, T1, beq_t.mpr h9]; rfl
    rw [e2]; exact (cs_bit (by omega)).mpr h.2

end C4W7.Block
