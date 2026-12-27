import C4W7.Block.Br12i

/-!
# 接 `check13`（一）：没有重复块的模型盘 (`C4W7.Block.Br13a`)

`check13` 的状态每列 6 位（高 4 位、旗标 2 位），没有重复块。这里把它放进同一套理论：块起点取 `R = 18`（盘外），`k = 0`。
-/

namespace C4W7.Block

open C4W7 C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core
open C4W7.Check5Core (colH colF setColHF packState175 stateB stateHF isLive5 isSealed5 nextCellCol19 mirrorState175
  applySealMask boardMask19Fast mask42)

/-- `check13` 的模型参数。 -/
def g13 : BCfg := { T := 17, R := 18, CAP := 12, LOW := 14, known := false, free := false }

theorem g13_ok : g13.Ok := ⟨rfl, rfl, by decide, by decide, by decide, fun h => (by cases h), fun _ => ⟨rfl, by decide, Or.inr (by decide)⟩⟩

theorem g13_hok {H : Nat} (h2 : H % 2 = 0) (h : 14 ≤ H) : HOk g13 0 H :=
  ⟨h2, fun h => (by cases h), fun _ => (by show 14 + 2 * 0 ≤ H; omega), fun _ => rfl⟩

theorem g13_k {k H : Nat} (h : HOk g13 k H) : k = 0 ∧ 14 ≤ H := by
  have h1 := h.nb (by decide)
  have h2 : 14 + 2 * k ≤ H := h.un rfl
  exact ⟨h1, by omega⟩

/-! ## 解码 -/

theorem testBit_colH (x c i : Nat) : (colH x c).testBit i = (decide (i < 4) && x.testBit (6 * c + i)) := by
  unfold colH
  rw [testBit_land, testBit_shiftRight, testBit_15, Bool.and_comm]
  rfl

theorem testBit_colF (x c i : Nat) : (colF x c).testBit i = (decide (i < 2) && x.testBit (6 * c + 4 + i)) := by
  unfold colF
  rw [testBit_land, testBit_shiftRight, testBit_3, Bool.and_comm]
  rfl

theorem colH_lt (x c : Nat) : colH x c < 16 := by
  have h : Nat.land (Nat.shiftRight x (Nat.mul 6 c)) 15 ≤ 15 := Nat.and_le_right
  unfold colH; omega

theorem colF_lt (x c : Nat) : colF x c < 4 := by
  have h : Nat.land (Nat.shiftRight x (Nat.add (Nat.mul 6 c) 4)) 3 ≤ 3 := Nat.and_le_right
  unfold colF; omega

theorem testBit_set6 {x c h f i : Nat} (hh : h < 16) (hf : f < 4) :
    (setColHF x c h f).testBit i =
      if 6 * c ≤ i ∧ i < 6 * c + 6 then (if i - 6 * c < 4 then h.testBit (i - 6 * c) else f.testBit (i - 6 * c - 4)) else x.testBit i := by
  unfold setColHF
  rw [testBit_lor, testBit_land_xor_land, testBit_shiftLeft, testBit_shiftLeft, testBit_63, testBit_lor, testBit_shiftLeft]
  have hmul : Nat.mul 6 c = 6 * c := rfl
  rw [hmul]
  by_cases hin : 6 * c ≤ i ∧ i < 6 * c + 6
  · rw [ite_eq_left hin, decide_eq_true hin.1, decide_eq_true (by omega : i - 6 * c < 6)]
    by_cases h4 : i - 6 * c < 4
    · rw [ite_eq_left h4, decide_eq_false (by omega : ¬ 4 ≤ i - 6 * c)]; simp
    · rw [ite_eq_right h4, tb_ge (n := 4) hh (by omega), decide_eq_true (by omega : 4 ≤ i - 6 * c)]; simp
  · rw [ite_eq_right hin]
    by_cases h1 : 6 * c ≤ i
    · rw [decide_eq_true h1, decide_eq_false (by omega : ¬ i - 6 * c < 6), tb_ge (n := 4) hh (by omega), tb_ge (n := 2) hf (by omega)]; simp
    · rw [decide_eq_false h1]; simp

theorem colH_set {x c d h f : Nat} (hh : h < 16) (hf : f < 4) : colH (setColHF x c h f) d = if d = c then h else colH x d := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_colH, testBit_set6 hh hf]
  by_cases hi : i < 4
  · rw [decide_eq_true hi]
    by_cases hd : d = c
    · subst hd
      rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left rfl, show 6 * d + i - 6 * d = i by omega]; rfl
    · rw [ite_eq_right (by omega), ite_eq_right hd, testBit_colH, decide_eq_true hi]
  · rw [decide_eq_false hi, Bool.false_and]
    symm
    split
    · exact tb_ge (n := 4) hh (by omega)
    · rw [testBit_colH, decide_eq_false hi]; rfl

theorem colF_set {x c d h f : Nat} (hh : h < 16) (hf : f < 4) : colF (setColHF x c h f) d = if d = c then f else colF x d := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_colF, testBit_set6 hh hf]
  by_cases hi : i < 2
  · rw [decide_eq_true hi]
    by_cases hd : d = c
    · subst hd
      rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left rfl, show 6 * d + 4 + i - 6 * d - 4 = i by omega]; rfl
    · rw [ite_eq_right (by omega), ite_eq_right hd, testBit_colF, decide_eq_true hi]
  · rw [decide_eq_false hi, Bool.false_and]
    symm
    split
    · exact tb_ge (n := 2) hf (by omega)
    · rw [testBit_colF, decide_eq_false hi]; rfl

/-- `check13` 状态的解码：没有混合列。 -/
def dec13 (B x : Nat) : ASt where
  B c r := if r < 19 ∧ B.testBit (19 * c + r) = true then 1 else 0
  h := colH x
  f := colF x
  m _ := 0

theorem dec13_B {B x c r : Nat} : (dec13 B x).B c r = 1 ↔ Cs B c r := @dec_B B x c r

/-! ## 黑的致胜格 -/

variable {B x : Nat} {pa : Nat → Nat}

theorem bl13 {c r : Nat} (h : Cs B c r) : BLc g13 ((dec13 B x).B c) 0 r :=
  Or.inl ⟨dec13_B.mpr h, by have := h.1; show r ≤ 18 + 3; omega⟩

theorem low13 (hB : Bd B) {c r : Nat} (h7 : c < 7) (hr : r < 18)
    (h : realFourLit (Nat.lor B (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) r))) = true) : LowW g13 (dec13 B x) c r := by
  refine (four_true (bd_lor hB (bd_bit h7 hr)) h).mono fun c' r' _ h' => ?_
  rcases cs_lor.mp h' with h' | h'
  · exact Or.inl (bl13 h')
  · exact Or.inr ((cs_bit (by omega)).mp h')

theorem now13 (hB : Bd B) {c r : Nat} (h7 : c < 7) (hr : r < 18)
    (h : realFourLit (Nat.lor B (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) r))) = true) : NowW g13 (dec13 B x) c r :=
  Or.inl ⟨by show r ≤ 18; omega, low13 hB h7 hr h⟩

theorem live5_t {f : Nat} : isLive5 f = true ↔ f = 0 ∨ f = 3 := by
  unfold isLive5; rw [Bool.or_eq_true, beq_t, beq_t]

theorem poi13 (hB : Bd B) {c py : Nat} (h7 : c < 7) (h : poisonValid13 B c (colH x c) (colF x c) py = true) :
    PoiOK g13 (dec13 B x) c py py := by
  unfold poisonValid13 at h
  by_cases h0 : py = 0
  · rw [h0]; exact ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩
  · rw [ite_eq_right (fun h => h0 (beq_t.mp h))] at h
    simp only [Bool.and_eq_true, live5_t, ble_t, Bool.not_eq_true', beq_f] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have h2 : colH x c + 1 ≤ py := h2
    have h3 : py + 1 ≤ 14 := h3
    rw [land_one_eq_mod, land_one_eq_mod] at h4
    have hw : LowW g13 (dec13 B x) c py := low13 hB h7 (by omega) h5
    have nm : ∀ q, ¬ ((dec13 B x).m c ≠ 0 ∧ g13.R ≤ q ∧ q < g13.R + 4) := fun q h => h.1 rfl
    exact ⟨fun _ => ⟨h2, h4, by show py < 14; omega, h1, nm _, Or.inl ⟨by show py ≤ 18 + 3; omega, hw⟩⟩,
      fun _ => ⟨h0, h2, h4, nm _, fun _ => ⟨by show py ≤ 18 + 3; omega, Or.inl hw⟩⟩⟩

/-! ## 函数式写法 -/

def W13 (B x : Nat) : Nat := Nat.xor (occF (colH x)) B
def ans13 (x c : Nat) : Bool := isSealed5 12 (colH x c) (colF x c)
def ow13 (x : Nat) (pa : Nat → Nat) (c : Nat) : Nat := ownCol13 c (colH x c) (colF x c) (pa c)
def nx13 (x c : Nat) : Nat := nextCellCol19 17 c (colH x c)
def cov13 (B x : Nat) : Nat :=
  Nat.lor (Nat.land (Nat.shiftLeft B 1) (boardMask19Fast 17)) (or7 fun c => Nat.shiftLeft (rangeMask (Nat.add (colH x c) 1) 17) (Nat.mul 19 c))
def ex13 (x c : Nat) : Nat := if !(ans13 x c) then Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) (colH x c)) else 0

def valid13 (B x : Nat) : Bool :=
  Nat.beq (Nat.land B (occF (colH x))) B && colValid13 (colH x 0) (colF x 0) && colValid13 (colH x 1) (colF x 1) &&
    colValid13 (colH x 2) (colF x 2) && colValid13 (colH x 3) (colF x 3) && colValid13 (colH x 4) (colF x 4) &&
    colValid13 (colH x 5) (colF x 5) && colValid13 (colH x 6) (colF x 6)

structure Val13 (B x : Nat) : Prop where
  hT : ∀ c, c < 7 → colH x c ≤ 13
  bd : Bd B
  occ : ∀ c r, Cs B c r → r < colH x c
  f1 : ∀ c, c < 7 → colF x c = 1 → 12 ≤ colH x c

theorem valid_ok13 (h : valid13 B x = true) : Val13 B x := by
  unfold valid13 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, a0⟩, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ := h
  have key : ∀ {h f : Nat}, colValid13 h f = true → h ≤ 13 := by
    intro h f h'
    unfold colValid13 at h'
    split at h'
    · rw [Bool.or_eq_true, beq_t, beq_t] at h'; omega
    · rw [Bool.and_eq_true, ble_t] at h'; exact h'.1
  have key1 : ∀ {h f : Nat}, colValid13 h f = true → f = 1 → 12 ≤ h := by
    intro h f h' h1
    unfold colValid13 at h'
    rw [ite_eq_left (beq_t.mpr h1), Bool.or_eq_true, beq_t, beq_t] at h'; omega
  have hcv : ∀ c, c < 7 → colValid13 (colH x c) (colF x c) = true := by
    intro c hc
    match c, hc with
    | 0, _ => exact a0
    | 1, _ => exact a1
    | 2, _ => exact a2
    | 3, _ => exact a3
    | 4, _ => exact a4
    | 5, _ => exact a5
    | 6, _ => exact a6
    | _ + 7, h => omega
  have hh := fun c hc => key (hcv c hc)
  have hh18 : ∀ c, c < 7 → colH x c ≤ 18 := fun c h => by have := hh c h; omega
  have h1 := nat_land_self_iff.mp (beq_t.mp h1)
  exact ⟨hh, fun p hp => bd_occ hh18 p (h1 p hp), fun c r h => ((cs_occ hh18).mp ⟨h.1, h1 _ h.2⟩).2, fun c hc => key1 (hcv c hc)⟩

theorem nInB {h : Nat} (hh : h ≤ 18) : ¬ InB g13.R h ∨ h = 18 := by
  by_cases h18 : h = 18
  · exact Or.inr h18
  · left; intro h; unfold InB at h; have e : g13.R = 18 := rfl; rw [e] at h; omega

theorem nib13 {h : Nat} (hh : h ≤ 13) : ¬ InB g13.R h := by
  intro h; unfold InB at h; have e : g13.R = 18 := rfl; rw [e] at h; omega

theorem ans_ok13 (hv : Val13 B x) {c : Nat} (h7 : c < 7) : ans13 x c = true ↔ Ans g13 (colH x c) (colF x c) := by
  unfold ans13 isSealed5
  rw [Bool.or_eq_true, Bool.not_eq_true', beq_f, ble_t]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h (nib13 (hv.hT c h7))

theorem cs_w13 (hv : Val13 B x) {c r : Nat} (h7 : c < 7) (h : r < colH x c ∧ ¬ Cs B c r) : Cs (W13 B x) c r := by
  have hh18 : ∀ c, c < 7 → colH x c ≤ 18 := fun c h => by have := hv.hT c h; omega
  exact cs_xor.mpr (Or.inl ⟨(cs_occ hh18).mpr ⟨h7, h.1⟩, h.2⟩)

theorem cs_wx13 (hv : Val13 B x) {c r : Nat} (h7 : c < 7) (h : WX ((dec13 B x).B c) (colH x c) r) : Cs (W13 B x) c r :=
  cs_w13 hv h7 ⟨h.1, fun h' => h.2 (dec13_B.mpr h')⟩

theorem cs_ww13 (hv : Val13 B x) {c r : Nat} (h7 : c < 7) (h : WW g13 ((dec13 B x).B c) (colH x c) 0 r) : Cs (W13 B x) c r :=
  cs_wx13 hv h7 ⟨h.1, h.2.1⟩

theorem bm17 : boardMask19Fast 17 = rowsMask19 0 17 := by decide

theorem cs_cov13 (hv : Val13 B x) {c r : Nat} (h : Cs (cov13 B x) c r) : c < 7 ∧ Cov g13 (dec13 B x) c r := by
  unfold cov13 at h
  rw [bm17] at h
  rcases cs_lor.mp h with h | h
  · obtain ⟨⟨hr, h1⟩, h2⟩ := cs_land.mp h
    have h2 := (cs_rows (by omega)).mp h2
    refine ⟨h2.1, Or.inr (Or.inl ?_)⟩
    rw [testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff] at h1
    by_cases h0 : 1 ≤ r
    · refine ⟨h0, dec13_B.mpr ⟨by omega, ?_⟩⟩
      rw [show 19 * c + (r - 1) = 19 * c + r - 1 by omega]; exact h1.2
    · exfalso
      have := hv.bd _ h1.2
      omega
  · have := (@cs_or7_col (fun c => rangeMask (Nat.add (colH x c) 1) 17) (fun i _ => low_range (by omega)) c r).mp h
    rw [testBit_rangeMask, decide_eq_true_iff] at this
    have h2 : colH x c + 1 ≤ r := this.2.1
    exact ⟨this.1, Or.inl h2⟩

/-- `ownCol13` 的一列掩码。 -/
theorem cs_own13 {fin : Prop} {c h f py r : Nat} (hf1 : f = 1 → 12 ≤ h) (h' : OwnC g13 h f 0 py py fin r) : Cs (ownCol13 c h f py) c r := by
  obtain ⟨h1, h2, h3⟩ := h'
  have h1 : r < 17 := h1
  unfold ownCol13
  dsimp only
  have e1 : Check5Core.rangeMask = rangeMask := rfl
  have e2 : Check5Core.oddColMask = oddColMask := rfl
  have e3 : Check5Core.evenColMask = evenColMask := rfl
  rw [e1, e2, e3]
  by_cases f2 : f = 2
  · rw [ite_eq_left (beq_t.mpr f2)]
    refine (cs_col (low_range (by omega))).mpr ⟨rfl, ?_⟩
    rw [testBit_rangeMask, decide_eq_true_iff]; exact ⟨h2, h1⟩
  · rw [ite_eq_right (fun h => f2 (beq_t.mp h))]
    by_cases f1 : f = 1
    · rw [ite_eq_left (beq_t.mpr f1)]
      have hr : r = 13 ∨ r = 15 := by
        have := hf1 f1
        rcases h3 with h | h | h <;> omega
      refine (cs_col fun i hi => ?_).mpr ⟨rfl, ?_⟩
      · refine Classical.byContradiction fun h => ?_
        rw [tb_ge (n := 16) (by decide) (by omega)] at hi; cases hi
      · rcases hr with rfl | rfl <;> decide
    · rw [ite_eq_right (fun h => f1 (beq_t.mp h))]
      have hf : (f = 0 ∨ f = 3) ∧ _ := h3.resolve_left (fun h => f1 h.1) |>.resolve_left (fun h => f2 h.1)
      obtain ⟨hf, h3⟩ := hf
      have h3 := (h3.resolve_right (fun h => h.1 rfl))
      have hlim : r < (if Nat.beq py 0 then 17 else minNat 17 py) := by
        by_cases h0 : py = 0
        · rw [ite_eq_left (beq_t.mpr h0)]; exact h1
        · rw [ite_eq_right (fun h => h0 (beq_t.mp h)), min_eq]
          have : r < py := by
            have e : anyV py = py := by unfold anyV; rw [ite_eq_right h0]
            have eR : g13.R = 18 := rfl
            rcases h3.2.1 with a | a
            · unfold lowV at a; rw [e, eR] at a
              split at a
              · omega
              · omega
            · rw [e] at a; exact a.2.2
          omega
      refine (cs_col (low_land' (low_range ?_))).mpr ⟨rfl, ?_⟩
      · split
        · omega
        · rw [min_eq]; omega
      · rw [testBit_land, testBit_rangeMask, decide_eq_true (⟨h2, hlim⟩ : h ≤ r ∧ r < _), Bool.and_true]
        have hp := h3.1
        cases ho : isOddN h
        · have := odd_f.mp ho
          simp only [Bool.false_eq_true, ite_false]
          rw [testBit_evenColMask, decide_eq_true_iff]; omega
        · have := odd_t.mp ho
          simp only [ite_true]
          rw [testBit_oddColMask, decide_eq_true_iff]; omega

theorem cs_ow13 (hv : Val13 B x) {fin : Prop} {c r : Nat} (h7 : c < 7)
    (ho : OwnC g13 (colH x c) (colF x c) 0 (pa c) (pa c) fin r) : Cs (ow13 x pa c) c r := cs_own13 (hv.f1 c h7) ho

theorem cs_nx13 {c : Nat} (hT : colH x c < 17) : Cs (nx13 x c) c (colH x c) := by
  unfold nx13 nextCellCol19
  rw [ite_eq_right (fun h => by have := ble_t.mp h; omega)]
  exact (cs_bit (by omega)).mpr ⟨rfl, rfl⟩

def wp13 (B x : Nat) (pa : Nat → Nat) : Nat := Nat.lor (W13 B x) (or7 fun c => if ans13 x c then ow13 x pa c else 0)
def wv13 (B x : Nat) (pa : Nat → Nat) : Nat :=
  Nat.lor (W13 B x) (or7 fun c => if ans13 x c then Nat.land (if ans13 x c then ow13 x pa c else 0) (nx13 x c) else 0)

theorem wp_ok13 (hv : Val13 B x) {c r : Nat} (h7 : c < 7) (h : WPs g13 (dec13 B x) pa pa False c r) : Cs (wp13 B x pa) c r := by
  unfold wp13
  rcases h with h | ⟨h1, h2⟩
  · exact cs_lor.mpr (Or.inl (cs_wx13 hv h7 h))
  · refine cs_lor.mpr (Or.inr (cs_or7.mpr ⟨c, h7, ?_⟩))
    rw [ite_eq_left ((ans_ok13 hv h7).mpr (h1.resolve_left id))]
    exact cs_ow13 hv h7 h2

theorem wv_ok13 (hv : Val13 B x) {c r : Nat} (h7 : c < 7) (h : WVs g13 (dec13 B x) pa pa False c r) : Cs (wv13 B x pa) c r := by
  unfold wv13
  rcases h with h | ⟨h1, h2, _, h4⟩
  · exact cs_lor.mpr (Or.inl (cs_ww13 hv h7 h))
  · refine cs_lor.mpr (Or.inr (cs_or7.mpr ⟨c, h7, ?_⟩))
    have ha := (ans_ok13 hv h7).mpr (h1.resolve_left id)
    rw [ite_eq_left ha, ite_eq_left ha]
    refine cs_land.mpr ⟨cs_ow13 hv h7 h4, ?_⟩
    have h2 : r = colH x c := h2
    rw [h2]; exact cs_nx13 (by have := hv.hT c h7; omega)

def safe13 (WP WV C x : Nat) : Bool :=
  if !(canLit (Nat.lor WP (or7 (ex13 x))) (Nat.lor WV (or7 (ex13 x))) C) then true
  else if canLit WP WV C then false
  else and7 fun c => if ans13 x c then true else
    !(canLit (Nat.lor WP (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) (colH x c)))) (Nat.lor WV (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) (colH x c)))) C)

theorem canLit_mono {P V P' V' C : Nat} (h : canLit P' V' C = false) (hP : ∀ i, P.testBit i = true → P'.testBit i = true)
    (hV : ∀ i, V.testBit i = true → V'.testBit i = true) : canLit P V C = false := by
  rw [canLit_eq] at h ⊢; exact canBitPar19_mono hP hV h

/-- 白的动作安全。 -/
theorem safeOK_of13 (hv : Val13 B x) (h : safe13 (wp13 B x pa) (wv13 B x pa) (cov13 B x) x = true) :
    FlatOK g13.T (WPs g13 (dec13 B x) pa pa False) (Cov g13 (dec13 B x)) ∧ VertOK (WVs g13 (dec13 B x) pa pa False) ∧
      ∀ c, c < 7 → SafeOK g13 (dec13 B x) pa pa c := by
  have flat : ∀ {P : Nat} {P' : Nat → Nat → Prop}, flatLit P (cov13 B x) = false → (∀ c r, c < 7 → P' c r → Cs P c r) →
      FlatOK g13.T P' (Cov g13 (dec13 B x)) := fun h hP => (flat_ok h).weaken (fun c r h7 _ => hP c r h7) fun c r _ h => (cs_cov13 hv h).2
  have cf : ∀ {P V : Nat}, canLit P V (cov13 B x) = false → flatLit P (cov13 B x) = false := fun h => by
    rw [canLit_eq] at h; rw [flatLit_eq]; exact canBitPar19_false_flatBitPar19 h
  have lorL : ∀ {a b i : Nat}, a.testBit i = true → (Nat.lor a b).testBit i = true := fun h => by rw [testBit_lor, h]; rfl
  have lorR : ∀ {a b i : Nat}, b.testBit i = true → (Nat.lor a b).testBit i = true := fun h => by rw [testBit_lor, h, Bool.or_true]
  have key : canLit (wp13 B x pa) (wv13 B x pa) (cov13 B x) = false ∧ ∀ c, c < 7 → ans13 x c = false →
      canLit (Nat.lor (wp13 B x pa) (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) (colH x c))))
        (Nat.lor (wv13 B x pa) (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) (colH x c)))) (cov13 B x) = false := by
    unfold safe13 at h
    split at h
    · rename_i h1
      rw [Bool.not_eq_true'] at h1
      refine ⟨canLit_mono h1 (fun _ => lorL) (fun _ => lorL), fun c h7 ha => canLit_mono h1 ?_ ?_⟩
      all_goals
        intro i hi
        rw [testBit_lor, Bool.or_eq_true] at hi
        refine hi.elim lorL fun hi => lorR (or7_testBit.mpr ⟨c, h7, ?_⟩)
        unfold ex13; rw [ha]; exact hi
    · split at h
      · cases h
      · rename_i h2
        refine ⟨by simpa using h2, fun c h7 ha => ?_⟩
        have := and7_iff.mp h c h7
        rw [ite_eq_right (by rw [ha]; decide), Bool.not_eq_true'] at this
        exact this
  refine ⟨flat (cf key.1) fun c r hc' h => wp_ok13 hv hc' h, (can_ok (T := 17) key.1).2.weaken fun c r hc' h => wv_ok13 hv hc' h, ?_⟩
  intro c h7
  have hTc := hv.hT c h7
  refine ⟨fun ha => ?_, fun hib _ => absurd hib.2 (nib13 hTc), fun hk => by cases hk⟩
  have hna : ans13 x c = false := by
    cases hb : ans13 x c
    · rfl
    · exact absurd ((ans_ok13 hv h7).mp hb) ha
  have h3 := key.2 c h7 hna
  exact ⟨flat (cf h3) fun c' r hc' h => cs_lor.mpr (h.imp (wp_ok13 hv hc') fun h => (cs_bit (by omega)).mpr h),
    (can_ok (T := 17) h3).2.weaken fun c' r hc' h => cs_lor.mpr (h.imp (wv_ok13 hv hc') fun h => (cs_bit (by omega)).mpr h)⟩

end C4W7.Block
