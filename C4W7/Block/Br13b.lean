import C4W7.Block.Br13a

/-!
# 接 `check13`（二）：计划叶子 (`C4W7.Block.Br13b`)
-/

namespace C4W7.Block

open C4W7 C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core
open C4W7.Check5Core (colH colF setColHF packState175 stateB stateHF isLive5 isSealed5 nextCellCol19 mirrorState175
  applySealMask boardMask19Fast mask42)

variable {B x : Nat} {pa : Nat → Nat} {c78 : C78Cfg} {s : ASt} {mm y : Nat}

theorem safeP13 {P V C : Nat} {Pp Vp Ep : Nat → Nat → Prop} (hX : ¬ XX g13 mm y) (hf : FlatOK 17 (Cs P) (Cs C)) (hv : VertOK (Cs V))
    (hC : ∀ c r, Cs C c r → C2 g13 s mm y c r) (hP : ∀ c r, c < 7 → Pp c r → Cs P c r) (hV : ∀ c r, c < 7 → Vp c r → Cs V c r) :
    SafeP g13 s mm y Pp Vp Ep :=
  ⟨hf.weaken (fun c r h _ => hP c r h) fun c r _ => hC c r, hv.weaken hV, fun h => absurd h hX⟩

theorem tempo_ok13 (hX : ¬ XX g13 mm y) {U0 U1 U2 U3 U4 U5 U6 C Rw : Nat} (hC : ∀ c r, Cs C c r → C2 g13 s mm y c r)
    (hU : ∀ f c r, f < 7 → UC g13 s mm y f c r → Cs (tempoGetU U0 U1 U2 U3 U4 U5 U6 f) c r) :
    ∀ (n both bo P V E : Nat) (bp op : Nat → Prop) (Pp Vp Ep : Nat → Nat → Prop),
      tempoCheck12 c78 U0 U1 U2 U3 U4 U5 U6 C Rw n both bo P V E = true →
      (∀ c, c < 7 → (bp c ↔ both.testBit c = true)) → (∀ c, c < 7 → (op c ↔ bo.testBit c = true)) →
      (∀ c, c < 7 → both.testBit c = true → ¬ bo.testBit c = true) →
      (∀ c r, c < 7 → Pp c r → Cs P c r) → (∀ c r, c < 7 → Vp c r → Cs V c r) → TempoOK g13 s mm y n bp op Pp Vp Ep := by
  have noTop : ∀ {w c r}, ¬ TopC g13 mm w c r := fun h => by have := h.2.2.1; cases this
  intro n
  induction n with
  | zero =>
    intro both bo P V E bp op Pp Vp Ep h hb _ _ _ _ c hc' hbc
    unfold tempoCheck12 at h
    have := (hb c hc').mp hbc
    rw [beq_t.mp h, Nat.zero_testBit] at this; cases this
  | succ n ih =>
    intro both bo P V E bp op Pp Vp Ep h hb ho hdis hP hV w hw hbw
    have hbw := (hb w hw).mp hbw
    unfold tempoCheck12 at h
    split at h
    · rename_i h0; rw [beq_t.mp h0, Nat.zero_testBit] at hbw; cases hbw
    · obtain ⟨c1, _, h2⟩ := tempoW12 h w hw hbw
      have hP1 : ∀ c r, c < 7 → (Pp c r ∨ TopC g13 mm w c r) → Cs P c r :=
        fun c r h7 h => h.elim (hP c r h7) fun h => absurd h noTop
      have hV1 : ∀ c r, c < 7 → (Vp c r ∨ TopV g13 s mm w c r) → Cs V c r :=
        fun c r h7 h => h.elim (hV c r h7) fun h => absurd h.1 noTop
      refine ⟨safeP13 hX (can_ok c1).1 (can_ok (T := 17) c1).2 hC hP1 hV1, ?_⟩
      obtain ⟨f, hf, h3, h4, _, h6⟩ := tempoF h2
      have h3' : (both.testBit f = true ∧ f ≠ w) ∨ bo.testBit f = true := h3.imp (sub_bit hbw).mp id
      have hfw : f ≠ w := by
        rcases h3' with h | h
        · exact h.2
        · rintro rfl; exact hdis f hw hbw h
      have hP2 : ∀ c r, c < 7 → ((Pp c r ∨ TopC g13 mm w c r) ∨ UC g13 s mm y f c r) →
          Cs (Nat.lor P (tempoGetU U0 U1 U2 U3 U4 U5 U6 f)) c r :=
        fun c r h7 h => cs_lor.mpr (h.imp (hP1 c r h7) (hU f c r hf))
      refine ⟨f, hf, hfw, h3'.imp (fun h => (hb f hf).mpr h.1) (ho f hf).mpr,
        safeP13 hX (flat_ok h4) (can_ok (T := 17) c1).2 hC hP2 hV1, ?_⟩
      refine ih _ _ _ _ _ _ _ _ _ _ h6 ?_ ?_ ?_ hP2 hV1
      · intro c h7
        rw [sub_land_bit, sub_bit hbw, hb c h7]
        exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
      · intro c h7
        rw [sub_land_bit, ho c h7]
      · intro c h7 h h'
        rw [sub_land_bit, sub_bit hbw] at h
        rw [sub_land_bit] at h'
        exact hdis c h7 h.1.1 h'.1

/-! ## `checkPlan13` 的函数式写法 -/

def odd13 (x c : Nat) : Nat := if isLive5 (colF x c) && isOddN (colH x c) then Nat.shiftLeft 1 c else 0
def frz13 (x : Nat) (pa : Nat → Nat) (c : Nat) : Nat :=
  if isLive5 (colF x c) && isOddN (colH x c) && !(Nat.beq (pa c) 0) then Nat.shiftLeft 1 c else 0
def ul13 (x c : Nat) : Nat := Nat.shiftLeft (rangeMask (colH x c) 17) (Nat.mul 19 c)
def mine13 (x m y : Nat) : Nat :=
  Nat.shiftLeft (Nat.lor (Nat.land evenColMask (rangeMask (colH x m) (Nat.sub y 1))) (Nat.shiftLeft 1 (Nat.sub y 1))) (Nat.mul 19 m)
def up13 (x m y c : Nat) : Nat := if Nat.beq m c then Nat.shiftLeft (rangeMask (colH x m) y) (Nat.mul 19 m) else ul13 x c
def q13 (W mine m : Nat) (ow : Nat → Nat) : Nat := Nat.lor (Nat.lor W mine) (or7 fun c => if Nat.beq c m then 0 else ow c)

def planF13 (B W x C : Nat) (pa : Nat → Nat) (bits : Nat) : Bool :=
  let mode := Nat.land bits 1
  let m := Nat.land (Nat.shiftRight bits 1) 7
  let y := Nat.land (Nat.shiftRight bits 4) 15
  if Nat.ble 7 m then false
  else
    let ow := ow13 x pa
    let nx := nx13 x
    let odd := add7 (odd13 x)
    let frz := add7 (frz13 x pa)
    let bothBase := Nat.sub odd frz
    if Nat.beq mode 0 then
      let bitM := Nat.shiftLeft 1 m
      if Nat.beq (Nat.land frz bitM) 0 then false
      else
        let P := Nat.lor W (or7 ow)
        let V := Nat.lor W (or7 fun c => Nat.land (ow c) (nx c))
        !(canLit P V C) &&
          tempoCheck12 cfg13A (ul13 x 0) (ul13 x 1) (ul13 x 2) (ul13 x 3) (ul13 x 4) (ul13 x 5) (ul13 x 6) C 0 4 bothBase (Nat.sub frz bitM) P V 0
    else
      let hm := colH x m
      if !(Nat.beq (colF x m) 0) || Nat.ble 12 hm || isOddN hm || Nat.ble y (Nat.add hm 1) || Nat.ble 14 y || isOddN y ||
         !(realFourLit (Nat.lor B (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 m) y)))) then false
      else
        let Q := q13 W (mine13 x m y) m ow
        let VV := vvF W (mine13 x m y) m hm ow nx
        let C2 := Nat.sub C (Nat.land C (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 m) (Nat.sub y 1))))
        if canLit Q VV C2 then false
        else
          tempoCheck12 cfg13A (up13 x m y 0) (up13 x m y 1) (up13 x m y 2) (up13 x m y 3) (up13 x m y 4) (up13 x m y 5) (up13 x m y 6) C2 0 4
            (Nat.lor bothBase (Nat.shiftLeft 1 m)) frz Q VV 0

theorem plan_eq13 (B W x C : Nat) (pa : Nat → Nat) (bits : Nat) :
    checkPlan13 B W x C (colH x 0) (colH x 1) (colH x 2) (colH x 3) (colH x 4) (colH x 5) (colH x 6)
      (colF x 0) (colF x 1) (colF x 2) (colF x 3) (colF x 4) (colF x 5) (colF x 6) (pa 0) (pa 1) (pa 2) (pa 3) (pa 4) (pa 5) (pa 6)
      (ow13 x pa 0) (ow13 x pa 1) (ow13 x pa 2) (ow13 x pa 3) (ow13 x pa 4) (ow13 x pa 5) (ow13 x pa 6) bits = planF13 B W x C pa bits := rfl

theorem live13 {T h f : Nat} (h1 : h < T) : live78 T h f = isLive5 f := by
  unfold live78 isLive5
  rw [ble_t.mpr (by show h + 1 ≤ T; omega), Bool.and_true]

theorem odd_eq13 (hv : Val13 B x) : add7 (odd13 x) = add7 (oddF 17 (colH x) (colF x)) := by
  have key : ∀ c, c < 7 → odd13 x c = oddF 17 (colH x) (colF x) c := by
    intro c hc
    unfold odd13 oddF
    rw [live13 (by have := hv.hT c hc; omega)]
  unfold add7
  rw [key 0 (by omega), key 1 (by omega), key 2 (by omega), key 3 (by omega), key 4 (by omega), key 5 (by omega), key 6 (by omega)]

theorem frz_eq13 (hv : Val13 B x) : add7 (frz13 x pa) = add7 (frzF 17 (colH x) (colF x) pa) := by
  have key : ∀ c, c < 7 → frz13 x pa c = frzF 17 (colH x) (colF x) pa c := by
    intro c hc
    unfold frz13 frzF
    rw [live13 (by have := hv.hT c hc; omega)]
  unfold add7
  rw [key 0 (by omega), key 1 (by omega), key 2 (by omega), key 3 (by omega), key 4 (by omega), key 5 (by omega), key 6 (by omega)]

theorem cs_ul13 {c r : Nat} (h : UUc g13 (colH x c) r) : Cs (ul13 x c) c r := by
  unfold ul13
  refine (cs_col (low_range (by omega))).mpr ⟨rfl, ?_⟩
  rw [testBit_rangeMask, decide_eq_true_iff]
  exact ⟨h.2.1, h.1⟩

/-- **计划检查通过 ⇒ `PlanD`。** -/
theorem planF_ok13 (hv : Val13 B x) {bits : Nat} (h : planF13 B (W13 B x) x (cov13 B x) pa bits = true) :
    ∃ mm y both bo E n, PlanD g13 (dec13 B x) pa pa mm y both bo E n := by
  have hh : ∀ c, c < 7 → colH x c < 17 := fun c hc => by have := hv.hT c hc; omega
  have hCc := fun c r => cs_cov13 hv (c := c) (r := r)
  unfold planF13 at h
  dsimp only at h
  rw [odd_eq13 hv, frz_eq13 hv] at h
  generalize Nat.land (Nat.shiftRight bits 1) 7 = m at h
  generalize Nat.land (Nat.shiftRight bits 4) 15 = y at h
  split at h
  · cases h
  rename_i hm7
  have hm7 : m < 7 := Nat.lt_of_not_le fun h => hm7 (ble_t.mpr h)
  have eT : ∀ c, c < 7 → TbC g13 ((dec13 B x).B c) → False := fun c _ h => by cases h.1
  have eF : ∀ c, c < 7 → (dec13 B x).f c = 2 → (dec13 B x).h c = g13.R + 1 → (dec13 B x).B c g13.R = 1 → False :=
    fun c h7 _ h2 _ => by have := hh c h7; have h2 : colH x c = 18 + 1 := h2; omega
  split at h
  · -- 模式一
    split at h
    · cases h
    · rename_i hbm
      have hbm : (add7 (frzF 17 (colH x) (colF x) pa)).testBit m = true := by
        rw [← land_bit]
        cases hz : Nat.beq (Nat.land (add7 (frzF 17 (colH x) (colF x) pa)) (Nat.shiftLeft 1 m)) 0
        · rfl
        · exact absurd hz hbm
      rw [Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨c1, h2⟩ := h
      have hX : ¬ XX g13 7 0 := fun h => absurd h.1 (by omega)
      have hCc' : ∀ c r, Cs (cov13 B x) c r → C2 g13 (dec13 B x) 7 0 c r := fun c r h => ⟨(hCc c r h).2, fun h' => by have := (hCc c r h).1; omega⟩
      have hP : ∀ c r, c < 7 → P0s g13 (dec13 B x) pa pa 7 0 c r → Cs (Nat.lor (W13 B x) (or7 (ow13 x pa))) c r := by
        rintro c r h7 (h | ⟨_, h⟩ | ⟨h, _⟩)
        · exact cs_lor.mpr (Or.inl (cs_wx13 hv h7 h))
        · exact cs_lor.mpr (Or.inr (cs_or7.mpr ⟨c, h7, cs_ow13 hv h7 h⟩))
        · omega
      have hV : ∀ c r, c < 7 → V0s g13 (dec13 B x) pa pa 7 0 c r →
          Cs (Nat.lor (W13 B x) (or7 fun c => Nat.land (ow13 x pa c) (nx13 x c))) c r := by
        rintro c r h7 (h | ⟨_, h1, _, h3⟩ | ⟨h, _⟩)
        · exact cs_lor.mpr (Or.inl (cs_ww13 hv h7 h))
        · refine cs_lor.mpr (Or.inr (cs_or7.mpr ⟨c, h7, cs_land.mpr ⟨cs_ow13 hv h7 h3, ?_⟩⟩))
          have h1 : r = colH x c := h1
          rw [h1]; exact cs_nx13 (hh c h7)
        · omega
      refine ⟨7, 0, _, _, fun _ _ => False, 4, ⟨fun h => absurd h (by omega), fun c r h => h.elim, ?_, fun h => absurd h (by omega), ?_, ?_, eT, eF,
        safeP13 hX (can_ok c1).1 (can_ok (T := 17) c1).2 hCc' hP hV,
        tempo_ok13 (s := dec13 B x) hX hCc' ?_ 4 _ _ _ _ _
          (fun c => (Nat.sub (add7 (oddF 17 (colH x) (colF x))) (add7 (frzF 17 (colH x) (colF x) pa))).testBit c = true)
          (fun c => (Nat.sub (add7 (frzF 17 (colH x) (colF x) pa)) (Nat.shiftLeft 1 m)).testBit c = true) _ _ _ h2
          (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) ?_ hP hV⟩⟩
      · intro c h7 _ hf ho hpa
        exact both7.mpr ⟨h7, hf, hh c h7, ho, hpa⟩
      · rintro c h7 _ (h | h)
        · have := both7.mp h; exact ⟨this.2.1, this.2.2.2.1⟩
        · have := frz7.mp ((sub_bit hbm).mp h).1; exact ⟨this.2.1, this.2.2.2.1⟩
      · intro c h7 h
        exact (frz7.mp ((sub_bit hbm).mp h).1).2.2.2.2
      · rintro f c r hf ⟨rfl, ⟨_, h⟩ | ⟨h, _⟩⟩
        · rw [getU (U := ul13 x) hf]; exact cs_ul13 h
        · omega
      · intro c h7 h h'
        exact (frz7.mp ((sub_bit hbm).mp h').1).2.2.2.2 (both7.mp h).2.2.2.2
  · -- 模式二
    split at h
    · cases h
    rename_i h1
    simp only [Bool.or_eq_true, not_or, ble_t, Bool.not_eq_true', Bool.not_eq_false, beq_t] at h1
    obtain ⟨⟨⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ := h1
    have a2 : colH x m % 2 = 0 := odd_f.mp (by simpa using a2)
    have a3 : ¬ y ≤ colH x m + 1 := a3
    have a5 : y % 2 = 0 := odd_f.mp (by simpa using a5)
    have h1' : colH x m + 2 ≤ y := by omega
    have pm : PM g13 (dec13 B x) m y := {
      f0 := a0
      nc := Nat.lt_of_not_le a1
      nb := nib13 (h := colH x m) (by omega)
      he := a2, ye := a5
      hy := h1'
      yr := Or.inl (by show y < 18; omega), yl := by show y < 14; omega, nw := now13 hv.bd hm7 (by omega) a6 }
    have hX : ¬ XX g13 m y := fun h => by have h : y = 18 + 4 := h.2; omega
    split at h
    · cases h
    rename_i c1
    rw [Bool.not_eq_true] at c1
    have hTT := h
    clear h
    have y1 : Nat.sub y 1 = y - 1 := rfl
    have hmine : ∀ r, MineC (colH x m) y r → Cs (mine13 x m y) m r := by
      intro r h
      unfold mine13
      refine (cs_col (low_lor (low_land' (low_range (by omega))) (low_bit (by omega)))).mpr ⟨rfl, ?_⟩
      rw [testBit_lor, testBit_land, testBit_evenColMask, testBit_rangeMask, testBit_pow2, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff, y1]
      unfold MineC at h; omega
    have hC2 : ∀ c r, Cs (Nat.sub (cov13 B x) (Nat.land (cov13 B x) (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 m) (Nat.sub y 1))))) c r → C2 g13 (dec13 B x) m y c r := by
      intro c r h
      obtain ⟨h3, h4⟩ := cs_sub_land.mp h
      refine ⟨(hCc c r h3).2, fun h5 => h4 ((cs_bit (by omega)).mpr ⟨h5.1, by omega⟩)⟩
    have hP : ∀ c r, c < 7 → P0s g13 (dec13 B x) pa pa m y c r → Cs (q13 (W13 B x) (mine13 x m y) m (ow13 x pa)) c r := by
      unfold q13
      rintro c r h7 (h | ⟨hne, h⟩ | ⟨rfl, h⟩)
      · exact cs_lor.mpr (Or.inl (cs_lor.mpr (Or.inl (cs_wx13 hv h7 h))))
      · refine cs_lor.mpr (Or.inr (cs_or7.mpr ⟨c, h7, ?_⟩))
        rw [ite_eq_right (fun h => hne (beq_t.mp h))]; exact cs_ow13 hv h7 h
      · exact cs_lor.mpr (Or.inl (cs_lor.mpr (Or.inr (hmine r h))))
    have hV : ∀ c r, c < 7 → V0s g13 (dec13 B x) pa pa m y c r →
        Cs (vvF (W13 B x) (mine13 x m y) m (colH x m) (ow13 x pa) (nx13 x)) c r := by
      unfold vvF
      rintro c r h7 (h | ⟨hne, h1, _, h3⟩ | ⟨rfl, h, h'⟩)
      · exact cs_lor.mpr (Or.inl (cs_lor.mpr (Or.inl (cs_ww13 hv h7 h))))
      · refine cs_lor.mpr (Or.inr (cs_or7.mpr ⟨c, h7, ?_⟩))
        rw [ite_eq_right (fun h => hne (beq_t.mp h))]
        refine cs_land.mpr ⟨cs_ow13 hv h7 h3, ?_⟩
        have h1 : r = colH x c := h1
        rw [h1]; exact cs_nx13 (hh c h7)
      · refine cs_lor.mpr (Or.inl (cs_lor.mpr (Or.inr (cs_land.mpr ⟨hmine r h, cs_lor.mpr ?_⟩))))
        exact h'.imp (fun h => (cs_bit (by omega)).mpr ⟨rfl, h⟩) fun h => (cs_bit (by show colH x c + 1 < 19; omega)).mpr ⟨rfl, h⟩
    have hU : ∀ f c r, f < 7 → UC g13 (dec13 B x) m y f c r → Cs (tempoGetU (up13 x m y 0) (up13 x m y 1) (up13 x m y 2)
        (up13 x m y 3) (up13 x m y 4) (up13 x m y 5) (up13 x m y 6) f) c r := by
      rintro f c r hf ⟨rfl, h⟩
      rw [getU (U := up13 x m y) hf]
      unfold up13
      rcases h with ⟨hne, h⟩ | ⟨rfl, h⟩
      · rw [ite_eq_right (fun h => hne (beq_t.mp h).symm)]; exact cs_ul13 h
      · rw [ite_eq_left (beq_t.mpr rfl)]
        refine (cs_col (low_range (by omega))).mpr ⟨rfl, ?_⟩
        rw [testBit_rangeMask, decide_eq_true_iff]; exact h
    have hbo : ∀ c, (Nat.lor (Nat.sub (add7 (oddF 17 (colH x) (colF x))) (add7 (frzF 17 (colH x) (colF x) pa)))
        (Nat.shiftLeft 1 m)).testBit c = true ↔ ((c < 7 ∧ (colF x c = 0 ∨ colF x c = 3) ∧ colH x c < 17 ∧ colH x c % 2 = 1 ∧ pa c = 0) ∨ c = m) := by
      intro c
      rw [testBit_lor, Bool.or_eq_true, both7, testBit_pow2, decide_eq_true_iff]
    refine ⟨m, y, _, _, fun _ _ => False, 4, ⟨fun _ => pm, fun c r h => h.elim, ?_, ?_, ?_, ?_, eT, eF,
      safeP13 hX (can_ok c1).1 (can_ok (T := 17) c1).2 hC2 hP hV,
      tempo_ok13 (s := dec13 B x) hX hC2 hU 4 _ _ _ _ _
        (fun c => (Nat.lor (Nat.sub (add7 (oddF 17 (colH x) (colF x))) (add7 (frzF 17 (colH x) (colF x) pa)))
          (Nat.shiftLeft 1 m)).testBit c = true)
        (fun c => (add7 (frzF 17 (colH x) (colF x) pa)).testBit c = true) _ _ _ hTT
        (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) ?_ hP hV⟩⟩
    · intro c h7 _ hf ho hpa
      exact (hbo c).mpr (Or.inl ⟨h7, hf, hh c h7, ho, hpa⟩)
    · intro _
      refine ⟨(hbo m).mpr (Or.inr rfl), fun h => ?_⟩
      have := (frz7.mp h).2.2.2.1; omega
    · rintro c h7 hne (h | h)
      · have := ((hbo c).mp h).resolve_right hne; exact ⟨this.2.1, this.2.2.2.1⟩
      · have := frz7.mp h; exact ⟨this.2.1, this.2.2.2.1⟩
    · intro c h7 h
      exact (frz7.mp h).2.2.2.2
    · intro c h7 h h'
      have h' := frz7.mp h'
      rcases (hbo c).mp h with h | h
      · exact h'.2.2.2.2 h.2.2.2.2
      · rw [h] at h'; omega

end C4W7.Block
