import C4W7.Block.Br78c

/-!
# 接检查器（四）：先手交换 `tempoCheck78` (`C4W7.Block.Br78d`)
-/

namespace C4W7.Block

open C4W7 C4W7.PackTree C4W7.Check78Core

variable {g : BCfg} {cfg : C78Cfg} {B x : Nat} {s : ASt} {mm y : Nat}

theorem land_bit {a i : Nat} : (!(Nat.beq (Nat.land a (Nat.shiftLeft 1 i)) 0)) = true ↔ a.testBit i = true := by
  rw [Bool.not_eq_true', beq_f]
  constructor
  · intro h
    obtain ⟨q, hq⟩ := fa_ne h
    rw [testBit_land, testBit_pow2, Bool.and_eq_true, decide_eq_true_iff] at hq
    rw [← hq.2]; exact hq.1
  · intro h h0
    have : (Nat.land a (Nat.shiftLeft 1 i)).testBit i = true := by
      rw [testBit_land, h, testBit_pow2, decide_eq_true rfl]; rfl
    rw [h0, Nat.zero_testBit] at this; cases this

theorem sub_bit {a i j : Nat} (h : a.testBit i = true) :
    (Nat.sub a (Nat.shiftLeft 1 i)).testBit j = true ↔ a.testBit j = true ∧ j ≠ i := by
  rw [testBit_sub_of_subset, testBit_pow2, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  intro k hk; rw [testBit_pow2, decide_eq_true_iff] at hk; subst hk; exact h

theorem sub_land_bit {a i j : Nat} :
    (Nat.sub a (Nat.land a (Nat.shiftLeft 1 i))).testBit j = true ↔ a.testBit j = true ∧ j ≠ i := by
  rw [testBit_sub_land, testBit_pow2, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]

theorem tempoW {U0 U1 U2 U3 U4 U5 U6 C Rw both bo P0 V0 E : Nat} {rc : Nat → Nat → Nat → Nat → Nat → Bool} :
    ∀ {n : Nat}, tempoCheckW78 cfg x U0 U1 U2 U3 U4 U5 U6 C Rw rc both bo P0 V0 E n = true → ∀ w, w < n → both.testBit w = true →
      ∃ P V, P = (if isOddN (colH9 x w) then Nat.lor P0 (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 w) (Nat.sub cfg.T 1))) else P0) ∧
        V = (if isOddN (colH9 x w) && Nat.beq (colH9 x w) (Nat.sub cfg.T 1) then
          Nat.lor V0 (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 w) (Nat.sub cfg.T 1))) else V0) ∧
        can78 cfg P V C E = false ∧
        tempoTryF78 cfg U0 U1 U2 U3 U4 U5 U6 C Rw rc (Nat.sub both (Nat.shiftLeft 1 w)) bo P V E 7 = true
  | 0, _, w, hw, _ => by omega
  | n + 1, h, w, hw, hb => by
      unfold tempoCheckW78 at h
      by_cases hn : both.testBit n = true
      · rw [ite_eq_left (land_bit.mpr hn)] at h
        dsimp only at h
        generalize hP1 : (if isOddN (colH9 x n) then Nat.lor P0 (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 n) (Nat.sub cfg.T 1))) else P0) = P1 at h
        generalize hV1 : (if isOddN (colH9 x n) && Nat.beq (colH9 x n) (Nat.sub cfg.T 1) then
          Nat.lor V0 (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 n) (Nat.sub cfg.T 1))) else V0) = V1 at h
        split at h
        · cases h
        · rename_i h1
          rw [Bool.and_eq_true] at h
          by_cases he : w = n
          · subst he
            exact ⟨_, _, hP1.symm, hV1.symm, by simpa using h1, h.1⟩
          · exact tempoW h.2 w (by omega) hb
      · rw [ite_eq_right (fun h => hn (land_bit.mp h))] at h
        have he : w ≠ n := fun h => hn (h ▸ hb)
        exact tempoW h w (by omega) hb

theorem tempoF {U0 U1 U2 U3 U4 U5 U6 C Rw rest bo P V E : Nat} {rc : Nat → Nat → Nat → Nat → Nat → Bool} :
    ∀ {n : Nat}, tempoTryF78 cfg U0 U1 U2 U3 U4 U5 U6 C Rw rc rest bo P V E n = true →
      ∃ f, f < n ∧ (rest.testBit f = true ∨ bo.testBit f = true) ∧
        flatLit (Nat.lor P (tempoGetU U0 U1 U2 U3 U4 U5 U6 f)) C = false ∧
        canUpperExtra78 cfg (Nat.lor P (tempoGetU U0 U1 U2 U3 U4 U5 U6 f)) (tempoE78 Rw E f) C = false ∧
        rc (Nat.sub rest (Nat.land rest (Nat.shiftLeft 1 f))) (Nat.sub bo (Nat.land bo (Nat.shiftLeft 1 f)))
          (Nat.lor P (tempoGetU U0 U1 U2 U3 U4 U5 U6 f)) V (tempoE78 Rw E f) = true
  | 0, h => by unfold tempoTryF78 at h; cases h
  | n + 1, h => by
      unfold tempoTryF78 at h
      simp only [forceN_eq] at h
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · split at h
        · rename_i h1
          have h1 := land_bit.mp h1
          rw [testBit_lor, Bool.or_eq_true] at h1
          rw [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at h
          exact ⟨n, by omega, h1, h.1.1, h.1.2, h.2⟩
        · cases h
      · obtain ⟨f, hf, h⟩ := tempoF h
        exact ⟨f, by omega, h⟩

/-- 由位板检查得到 `SafeP`。 -/
theorem safeP_of (hc : CfgR g cfg) (hRT : g.R + 4 ≤ g.T) {P V C E : Nat} {Pp Vp Ep : Nat → Nat → Prop}
    (hf : FlatOK g.T (Cs P) (Cs C)) (hv : VertOK (Cs V)) (h2 : canUpperExtra78 cfg P E C = false)
    (hC : ∀ c r, Cs C c r → C2 g s mm y c r) (hP : ∀ c r, c < 7 → r < g.T → Pp c r → Cs P c r) (hV : ∀ c r, c < 7 → Vp c r → Cs V c r)
    (hE : XX g mm y → ∀ c r, c < 7 → (Ep c r ↔ Cs E c r)) : SafeP g s mm y Pp Vp Ep := by
  have hR := hc.R12
  have h18 := hc.T18
  refine ⟨hf.weaken hP fun c r _ => hC c r, hv.weaken hV, fun hX => ?_⟩
  have hE := hE hX
  intro d c hc' hp
  have hr : ∀ i, i < 4 → g.R ≤ rowOf d g.R i ∧ rowOf d g.R i ≤ g.R + 3 := fun i hi => ⟨rowOf_ge hi, rowOf_le hi⟩
  unfold canUpperExtra78 at h2
  split at h2
  · rename_i h0
    have h0 := beq_t.mp h0
    have hp' : ∀ i, i < 4 → Cs P (c + i) (rowOf d g.R i) := fun i hi => by
      rcases hp i hi with h | h
      · exact hP _ _ (by omega) (by have := hr i hi; omega) h
      · rw [hE _ _ (by omega), h0] at h; exact absurd h cs_zero
    exact fun i hi => Or.inl (hC _ _ (hf d c g.R hc' (fun i hi => by have := hr i hi; omega) hp' i hi))
  · rw [hc.R, hc.T] at h2
    have hrow : ∀ i, i < 4 → Cs (rowsMask19 g.R g.T) (c + i) (rowOf d g.R i) := fun i hi =>
      (cs_rows (by omega)).mpr ⟨by omega, by have := hr i hi; omega, by have := hr i hi; omega⟩
    have h3 := flat_ok (T := g.T) h2 d c g.R hc' (fun i hi => by have := hr i hi; omega) (fun i hi => ?_)
    · intro i hi
      obtain ⟨h4, _⟩ := cs_land.mp (h3 i hi)
      rcases cs_lor.mp h4 with h | h
      · exact Or.inl (hC _ _ h)
      · exact Or.inr ((hE _ _ (by omega)).mpr h)
    · refine cs_land.mpr ⟨cs_lor.mpr ?_, hrow i hi⟩
      rcases hp i hi with h | h
      · exact Or.inl (hP _ _ (by omega) (by have := hr i hi; omega) h)
      · exact Or.inr ((hE _ _ (by omega)).mp h)

theorem cs_tempoE (hR : g.R < 19) {Rw E f : Nat} (hRw : ∀ f c r, f < 7 → c = f → (RC g s mm f c r ↔ Cs Rw c r)) (hf : f < 7) {c r : Nat} :
    Cs (tempoE78 Rw E f) c r ↔ Cs E c r ∨ RC g s mm f c r := by
  unfold tempoE78
  by_cases h0 : Rw = 0
  · rw [ite_eq_left (beq_t.mpr h0)]
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · have := (hRw f c r hf h.1).mp h
        rw [h0] at this; exact absurd this cs_zero
  · rw [ite_eq_right (fun h => h0 (beq_t.mp h)), cs_lor, cs_land,
      cs_col (fun j hj => by rw [testBit_mask19, decide_eq_true_iff] at hj; exact hj), testBit_mask19, decide_eq_true_iff]
    constructor
    · rintro (h | ⟨h, e, _⟩)
      · exact Or.inl h
      · exact Or.inr ((hRw f c r hf e).mpr h)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨(hRw f c r hf h.1).mp h, h.1, by have := h.2.2.2.2; omega⟩

/-- `tempoCheck78` 通过 ⇒ `TempoOK`。 -/
theorem tempo_ok (hc : CfgR g cfg) (hRT : g.R + 4 ≤ g.T) (hsh : ∀ c, s.h c = colH9 x c) {U0 U1 U2 U3 U4 U5 U6 C Rw : Nat}
    (hC : ∀ c r, Cs C c r → C2 g s mm y c r)
    (hU : ∀ f c r, f < 7 → UC g s mm y f c r → Cs (tempoGetU U0 U1 U2 U3 U4 U5 U6 f) c r)
    (hRw : XX g mm y → ∀ f c r, f < 7 → c = f → (RC g s mm f c r ↔ Cs Rw c r)) :
    ∀ (n both bo P V E : Nat) (bp op : Nat → Prop) (Pp Vp Ep : Nat → Nat → Prop),
      tempoCheck78 cfg x U0 U1 U2 U3 U4 U5 U6 C Rw n both bo P V E = true →
      (∀ c, c < 7 → (bp c ↔ both.testBit c = true)) → (∀ c, c < 7 → (op c ↔ bo.testBit c = true)) →
      (∀ c, c < 7 → both.testBit c = true → c ≠ mm → colH9 x c % 2 = 1) →
      (∀ c, c < 7 → both.testBit c = true → ¬ bo.testBit c = true) →
      (∀ c r, c < 7 → r < g.T → Pp c r → Cs P c r) → (∀ c r, c < 7 → Vp c r → Cs V c r) →
      (XX g mm y → ∀ c r, c < 7 → (Ep c r ↔ Cs E c r)) → TempoOK g s mm y n bp op Pp Vp Ep := by
  have hT18 := hc.T18
  have hR := hc.R12
  have T1 : Nat.sub cfg.T 1 = g.T - 1 := by rw [hc.T]; rfl
  intro n
  induction n with
  | zero =>
    intro both bo P V E bp op Pp Vp Ep h hb _ _ _ _ _ _ c hc' hbc
    unfold tempoCheck78 at h
    have := (hb c hc').mp hbc
    rw [beq_t.mp h, Nat.zero_testBit] at this; cases this
  | succ n ih =>
    intro both bo P V E bp op Pp Vp Ep h hb ho hodd hdis hP hV hE w hw hbw
    have hbw := (hb w hw).mp hbw
    unfold tempoCheck78 at h
    split at h
    · rename_i h0; rw [beq_t.mp h0, Nat.zero_testBit] at hbw; cases hbw
    · obtain ⟨P1, V1, e1, e2, h1, h2⟩ := tempoW h w hw hbw
      obtain ⟨c1, c2⟩ := can78_f h1
      have hP1 : ∀ c r, c < 7 → r < g.T → (Pp c r ∨ TopC g mm w c r) → Cs P1 c r := by
        rintro c r h7 hr (h | ⟨rfl, hm, _, h⟩)
        · rw [e1]; split
          · exact cs_lor.mpr (Or.inl (hP c r h7 hr h))
          · exact hP c r h7 hr h
        · rw [e1, ite_eq_left (odd_t.mpr (hodd c hw hbw hm)), T1]
          exact cs_lor.mpr (Or.inr ((cs_bit (by omega)).mpr ⟨rfl, by omega⟩))
      have hV1 : ∀ c r, c < 7 → (Vp c r ∨ TopV g s mm w c r) → Cs V1 c r := by
        rintro c r h7 (h | ⟨⟨rfl, hm, _, h⟩, h'⟩)
        · rw [e2]; split
          · exact cs_lor.mpr (Or.inl (hV c r h7 h))
          · exact hV c r h7 h
        · rw [hsh] at h'
          rw [e2, ite_eq_left (by rw [Bool.and_eq_true, odd_t, beq_t, T1]; exact ⟨hodd c hw hbw hm, by omega⟩), T1]
          exact cs_lor.mpr (Or.inr ((cs_bit (by omega)).mpr ⟨rfl, by omega⟩))
      refine ⟨safeP_of hc hRT (can_ok c1).1 (can_ok (T := g.T) c1).2 c2 hC hP1 hV1 hE, ?_⟩
      obtain ⟨f, hf, h3, h4, h5, h6⟩ := tempoF h2
      have h3' : (both.testBit f = true ∧ f ≠ w) ∨ bo.testBit f = true := h3.imp (sub_bit hbw).mp id
      have hfw : f ≠ w := by
        rcases h3' with h | h
        · exact h.2
        · rintro rfl; exact hdis f hw hbw h
      have hP2 : ∀ c r, c < 7 → r < g.T → ((Pp c r ∨ TopC g mm w c r) ∨ UC g s mm y f c r) →
          Cs (Nat.lor P1 (tempoGetU U0 U1 U2 U3 U4 U5 U6 f)) c r :=
        fun c r h7 hr h => cs_lor.mpr (h.imp (hP1 c r h7 hr) (hU f c r hf))
      have hE2 : XX g mm y → ∀ c r, c < 7 → ((Ep c r ∨ RC g s mm f c r) ↔ Cs (tempoE78 Rw E f) c r) := fun hX c r h7 => by
        rw [cs_tempoE (s := s) (mm := mm) (by omega) (hRw hX) hf, hE hX c r h7]
      refine ⟨f, hf, hfw, h3'.imp (fun h => (hb f hf).mpr h.1) (ho f hf).mpr,
        safeP_of hc hRT (flat_ok h4) (can_ok (T := g.T) c1).2 h5 hC hP2 hV1 hE2, ?_⟩
      refine ih _ _ _ _ _ _ _ _ _ _ h6 ?_ ?_ ?_ ?_ hP2 hV1 hE2
      · intro c h7
        rw [sub_land_bit, sub_bit hbw, hb c h7]
        exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
      · intro c h7
        rw [sub_land_bit, ho c h7]
      · intro c h7 h
        rw [sub_land_bit, sub_bit hbw] at h
        exact hodd c h7 h.1.1
      · intro c h7 h h'
        rw [sub_land_bit, sub_bit hbw] at h
        rw [sub_land_bit] at h'
        exact hdis c h7 h.1.1 h'.1

/-! ## `checkPlan78` 的函数式写法 -/

def add7 (a : Nat → Nat) : Nat :=
  Nat.add (Nat.add (Nat.add (a 0) (a 1)) (Nat.add (a 2) (a 3))) (Nat.add (Nat.add (a 4) (a 5)) (a 6))

/-- 一个开放或封住的奇列。 -/
def oddF (T : Nat) (h f : Nat → Nat) (c : Nat) : Nat := if live78 T (h c) (f c) && isOddN (h c) then Nat.shiftLeft 1 c else 0
def frzF (T : Nat) (h f pa : Nat → Nat) (c : Nat) : Nat :=
  if live78 T (h c) (f c) && isOddN (h c) && !(Nat.beq (pa c) 0) then Nat.shiftLeft 1 c else 0

def ulF (T : Nat) (h : Nat → Nat) (c : Nat) : Nat := Nat.shiftLeft (rangeMask (h c) (Nat.sub T 1)) (Nat.mul 19 c)

def owPF (cfg : C78Cfg) (B x : Nat) (pa pl : Nat → Nat) (c : Nat) : Nat :=
  ownCol78 cfg c (colH9 x c) (colF9 x c) (colM9 x c) (ibF cfg B x c) (pa c) (pl c) true

def mineF (x m y : Nat) : Nat :=
  Nat.shiftLeft (Nat.lor (Nat.land evenColMask (rangeMask (colH9 x m) (Nat.sub y 1))) (Nat.shiftLeft 1 (Nat.sub y 1))) (Nat.mul 19 m)
def upF (cfg : C78Cfg) (x m y c : Nat) : Nat :=
  if Nat.beq m c then Nat.shiftLeft (rangeMask (colH9 x m) y) (Nat.mul 19 m) else ulF cfg.T (colH9 x) c
def rwF (R B x m y : Nat) : Nat := if Nat.beq y (Nat.add R 4) then or7 (rowRCol78 R B x m) else 0
def e0F (R B x m y tbW : Nat) : Nat := if Nat.beq y (Nat.add R 4) then Nat.lor tbW (or7 (rowRNow78 R B x m)) else tbW
def qF (W X mine m : Nat) (ow : Nat → Nat) : Nat := Nat.lor (Nat.lor (Nat.lor W X) mine) (or7 fun c => if Nat.beq c m then 0 else ow c)
def vvF (W mine m hm : Nat) (ow nx : Nat → Nat) : Nat :=
  Nat.lor (Nat.lor W (Nat.land mine (Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 m) hm)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 m) (Nat.add hm 1))))))
    (or7 fun c => if Nat.beq c m then 0 else Nat.land (ow c) (nx c))

def planF (cfg : C78Cfg) (B W X early x C tbW : Nat) (am : Bool) (pa pl : Nat → Nat) (ps : Nat) : Option Nat :=
  let mode := Nat.land ps 1
  let m := Nat.land (Nat.shiftRight ps 1) 7
  let ps1 := Nat.shiftRight ps 4
  let h := colH9 x
  let f := colF9 x
  if Nat.ble 7 m then none
  else
    let ow := owPF cfg B x pa pl
    let nx := fun c => nextCell78 cfg c (colH9 x c) (colM9 x c)
    let U := ulF cfg.T h
    let odd := add7 (oddF cfg.T h f)
    let frz := add7 (frzF cfg.T h f pa)
    let bothBase := Nat.sub odd frz
    if Nat.beq mode 0 then
      let bitM := Nat.shiftLeft 1 m
      if Nat.beq (Nat.land frz bitM) 0 then none
      else
        let P := Nat.lor (Nat.lor W X) (or7 ow)
        let V := Nat.lor W (or7 fun c => Nat.land (ow c) (nx c))
        if !(can78 cfg P V C tbW) &&
           tempoCheck78 cfg x (U 0) (U 1) (U 2) (U 3) (U 4) (U 5) (U 6) C 0 4 bothBase (Nat.sub frz bitM) P V tbW then some ps1
        else none
    else
      let y := Nat.land ps1 31
      let ps2 := Nat.shiftRight ps1 5
      let hm := colH9 x m
      let R := cfg.R
      if answered78 cfg B m hm (colF9 x m) (colM9 x m) || isOddN hm || Nat.ble y (Nat.add hm 1) || Nat.ble cfg.T y || isOddN y ||
         (Nat.ble R y && Nat.ble (Nat.add y 1) (Nat.add R 4)) then none
      else
        match verifyBlackCell78 cfg B early x am true m y ps2 with
        | none => none
        | some (_, ps3) =>
            let Q := qF W X (mineF x m y) m ow
            let VV := vvF W (mineF x m y) m hm ow nx
            let C2 := Nat.sub C (Nat.land C (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 m) (Nat.sub y 1))))
            let Rw := rwF R B x m y
            let E0 := e0F R B x m y tbW
            if can78 cfg Q VV C2 E0 then none
            else
              if tempoCheck78 cfg x (upF cfg x m y 0) (upF cfg x m y 1) (upF cfg x m y 2) (upF cfg x m y 3) (upF cfg x m y 4)
                   (upF cfg x m y 5) (upF cfg x m y 6) C2 Rw 4 (Nat.lor bothBase (Nat.shiftLeft 1 m)) frz Q VV E0 then some ps3
              else none

theorem plan_eq (W X early C tbW : Nat) (am : Bool) (pa pl : Nat → Nat) (ps : Nat) :
    checkPlan78 cfg B W X early x C tbW am
      (colH9 x 0) (colH9 x 1) (colH9 x 2) (colH9 x 3) (colH9 x 4) (colH9 x 5) (colH9 x 6)
      (colF9 x 0) (colF9 x 1) (colF9 x 2) (colF9 x 3) (colF9 x 4) (colF9 x 5) (colF9 x 6)
      (colM9 x 0) (colM9 x 1) (colM9 x 2) (colM9 x 3) (colM9 x 4) (colM9 x 5) (colM9 x 6)
      (ibF cfg B x 0) (ibF cfg B x 1) (ibF cfg B x 2) (ibF cfg B x 3) (ibF cfg B x 4) (ibF cfg B x 5) (ibF cfg B x 6)
      (pa 0) (pa 1) (pa 2) (pa 3) (pa 4) (pa 5) (pa 6) (pl 0) (pl 1) (pl 2) (pl 3) (pl 4) (pl 5) (pl 6) ps =
    planF cfg B W X early x C tbW am pa pl ps := by
  unfold checkPlan78
  simp only [forceN_eq]
  rfl

end C4W7.Block
