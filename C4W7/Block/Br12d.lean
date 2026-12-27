import C4W7.Block.Br12c

/-!
# 接 `check12`（四）：先手交换与计划的函数式写法 (`C4W7.Block.Br12d`)
-/

namespace C4W7.Block

open C4W7 C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

variable {g : BCfg} {c78 : C78Cfg} {B x : Nat} {s : ASt} {mm y : Nat}

theorem tryF_eq {U0 U1 U2 U3 U4 U5 U6 C Rw rest bo P V E : Nat} {rc : Nat → Nat → Nat → Nat → Nat → Bool} : ∀ n,
    tempoTryF12 c78 U0 U1 U2 U3 U4 U5 U6 C Rw rc rest bo P V E n = tempoTryF78 c78 U0 U1 U2 U3 U4 U5 U6 C Rw rc rest bo P V E n
  | 0 => rfl
  | n + 1 => by unfold tempoTryF12 tempoTryF78; rw [tryF_eq n]

theorem tempoW12 {U0 U1 U2 U3 U4 U5 U6 C Rw both bo P0 V0 E : Nat} {rc : Nat → Nat → Nat → Nat → Nat → Bool} :
    ∀ {n : Nat}, tempoCheckW12 c78 U0 U1 U2 U3 U4 U5 U6 C Rw rc both bo P0 V0 E n = true → ∀ w, w < n → both.testBit w = true →
      canLit P0 V0 C = false ∧ canUpperExtra78 c78 P0 E C = false ∧
        tempoTryF78 c78 U0 U1 U2 U3 U4 U5 U6 C Rw rc (Nat.sub both (Nat.shiftLeft 1 w)) bo P0 V0 E 7 = true
  | 0, _, w, hw, _ => by omega
  | n + 1, h, w, hw, hb => by
      unfold tempoCheckW12 at h
      by_cases hn : both.testBit n = true
      · rw [ite_eq_left (land_bit.mpr hn)] at h
        dsimp only at h
        split at h
        · cases h
        · rename_i h1
          rw [Bool.and_eq_true, tryF_eq] at h
          by_cases he : w = n
          · subst he
            rw [Bool.not_eq_true, Bool.or_eq_false_iff] at h1
            exact ⟨h1.1, h1.2, h.1⟩
          · exact tempoW12 h.2 w (by omega) hb
      · rw [ite_eq_right (fun h => hn (land_bit.mp h))] at h
        have he : w ≠ n := fun h => hn (h ▸ hb)
        exact tempoW12 h w (by omega) hb

/-- `tempoCheck12` 通过 ⇒ `TempoOK`（顶未知时没有“最后一格”）。 -/
theorem tempo_ok12 (hc : CfgR g c78) (hun : g.known = false) (hRT : g.R + 4 ≤ g.T) {U0 U1 U2 U3 U4 U5 U6 C Rw : Nat}
    (hC : ∀ c r, Cs C c r → C2 g s mm y c r)
    (hU : ∀ f c r, f < 7 → UC g s mm y f c r → Cs (tempoGetU U0 U1 U2 U3 U4 U5 U6 f) c r)
    (hRw : XX g mm y → ∀ f c r, f < 7 → c = f → (RC g s mm f c r ↔ Cs Rw c r)) :
    ∀ (n both bo P V E : Nat) (bp op : Nat → Prop) (Pp Vp Ep : Nat → Nat → Prop),
      tempoCheck12 c78 U0 U1 U2 U3 U4 U5 U6 C Rw n both bo P V E = true →
      (∀ c, c < 7 → (bp c ↔ both.testBit c = true)) → (∀ c, c < 7 → (op c ↔ bo.testBit c = true)) →
      (∀ c, c < 7 → both.testBit c = true → ¬ bo.testBit c = true) →
      (∀ c r, c < 7 → r < g.T → Pp c r → Cs P c r) → (∀ c r, c < 7 → Vp c r → Cs V c r) →
      (XX g mm y → ∀ c r, c < 7 → (Ep c r ↔ Cs E c r)) → TempoOK g s mm y n bp op Pp Vp Ep := by
  have hT18 := hc.T18
  have hR := hc.R12
  have noTop : ∀ {w c r}, ¬ TopC g mm w c r := fun h => by have := h.2.2.1; rw [hun] at this; cases this
  intro n
  induction n with
  | zero =>
    intro both bo P V E bp op Pp Vp Ep h hb _ _ _ _ _ c hc' hbc
    unfold tempoCheck12 at h
    have := (hb c hc').mp hbc
    rw [beq_t.mp h, Nat.zero_testBit] at this; cases this
  | succ n ih =>
    intro both bo P V E bp op Pp Vp Ep h hb ho hdis hP hV hE w hw hbw
    have hbw := (hb w hw).mp hbw
    unfold tempoCheck12 at h
    split at h
    · rename_i h0; rw [beq_t.mp h0, Nat.zero_testBit] at hbw; cases hbw
    · obtain ⟨c1, c2, h2⟩ := tempoW12 h w hw hbw
      have hP1 : ∀ c r, c < 7 → r < g.T → (Pp c r ∨ TopC g mm w c r) → Cs P c r :=
        fun c r h7 hr h => h.elim (hP c r h7 hr) fun h => absurd h noTop
      have hV1 : ∀ c r, c < 7 → (Vp c r ∨ TopV g s mm w c r) → Cs V c r :=
        fun c r h7 h => h.elim (hV c r h7) fun h => absurd h.1 noTop
      refine ⟨safeP_of hc hRT (can_ok c1).1 (can_ok (T := g.T) c1).2 c2 hC hP1 hV1 hE, ?_⟩
      obtain ⟨f, hf, h3, h4, h5, h6⟩ := tempoF h2
      have h3' : (both.testBit f = true ∧ f ≠ w) ∨ bo.testBit f = true := h3.imp (sub_bit hbw).mp id
      have hfw : f ≠ w := by
        rcases h3' with h | h
        · exact h.2
        · rintro rfl; exact hdis f hw hbw h
      have hP2 : ∀ c r, c < 7 → r < g.T → ((Pp c r ∨ TopC g mm w c r) ∨ UC g s mm y f c r) →
          Cs (Nat.lor P (tempoGetU U0 U1 U2 U3 U4 U5 U6 f)) c r :=
        fun c r h7 hr h => cs_lor.mpr (h.imp (hP1 c r h7 hr) (hU f c r hf))
      have hE2 : XX g mm y → ∀ c r, c < 7 → ((Ep c r ∨ RC g s mm f c r) ↔ Cs (tempoE78 Rw E f) c r) := fun hX c r h7 => by
        rw [cs_tempoE (s := s) (mm := mm) (by omega) (hRw hX) hf, hE hX c r h7]
      refine ⟨f, hf, hfw, h3'.imp (fun h => (hb f hf).mpr h.1) (ho f hf).mpr,
        safeP_of hc hRT (flat_ok h4) (can_ok (T := g.T) c1).2 h5 hC hP2 hV1 hE2, ?_⟩
      refine ih _ _ _ _ _ _ _ _ _ _ h6 ?_ ?_ ?_ hP2 hV1 hE2
      · intro c h7
        rw [sub_land_bit, sub_bit hbw, hb c h7]
        exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
      · intro c h7
        rw [sub_land_bit, ho c h7]
      · intro c h7 h h'
        rw [sub_land_bit, sub_bit hbw] at h
        rw [sub_land_bit] at h'
        exact hdis c h7 h.1.1 h'.1

/-! ## `checkPlan12` 的函数式写法 -/

def ulF12 (h : Nat → Nat) (c : Nat) : Nat := Nat.shiftLeft (rangeMask (h c) 18) (Nat.mul 19 c)

def owPF12 (cfg : C12Cfg) (B x : Nat) (pa pl : Nat → Nat) (c : Nat) : Nat :=
  ownCol12 cfg.R c (colH9 x c) (colF9 x c) (colM9 x c) (ibF12 cfg B x c) (pa c) (pl c) true

def upF12 (x m y c : Nat) : Nat :=
  if Nat.beq m c then Nat.shiftLeft (rangeMask (colH9 x m) y) (Nat.mul 19 m) else ulF12 (colH9 x) c
def e0F12 (R B x m y : Nat) : Nat := if Nat.beq y (Nat.add R 4) then or7 (rowRNow78 R B x m) else 0

def planF12 (cfg : C12Cfg) (B W X x C : Nat) (am : Bool) (pa pl : Nat → Nat) (ps : Nat) : Option Nat :=
  let mode := Nat.land ps 1
  let m := Nat.land (Nat.shiftRight ps 1) 7
  let ps1 := Nat.shiftRight ps 4
  let h := colH9 x
  let f := colF9 x
  if Nat.ble 7 m then none
  else
    let ow := owPF12 cfg B x pa pl
    let nx := fun c => nextCell12 cfg.R c (colH9 x c) (colM9 x c)
    let U := ulF12 h
    let odd := add7 (oddF 18 h f)
    let frz := add7 (frzF 18 h f pa)
    let bothBase := Nat.sub odd frz
    if Nat.beq mode 0 then
      let bitM := Nat.shiftLeft 1 m
      if Nat.beq (Nat.land frz bitM) 0 then none
      else
        let P := Nat.lor (Nat.lor W X) (or7 ow)
        let V := Nat.lor W (or7 fun c => Nat.land (ow c) (nx c))
        if !(canLit P V C) &&
           tempoCheck12 cfg.asC78 (U 0) (U 1) (U 2) (U 3) (U 4) (U 5) (U 6) C 0 4 bothBase (Nat.sub frz bitM) P V 0 then some ps1
        else none
    else
      let y := Nat.land ps1 31
      let ps2 := Nat.shiftRight ps1 5
      let hm := colH9 x m
      let R := cfg.R
      if answered12 cfg B m hm (colF9 x m) (colM9 x m) || isOddN hm || Nat.ble y (Nat.add hm 1) || Nat.ble cfg.low y || isOddN y ||
         (Nat.ble R y && Nat.ble (Nat.add y 1) (Nat.add R 4)) then none
      else
        match verifyBlackCell12 cfg B x am true m y ps2 with
        | none => none
        | some (_, ps3) =>
            let Q := qF W X (mineF x m y) m ow
            let VV := vvF W (mineF x m y) m hm ow nx
            let C2 := Nat.sub C (Nat.land C (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 m) (Nat.sub y 1))))
            let Rw := rwF R B x m y
            let E0 := e0F12 R B x m y
            if canLit Q VV C2 || canUpperExtra78 cfg.asC78 Q E0 C2 then none
            else
              if tempoCheck12 cfg.asC78 (upF12 x m y 0) (upF12 x m y 1) (upF12 x m y 2) (upF12 x m y 3) (upF12 x m y 4)
                   (upF12 x m y 5) (upF12 x m y 6) C2 Rw 4 (Nat.lor bothBase (Nat.shiftLeft 1 m)) frz Q VV E0 then some ps3
              else none

theorem plan_eq12 (cfg : C12Cfg) (B x W X C : Nat) (am : Bool) (pa pl : Nat → Nat) (ps : Nat) :
    checkPlan12 cfg B W X x C am
      (colH9 x 0) (colH9 x 1) (colH9 x 2) (colH9 x 3) (colH9 x 4) (colH9 x 5) (colH9 x 6)
      (colF9 x 0) (colF9 x 1) (colF9 x 2) (colF9 x 3) (colF9 x 4) (colF9 x 5) (colF9 x 6)
      (colM9 x 0) (colM9 x 1) (colM9 x 2) (colM9 x 3) (colM9 x 4) (colM9 x 5) (colM9 x 6)
      (ibF12 cfg B x 0) (ibF12 cfg B x 1) (ibF12 cfg B x 2) (ibF12 cfg B x 3) (ibF12 cfg B x 4) (ibF12 cfg B x 5) (ibF12 cfg B x 6)
      (pa 0) (pa 1) (pa 2) (pa 3) (pa 4) (pa 5) (pa 6) (pl 0) (pl 1) (pl 2) (pl 3) (pl 4) (pl 5) (pl 6) ps =
    planF12 cfg B W X x C am pa pl ps := by
  unfold checkPlan12
  simp only [forceN_eq]
  rfl

end C4W7.Block
