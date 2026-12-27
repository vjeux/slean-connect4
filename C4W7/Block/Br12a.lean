import C4W7.Check1213Core
import C4W7.Block.Br78h
import C4W7.Block.PairS

/-!
# 接 `check12`（一）：黑方的格子、毒格、立即胜，借用 `check78` 的结论 (`C4W7.Block.Br12a`)

`check12` 里黑方这一侧的函数和 `check78` 的（`T = 18`、没有块内自由着、`early = 0`）只差一个更严的行数上限 `LOW = CAP + 2`。
-/

namespace C4W7.Block

open C4W7 C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

/-- `check12` 的模型参数。 -/
structure C12R (g : BCfg) (cfg : C12Cfg) : Prop where
  ok : g.Ok
  R : cfg.R = g.R
  C : cfg.cap = g.CAP
  T : g.T = 18
  L : g.LOW = g.CAP + 2
  un : g.known = false
  nf : g.free = false
  blk : g.R + 6 ≤ g.CAP
  C14 : g.CAP ≤ 14

variable {g : BCfg} {cfg : C12Cfg} {B x : Nat}

theorem C12R.c (hc : C12R g cfg) : CfgR g cfg.asC78 where
  R := hc.R
  free := hc.nf.symm
  T := hc.T.symm
  R12 := by have := hc.blk; have := hc.C14; omega
  T18 := by have := hc.T; omega

theorem early0 (cfg : C12Cfg) (B : Nat) (h : Nat → Nat) : earlyF cfg.asC78 B h = 0 := rfl

theorem xor0 (B : Nat) : Nat.xor B 0 = B := Nat.xor_zero B

theorem low_eq (hc : C12R g cfg) : cfg.low = g.CAP + 2 := by unfold C12Cfg.low; rw [hc.C]

/-- `verifyBlackCell12` 通过 ⇒ `verifyBlackCell78` 通过，而且行数低于 `LOW`。 -/
theorem ver12 (hc : C12R g cfg) {am now : Bool} {c r ps : Nat} {o : Nat × Nat}
    (h : verifyBlackCell12 cfg B x am now c r ps = some o) :
    r < g.LOW ∧ verifyBlackCell78 cfg.asC78 B (earlyF cfg.asC78 B (colH9 x)) x am now c r ps = some o := by
  have h14 := hc.C14
  rw [early0]
  unfold verifyBlackCell12 at h
  dsimp only at h
  split at h; · cases h
  rename_i h0
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h0
  have h1 := h0.1.1
  rw [low_eq hc, ble_f] at h1
  refine ⟨by rw [hc.L]; exact h1, ?_⟩
  unfold verifyBlackCell78
  dsimp only
  have h2 : Nat.ble cfg.asC78.T r = false := ble_f.mpr (by show r < 18; omega)
  have eR : cfg.asC78.R = cfg.R := rfl
  have eF : cfg.asC78.hasFreeInBlock = false := rfl
  rw [eR, eF, h2, h0.1.2, h0.2, xor0]
  simp only [Bool.or_false, Bool.false_eq_true, ite_false, Bool.false_and]
  exact h

theorem vNow12 (hc : C12R g cfg) (hB : Bd B) {am : Bool} {c r ps : Nat} {o : Nat × Nat} (h7 : c < 7)
    (h : verifyBlackCell12 cfg B x am true c r ps = some o) (hr : r ≤ g.R ∨ g.R + 4 ≤ r) :
    colH9 x c ≤ r ∧ r < g.LOW ∧ NowW g (dec B x) c r := by
  obtain ⟨h1, h2⟩ := ver12 hc h
  have := vNow hc.c hB h7 h2 hr
  exact ⟨this.1, h1, this.2.2⟩

theorem fast12 (hc : C12R g cfg) {c h f m py : Nat} (h' : fastPoisonValid12 cfg B c h f m py = true) :
    (py = 0 ∨ py < g.LOW) ∧ fastPoisonValid78 cfg.asC78 B 0 c h f m py = true := by
  unfold fastPoisonValid12 at h'
  unfold fastPoisonValid78
  have eR : cfg.asC78.R = cfg.R := rfl
  have eT : cfg.asC78.T = 18 := rfl
  by_cases h0 : Nat.beq py 0 = true
  · rw [ite_eq_left h0]; exact ⟨Or.inl (beq_t.mp h0), rfl⟩
  · rw [ite_eq_right h0] at h' ⊢
    dsimp only at h' ⊢
    rw [eR, eT, xor0]
    split at h'; · cases h'
    rename_i h1
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h1
    obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := h1
    rw [low_eq hc, ble_f] at a3
    have a6 : Nat.ble 18 py = false := ble_f.mpr (by have := hc.C14; omega)
    refine ⟨Or.inr (by rw [hc.L]; exact a3), ?_⟩
    rw [a1, a2, a4, a5, a6]
    simp only [Bool.or_false, Bool.false_eq_true, ite_false]
    exact h'

theorem fast_ok12 (hc : C12R g cfg) (hB : Bd B) {c py : Nat} (h7 : c < 7)
    (h : fastPoisonValid12 cfg B c (colH9 x c) (colF9 x c) (colM9 x c) py = true) : PoiOK g (dec B x) c py py := by
  obtain ⟨h1, h2⟩ := fast12 hc h
  exact fast_ok hc.c (fun _ => by have := hc.L; omega) hB h7 h2

theorem ext12 (hc : C12R g cfg) {am : Bool} {c h f m ps : Nat} {o : Nat × Nat × Nat} (h' : readExtPoisonCol12 cfg B x am c h f m ps = some o) :
    (o.1 = 0 ∨ o.1 < g.LOW) ∧ readExtPoisonCol78 cfg.asC78 B (earlyF cfg.asC78 B (colH9 x)) x am c h f m ps = some o := by
  unfold readExtPoisonCol12 at h'
  unfold readExtPoisonCol78
  dsimp only at h' ⊢
  have eR : cfg.asC78.R = cfg.R := rfl
  have eT : cfg.asC78.T = 18 := rfl
  rw [eR, eT]
  by_cases h0 : Nat.beq (Nat.land ps 31) 0 = true
  · rw [ite_eq_left h0] at h' ⊢; cases h'; exact ⟨Or.inl rfl, rfl⟩
  · rw [ite_eq_right h0] at h' ⊢
    split at h'; · cases h'
    rename_i h1
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h1
    obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := h1
    rw [low_eq hc, ble_f] at a3
    have a6 : Nat.ble 18 (Nat.land ps 31) = false := ble_f.mpr (by have := hc.C14; omega)
    rw [a1, a2, a4, a6]
    simp only [Bool.or_false, Bool.false_eq_true, ite_false]
    split at h'; · cases h'
    rename_i src ps2 hv
    rw [(ver12 hc hv).2]
    refine ⟨Or.inr ?_, h'⟩
    have hl : Nat.land ps 31 < g.LOW := by rw [hc.L]; exact a3
    split at h'
    · cases h'; exact hl
    · split at h'
      · cases h'; exact hl
      · split at h'
        · cases h'; exact hl
        · split at h'
          · cases h'
          · split at h'
            · split at h'
              · cases h'; exact hl
              · cases h'
            · split at h'
              · cases h'; exact hl
              · cases h'

theorem ext_ok12 (hc : C12R g cfg) (hB : Bd B) {am : Bool} {c ps pa pl ps' : Nat} (h7 : c < 7)
    (h : readExtPoisonCol12 cfg B x am c (colH9 x c) (colF9 x c) (colM9 x c) ps = some (pa, pl, ps')) : PoiOK g (dec B x) c pa pl := by
  obtain ⟨h1, h2⟩ := ext12 hc h
  have h1 : pa = 0 ∨ pa < g.LOW := h1
  exact ext_ok hc.c hB (fun _ => by have := hc.L; omega) h7 h2

end C4W7.Block
