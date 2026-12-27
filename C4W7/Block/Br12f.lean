import C4W7.Block.Br12e

/-!
# 接 `check12`（六）：黑的应手，含中心对 (`C4W7.Block.Br12f`)
-/

namespace C4W7.Block

open C4W7 C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

variable {g : BCfg} {cfg : C12Cfg} {dag : C12Dag} {B x limit tB tH fresh : Nat}

/-- 把 `check12` 的表看成 `check78` 的表（只用来借用子状态查找的引理）。 -/
def dag78 (dag : C12Dag) : C78Dag where
  cfg := dag.cfg.asC78
  numNodes := dag.numNodes
  chunkLog := dag.chunkLog
  stateDepth := dag.stateDepth
  stateTree := dag.stateTree

abbrev QD12 (g : BCfg) (dag : C12Dag) : ASt → Prop := QT g dag.chunkLog dag.stateDepth dag.stateTree dag.numNodes

/-- 白动过之后的状态满足的条件。 -/
structure TV12 (g : BCfg) (cfg : C12Cfg) (tB tH fr0 : Nat) : Prop where
  bd : Bd tB
  hT : ∀ d, d < 7 → colH9 tH d ≤ g.CAP + 1
  sh : ∀ d, d < 7 → colF9 tH d = 0 → colH9 tH d ≤ g.R ∨ g.R + 5 ≤ colH9 tH d ∨ ibF12 cfg tB tH d = true
  fr : fr0 < 7 → colH9 tH fr0 = g.R ∨ colH9 tH fr0 = g.CAP

theorem TV12.inb {fr0 : Nat} (hc : C12R g cfg) (hT : TV12 g cfg tB tH fr0) {d : Nat} (hd : d < 7) (hf : colF9 tH d = 0) :
    InB g.R (colH9 tH d) ↔ ibF12 cfg tB tH d = true := by
  constructor
  · intro h
    rcases hT.sh d hd hf with a | a | a
    · refine ib_R hc.c hf ?_; unfold InB at h; omega
    · unfold InB at h; omega
    · exact a
  · intro h; exact (ib_ok12 hc h).2

/-- `checkReply12` 里的 `isOpenT`。 -/
def openF12 (cfg : C12Cfg) (tB tH fresh d : Nat) : Bool :=
  Nat.beq (colF9 tH d) 0 && (Nat.ble (Nat.add (colH9 tH d) 1) cfg.cap || Nat.beq d fresh) && (!ibF12 cfg tB tH d || Nat.beq d fresh)

theorem open_ok12 (hc : C12R g cfg) (hT : TV12 g cfg tB tH fresh) {d : Nat} (hd : d < 7)
    (h : openF12 cfg tB tH fresh d = true) :
    OpenT g (dec tB tH) d fresh ∧ (colH9 tH d ≤ g.R ∨ g.R + 4 ≤ colH9 tH d) ∧ colH9 tH d ≤ g.CAP ∧ colF9 tH d = 0 := by
  have hblk := hc.blk
  unfold openF12 at h
  rw [Bool.and_eq_true, Bool.and_eq_true, beq_t, Bool.or_eq_true, ble_t, Bool.or_eq_true, Bool.not_eq_true', beq_t, hc.C] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h2 : colH9 tH d + 1 ≤ g.CAP ∨ d = fresh := h2
  have h4 : colH9 tH d ≤ g.CAP := by
    rcases h2 with h2 | h2
    · omega
    · subst h2; have := hT.fr hd; omega
  refine ⟨⟨hd, h1, h3.imp (fun h => ?_) id, ?_⟩, ?_, h4, h1⟩
  · intro hb
    rw [(hT.inb hc hd h1).mp hb] at h; cases h
  · have eh : (dec tB tH).h d = colH9 tH d := rfl
    rw [eh]
    rcases h2 with h2 | h2
    · exact Or.inl (by omega)
    · exact Or.inr ⟨hc.un, h2, h4⟩
  · rcases h3 with h3 | h3
    · rcases hT.sh d hd h1 with a | a | a
      · exact Or.inl a
      · exact Or.inr (by omega)
      · rw [a] at h3; cases h3
    · subst h3; have := hT.fr hd; omega

/-! ## `checkReply12` 的函数式写法 -/

section
variable (dag : C12Dag) (limit tB tH fresh : Nat)

def dropF12 (sealM r ps2 : Nat) : Option Nat :=
  if !openF12 dag.cfg tB tH fresh r then none
  else
    match applySealMask9 (setColHFM tH r (Nat.add (colH9 tH r) 1) 0 (colM9 tH r)) sealM with
    | none => none
    | some sHFM => checkChild196 (dag78 dag) limit (Nat.lor tB (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 r) (colH9 tH r)))) sHFM ps2

def flipF12 (sealM d ps2 : Nat) : Option Nat :=
  if openF12 dag.cfg tB tH fresh d || !live78 18 (colH9 tH d) (colF9 tH d) || !isOddN (colH9 tH d) ||
     !(Nat.beq (colF9 tH d) 3 || (Nat.beq (colF9 tH d) 0 && Nat.ble dag.cfg.cap (colH9 tH d)) || ibF12 dag.cfg tB tH d) then none
  else
    match applySealMask9 (setColHFM tH d (colH9 tH d) 2 (colM9 tH d)) sealM with
    | none => none
    | some sHFM => checkChild196 (dag78 dag) limit tB sHFM ps2

def fourChild12 (cB cH ps : Nat) : Option Nat :=
  if realFourLit cB then some ps else checkChild196 (dag78 dag) limit cB cH ps

def lateF12 (sealM d ps2 : Nat) : Option Nat :=
  let R := dag.cfg.R
  if openF12 dag.cfg tB tH fresh d || !ibF12 dag.cfg tB tH d || !(Nat.beq (colH9 tH d) R) || !(Nat.beq (colM9 tH d) 0) then none
  else
    match applySealMask9 tH sealM with
    | none => none
    | some bH =>
        match fourChild12 dag limit (Nat.lor tB (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 d) R))) (setColHFM bH d (Nat.add R 1) (colF9 bH d) 0) ps2 with
        | none => none
        | some ps3 =>
            let q := climbCol19 R tB bH d (Nat.add R 3)
            match fourChild12 dag limit (Nat.lor q.1 (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 d) (Nat.add R 4))))
                (setColHFM q.2 d (Nat.add R 5) (colF9 bH d) 0) ps3 with
            | none => none
            | some ps4 => checkChild196 (dag78 dag) limit tB (setColHFM bH d (Nat.add R 1) (colF9 bH d) 1) ps4

/-- 中心对的核查。 -/
def pairF12 (origB origHFM : Nat) (isOpenC3 : Bool) (ps1 : Nat) : Option Nat :=
  if !isOpenC3 then none
  else
    match lowered196 dag.cfg origB origHFM with
    | none => none
    | some low196 =>
        let ps2 := Nat.shiftRight ps1 27
        let idxA := Nat.land (Nat.shiftRight ps1 1) mask26
        if Nat.ble dag.numNodes idxA then none
        else
          let gotA := PTree.get196 dag.chunkLog dag.stateDepth dag.stateTree idxA
          if covers196 (if Nat.beq (Nat.land ps1 1) 1 then mirrorState196 gotA else gotA) low196 &&
             checkTableCovers196 dag.bTables (Nat.land ps2 15) (Nat.land (Nat.shiftRight ps2 5) mask26)
               (Nat.beq (Nat.land (Nat.shiftRight ps2 4) 1) 1) low196 then
            some (Nat.shiftRight ps2 31)
          else none

def replyF12 (chg : Bool) (origB origHFM : Nat) (isOpenC3 : Bool) (ps : Nat) : Option Nat :=
  let cfg := dag.cfg
  if chg && realFourLit tB then none
  else
    let r := Nat.land ps 31
    let ps1 := Nat.shiftRight ps 5
    if Nat.beq r 31 then
      let d := Nat.land ps1 7
      if Nat.ble 7 d || !openF12 cfg tB tH fresh d then none
      else
        match verifyBlackCell12 cfg tB tH (anyMixInHFM tH) true d (colH9 tH d) (Nat.shiftRight ps1 3) with
        | none => none
        | some (_, ps3) => some ps3
    else if Nat.beq r 30 then pairF12 dag origB origHFM isOpenC3 ps1
    else
      let sealM := Nat.land ps1 127
      let ps2 := Nat.shiftRight ps1 7
      if Nat.ble (Nat.add r 1) 7 then dropF12 dag limit tB tH fresh sealM r ps2
      else if Nat.ble (Nat.add r 1) 14 then flipF12 dag limit tB tH fresh sealM (Nat.sub r 7) ps2
      else if Nat.ble (Nat.add r 1) 21 then lateF12 dag limit tB tH fresh sealM (Nat.sub r 14) ps2
      else none

theorem reply_eq12 (chg : Bool) (origB origHFM : Nat) (isOpenC3 : Bool) (ps : Nat) :
    checkReply12 dag limit chg origB origHFM isOpenC3 tB tH fresh ps = replyF12 dag limit tB tH fresh chg origB origHFM isOpenC3 ps := by
  unfold checkReply12
  simp only [forceN_eq]
  rfl

end

/-! ## 每一种应手 -/

/-- 应手检查时的上下文。 -/
structure RH12 (g : BCfg) (dag : C12Dag) (limit tB tH fresh : Nat) : Prop where
  c : C12R g dag.cfg
  t : TV12 g dag.cfg tB tH fresh
  l : limit ≤ dag.numNodes

theorem four_bad12 (hc : C12R g cfg) (hB : Bd B) (h : realFourLit B = true) : BadB g (dec B x) :=
  realFour_bad hc.c hB (by
    have e : earlyF cfg.asC78 B (colH9 x) = 0 := rfl
    rw [e]; unfold realFourState78; exact h)

theorem drop_ok12 (H : RH12 g dag limit tB tH fresh) {sealM r ps ps' : Nat} (hr : r < 7) (h : dropF12 dag limit tB tH fresh sealM r ps = some ps') :
    Reply g (QD12 g dag) (dec tB tH) fresh := by
  have h18 := H.c.c.T18
  have h14 := H.c.C14
  unfold dropF12 at h
  split at h
  · cases h
  · rename_i ho
    rw [Bool.not_eq_true', Bool.not_eq_false] at ho
    obtain ⟨o1, o2, o3, o4⟩ := open_ok12 H.c H.t hr ho
    split at h
    · cases h
    · rename_i uH hs
      obtain ⟨s1, s2, s3⟩ := set_seal (by show colH9 tH r + 1 < 32; omega) (by omega) (colM9_lt _ _) hs
      refine .drop r _ o1 (mkUpd hr (add_ne (by omega)) (fun r' => ?_) s1 s2 s3) (child_ok (dag := dag78 dag) H.l (bd_lor H.t.bd (bd_bit hr (by omega))) h)
      rw [add_eq (by omega), dec_B]; exact Iff.rfl

theorem flip_ok12 (H : RH12 g dag limit tB tH fresh) {sealM d ps ps' : Nat} (hd : d < 7) (h : flipF12 dag limit tB tH fresh sealM d ps = some ps') :
    Reply g (QD12 g dag) (dec tB tH) fresh := by
  unfold flipF12 at h
  split at h
  · cases h
  · rename_i ho
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false] at ho
    obtain ⟨⟨⟨_, o1⟩, o2⟩, _⟩ := ho
    have o1 := live_t.mp o1
    have o2 := odd_t.mp o2
    split at h
    · cases h
    · rename_i uH hs
      obtain ⟨s1, s2, s3⟩ := set_seal (colH9_lt _ _) (by omega) (colM9_lt _ _) hs
      refine .flip d _ hd o1.1 o2 (mkUpd hd (fun _ _ _ => Iff.rfl) (fun r' => ?_) s1 s2 s3) (child_ok (dag := dag78 dag) H.l H.t.bd h)
      rw [dec_B]

theorem fourChild_ok12 (H : RH12 g dag limit tB tH fresh) {cB cH ps ps' : Nat} (hB : Bd cB) (h : fourChild12 dag limit cB cH ps = some ps') :
    QD12 g dag (dec cB cH) := by
  unfold fourChild12 at h
  split at h
  · rename_i h1; exact Or.inl (four_bad12 H.c hB h1)
  · exact child_ok (dag := dag78 dag) H.l hB h

theorem late_ok12 (H : RH12 g dag limit tB tH fresh) {sealM d ps ps' : Nat} (hd : d < 7) (h : lateF12 dag limit tB tH fresh sealM d ps = some ps') :
    Reply g (QD12 g dag) (dec tB tH) fresh := by
  have hR := H.c.c.R12
  have h18 := H.c.c.T18
  unfold lateF12 at h
  dsimp only at h
  split at h
  · cases h
  · rename_i ho
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false] at ho
    obtain ⟨⟨⟨_, o1⟩, o2⟩, o3⟩ := ho
    have o0 := (ib_ok12 H.c o1).1
    have o2 := beq_t.mp o2
    have o3 := beq_t.mp o3
    have eR := H.c.R
    rw [eR] at h o2
    split at h
    · cases h
    · rename_i bH hs
      have hsd := seal_ok hs d hd
      have e1 : Nat.add g.R 1 = g.R + 1 := rfl
      have e3 : Nat.add g.R 3 = g.R + 3 := rfl
      have e4 : Nat.add g.R 4 = g.R + 4 := rfl
      have e5 : Nat.add g.R 5 = g.R + 5 := rfl
      rw [e1, e3, e4, e5] at h
      split at h
      · cases h
      · rename_i ps3 q1
        split at h
        · cases h
        · rename_i ps4 q2
          have k1 := fourChild_ok12 H (bd_lor H.t.bd (bd_bit hd (by omega))) q1
          have k3 := child_ok (g := g) (dag := dag78 dag) H.l H.t.bd h
          obtain ⟨a, ea, ba, ca⟩ := climb_spec (B := tB) (x := bH) (R := g.R) (c := d) (last := g.R + 3) (by omega) (by omega) hd
          rw [ea] at q2; dsimp only at q2
          have k2 := fourChild_ok12 H (bd_lor (bd_lor H.t.bd ba) (bd_bit hd (by omega))) q2
          rw [hsd.1, hsd.2.1, o2, o3] at ca
          obtain ⟨s1, s2, s3⟩ := seal_set (h' := g.R + 1) (m' := 0) hd o0 (by omega) (by omega) hs
          obtain ⟨t1, t2, t3⟩ := seal_set (h' := g.R + 1) (m' := 1) hd o0 (by omega) (by omega) hs
          have u2 := seal_set2 (h1 := g.R + 3 + 1) (h' := g.R + 5) (m' := 0) hd o0 (by omega) (by omega) (by omega) hs
          refine .late d _ _ _ hd o0 o2 (mkUpd hd (add_ne (by omega)) (fun r' => ?_) s1 s2 s3) k1
            ((dec (Nat.lor (Nat.lor tB a) (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 d) (g.R + 4)))) 0).B d) ?_
            (mkUpd hd ?_ (fun r' => ?_) ?_ ?_ ?_) k2 (mkUpd hd (fun _ _ _ => Iff.rfl) (fun r' => ?_) t1 t2 t3) k3
          · rw [add_eq (by omega), dec_B]
          · intro r'
            rw [dec_B, add_eq (by omega), cs_lor, ca]
            have eh : (dec tB tH).h d = colH9 tH d := rfl
            have em : (dec tB tH).m d = colM9 tH d := rfl
            rw [dec_B, eh, em, o2, o3]
            constructor
            · rintro ((h | h) | h)
              · exact Or.inl h
              · exact Or.inr (Or.inl ⟨h.2.1, by omega, h.2.2.2.1, h.2.2.2.2⟩)
              · exact Or.inr (Or.inr ⟨by omega, h, rfl⟩)
            · rintro (h | h | h)
              · exact Or.inl (Or.inl h)
              · exact Or.inl (Or.inr ⟨rfl, h.1, by omega, h.2.2.1, h.2.2.2⟩)
              · exact Or.inr h.2.1
          · intro d' r' hne
            rw [add_ne (by omega) d' r' hne, cs_lor, ca]
            exact ⟨fun h => h.resolve_right fun h => hne h.1, Or.inl⟩
          · rw [dec_B]
          · exact fun d' hd' => (u2 d' hd').1
          · exact fun d' hd' => (u2 d' hd').2.1
          · exact fun d' hd' => (u2 d' hd').2.2
          · rw [dec_B]

theorem slice_bit {x c i : Nat} (hi : i < 9) : (Nat.land (Nat.shiftRight x (Nat.mul 9 c)) 511).testBit i = x.testBit (9 * c + i) := by
  have e : (511 : Nat) = 2 ^ 9 - 1 := by decide
  rw [testBit_land, testBit_shiftRight, e, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.and_true]; rfl

theorem slice_eq {a b c : Nat} (hb : ∀ i, i < 9 → i ≠ 5 → i ≠ 6 → a.testBit (9 * c + i) = b.testBit (9 * c + i)) :
    colH9 a c = colH9 b c ∧ colM9 a c = colM9 b c := by
  constructor
  · apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_colH9, testBit_colH9]
    by_cases hi : i < 5
    · rw [hb i (by omega) (by omega) (by omega)]
    · rw [decide_eq_false hi]; simp
  · apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_colM9, testBit_colM9]
    by_cases hi : i < 2
    · have := hb (7 + i) (by omega) (by omega) (by omega)
      rw [show 9 * c + 7 + i = 9 * c + (7 + i) by omega, this]
    · rw [decide_eq_false hi]; simp

theorem sliceF {x c : Nat} : Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight x (Nat.mul 9 c)) 511) 5) 3 = colF9 x c := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_colF9, testBit_land, testBit_shiftRight, testBit_3]
  by_cases hi : i < 2
  · rw [slice_bit (by omega), show 9 * c + (5 + i) = 9 * c + 5 + i by omega, Bool.and_comm]
  · rw [decide_eq_false hi]; simp

/-- 封列单调性。 -/
theorem covers_ok {a b : Nat} (h : covers196 a b = true) : SCov (dec196 a) (dec196 b) := by
  unfold covers196 at h
  split at h
  · rename_i h1; rw [beq_t.mp h1]; exact fun c _ => ⟨fun _ => Iff.rfl, rfl, Or.inl rfl, rfl⟩
  · dsimp only at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h0, ⟨⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ := h
    have h0 := beq_t.mp h0
    have key : ∀ c, colCovers196 (state196HFM a) (state196HFM b) c = true →
        colH9 (state196HFM a) c = colH9 (state196HFM b) c ∧ FS (colF9 (state196HFM b) c) (colF9 (state196HFM a) c) ∧
          colM9 (state196HFM a) c = colM9 (state196HFM b) c := by
      intro c h
      unfold colCovers196 at h
      dsimp only at h
      split at h
      · rename_i h1
        have h1 := beq_t.mp h1
        have hb : ∀ i, i < 9 → (state196HFM a).testBit (9 * c + i) = (state196HFM b).testBit (9 * c + i) := by
          intro i hi; rw [← slice_bit hi, h1, slice_bit hi]
        have h2 := slice_eq (fun i hi _ _ => hb i hi)
        refine ⟨h2.1, Or.inl ?_, h2.2⟩
        rw [← sliceF, h1, sliceF]
      · rw [Bool.and_eq_true, Bool.and_eq_true, beq_t, beq_t, beq_t, sliceF, sliceF] at h
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        have h4 := slice_eq (a := state196HFM a) (b := state196HFM b) (c := c) (fun i hi i5 i6 => by
          have h5 := congrArg (fun x => x.testBit i) h3
          rw [testBit_xor, slice_bit hi, slice_bit hi] at h5
          have h6 : (96 : Nat).testBit i = false := by
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 7 ∨ i = 8) with h | h | h | h | h | h | h <;> subst h <;> decide
          rw [h6] at h5
          revert h5
          cases (state196HFM a).testBit (9 * c + i) <;> cases (state196HFM b).testBit (9 * c + i) <;> simp)
        exact ⟨h4.1, Or.inr ⟨h2, h1⟩, h4.2⟩
    intro c hc
    have h1 : colCovers196 (state196HFM a) (state196HFM b) c = true := by
      match c, hc with
      | 0, _ => exact a0
      | 1, _ => exact a1
      | 2, _ => exact a2
      | 3, _ => exact a3
      | 4, _ => exact a4
      | 5, _ => exact a5
      | 6, _ => exact a6
      | _ + 7, h => omega
    obtain ⟨k1, k2, k3⟩ := key c h1
    refine ⟨fun r => ?_, k1, k2, k3⟩
    unfold dec196; rw [dec_B, dec_B, h0]

/-- 一张第一阶段的表里的第 `i` 个状态，或它的左右翻转。 -/
def tabM (t : StateTable196) (i : Nat) (mir : Bool) : Nat :=
  if mir then mirrorState196 (PTree.get196 t.chunkLog t.stateDepth t.stateTree i) else PTree.get196 t.chunkLog t.stateDepth t.stateTree i

theorem getTable_mem : ∀ {l : List StateTable196} {k : Nat} {t : StateTable196}, getTable196 l k = some t → t ∈ l
  | [], _, _, h => by cases h
  | a :: l, k, t, h => by
      unfold getTable196 at h
      split at h
      · cases h; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (getTable_mem h)

/-- 中心对的核查结果：降两行之后的状态同时被本表和某张第一阶段的表盖住。 -/
def PairQ (dag : C12Dag) (low : Nat) : Prop :=
  (∃ i m, i < dag.numNodes ∧ SCov (dec196 (tabM dag.toTable196 i m)) (dec196 low)) ∧
  (∃ t, t ∈ dag.bTables ∧ ∃ i m, i < t.numNodes ∧ SCov (dec196 (tabM t i m)) (dec196 low))

theorem pair_ok12 {oB oH ps1 ps' : Nat} {o3 : Bool} (h : pairF12 dag oB oH o3 ps1 = some ps') :
    o3 = true ∧ ∃ low, lowered196 dag.cfg oB oH = some low ∧ PairQ dag low := by
  unfold pairF12 at h
  split at h
  · cases h
  · rename_i h3
    rw [Bool.not_eq_true', Bool.not_eq_false] at h3
    refine ⟨h3, ?_⟩
    split at h
    · cases h
    · rename_i low hl
      dsimp only at h
      split at h
      · cases h
      · rename_i hi
        generalize hs : (if Nat.beq (Nat.land ps1 1) 1 then
          mirrorState196 (PTree.get196 dag.chunkLog dag.stateDepth dag.stateTree (Nat.land (Nat.shiftRight ps1 1) mask26))
          else PTree.get196 dag.chunkLog dag.stateDepth dag.stateTree (Nat.land (Nat.shiftRight ps1 1) mask26)) = sup at h
        split at h
        · rename_i hq
          rw [Bool.and_eq_true] at hq
          obtain ⟨q1, q2⟩ := hq
          have q1 := covers_ok q1
          rw [← hs] at q1
          refine ⟨low, hl, ⟨_, Nat.beq (Nat.land ps1 1) 1, Nat.lt_of_not_le fun h => hi (ble_t.mpr h), q1⟩, ?_⟩
          unfold checkTableCovers196 at q2
          split at q2
          · cases q2
          · rename_i t ht
            split at q2
            · cases q2
            · rename_i hj
              exact ⟨t, getTable_mem ht, _, _, Nat.lt_of_not_le fun h => hj (ble_t.mpr h), covers_ok q2⟩
        · cases h

/-- **黑的应手检查通过 ⇒ 普通应手，或中心对。** -/
theorem reply_ok12 (H : RH12 g dag limit tB tH fresh) {chg o3 : Bool} {oB oH ps ps' : Nat}
    (h : checkReply12 dag limit chg oB oH o3 tB tH fresh ps = some ps') :
    Reply g (QD12 g dag) (dec tB tH) fresh ∨ (o3 = true ∧ ∃ low, lowered196 dag.cfg oB oH = some low ∧ PairQ dag low) := by
  rw [reply_eq12] at h
  unfold replyF12 at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · rename_i ho
        simp only [Bool.or_eq_true, not_or, ble_t, Bool.not_eq_true', Bool.not_eq_false] at ho
        have hd := Nat.lt_of_not_le ho.1
        obtain ⟨o1, o2, o3, o4⟩ := open_ok12 H.c H.t hd ho.2
        split at h
        · cases h
        · rename_i hv
          exact Or.inl (.imm _ o1 (vNow12 H.c H.t.bd hd hv o2).2.2)
    · split at h
      · exact Or.inr (pair_ok12 h)
      · split at h
        · rename_i hr
          exact Or.inl (drop_ok12 H (ble_t.mp hr) h)
        · rename_i hr1
          split at h
          · rename_i hr
            have hr : Nat.land ps 31 + 1 ≤ 14 := ble_t.mp hr
            exact Or.inl (flip_ok12 H (by show Nat.land ps 31 - 7 < 7; omega) h)
          · split at h
            · rename_i hr
              have hr : Nat.land ps 31 + 1 ≤ 21 := ble_t.mp hr
              exact Or.inl (late_ok12 H (by show Nat.land ps 31 - 14 < 7; omega) h)
            · cases h

end C4W7.Block
