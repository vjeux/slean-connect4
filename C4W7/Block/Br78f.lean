import C4W7.Block.Br78e

/-!
# 接检查器（六）：转移、封列、子状态 (`C4W7.Block.Br78f`)
-/

namespace C4W7.Block

open C4W7 C4W7.PackTree C4W7.Check78Core

variable {g : BCfg} {cfg : C78Cfg} {B x : Nat}

/-- 封列只把一些开放列改成封列。 -/
theorem seal_ok : ∀ {x mask x' : Nat}, applySealMask9 x mask = some x' → ∀ c, c < 7 →
    colH9 x' c = colH9 x c ∧ colM9 x' c = colM9 x c ∧ FS (colF9 x c) (colF9 x' c) := by
  intro x mask x' h
  unfold applySealMask9 at h
  split at h
  · cases h; exact fun c _ => ⟨rfl, rfl, Or.inl rfl⟩
  · have go : ∀ (n cur rem : Nat), n ≤ 7 → applySealMask9.go n cur rem = some x' →
        (∀ c, c < 7 → colH9 cur c = colH9 x c ∧ colM9 cur c = colM9 x c ∧ FS (colF9 x c) (colF9 cur c)) →
        ∀ c, c < 7 → colH9 x' c = colH9 x c ∧ colM9 x' c = colM9 x c ∧ FS (colF9 x c) (colF9 x' c) := by
      intro n
      induction n with
      | zero => intro cur rem _ h hI; unfold applySealMask9.go at h; cases h; exact hI
      | succ n ih =>
        intro cur rem hn h hI
        unfold applySealMask9.go at h
        split at h
        · dsimp only at h
          split at h
          · rename_i hf
            refine ih _ _ (by omega) h fun c hc => ?_
            have e : Nat.sub 6 n = 6 - n := rfl
            rw [e] at hf ⊢
            have hf := beq_t.mp hf
            obtain ⟨i1, i2, i3⟩ := hI c hc
            rw [colH9_set (colH9_lt _ _) (by omega) (colM9_lt _ _), colM9_set (colH9_lt _ _) (by omega) (colM9_lt _ _),
              colF9_set (colH9_lt _ _) (by omega) (colM9_lt _ _)]
            by_cases hcc : c = 6 - n
            · subst hcc
              rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
              refine ⟨i1, i2, Or.inr ⟨?_, rfl⟩⟩
              rcases i3 with i3 | i3
              · rw [← i3]; exact hf
              · exact i3.1
            · rw [ite_eq_right hcc, ite_eq_right hcc, ite_eq_right hcc]; exact ⟨i1, i2, i3⟩
          · cases h
        · exact ih _ _ (by omega) h hI
    exact go 7 x mask (by omega) h fun c _ => ⟨rfl, rfl, Or.inl rfl⟩

theorem mkUpd {tB tH uB uH c h' f' m' : Nat} {PB : Nat → Prop} (hc : c < 7)
    (hB : ∀ d r, d ≠ c → (Cs uB d r ↔ Cs tB d r)) (hBc : ∀ r, Cs uB c r ↔ PB r)
    (hh : ∀ d, d < 7 → colH9 uH d = if d = c then h' else colH9 tH d)
    (hf : ∀ d, d < 7 → FS (if d = c then f' else colF9 tH d) (colF9 uH d))
    (hm : ∀ d, d < 7 → colM9 uH d = if d = c then m' else colM9 tH d) :
    ColUpd (dec tB tH) (dec uB uH) c PB h' f' m' where
  oB d _ hne r := by rw [dec_B, dec_B]; exact hB d r hne
  oh d hd hne := by have := hh d hd; rw [ite_eq_right hne] at this; exact this
  of d hd hne := by have := hf d hd; rw [ite_eq_right hne] at this; exact this
  om d hd hne := by have := hm d hd; rw [ite_eq_right hne] at this; exact this
  B r := by rw [dec_B]; exact hBc r
  h := by have := hh c hc; rw [ite_eq_left rfl] at this; exact this
  f := by have := hf c hc; rw [ite_eq_left rfl] at this; exact this
  m := by have := hm c hc; rw [ite_eq_left rfl] at this; exact this

theorem set_seal {tH c h' f' m' mask uH : Nat} (hh : h' < 32) (hf : f' < 4) (hm : m' < 4)
    (h : applySealMask9 (setColHFM tH c h' f' m') mask = some uH) :
    (∀ d, d < 7 → colH9 uH d = if d = c then h' else colH9 tH d) ∧
    (∀ d, d < 7 → FS (if d = c then f' else colF9 tH d) (colF9 uH d)) ∧
    (∀ d, d < 7 → colM9 uH d = if d = c then m' else colM9 tH d) := by
  refine ⟨fun d hd => ?_, fun d hd => ?_, fun d hd => ?_⟩
  · rw [(seal_ok h d hd).1, colH9_set hh hf hm]
  · have := (seal_ok h d hd).2.2; rw [colF9_set hh hf hm] at this; exact this
  · rw [(seal_ok h d hd).2.1, colM9_set hh hf hm]

theorem seal_set {tH bH c h' m' mask : Nat} (hc : c < 7) (h0 : colF9 tH c = 0) (hh : h' < 32) (hm : m' < 4)
    (h : applySealMask9 tH mask = some bH) :
    (∀ d, d < 7 → colH9 (setColHFM bH c h' (colF9 bH c) m') d = if d = c then h' else colH9 tH d) ∧
    (∀ d, d < 7 → FS (if d = c then 0 else colF9 tH d) (colF9 (setColHFM bH c h' (colF9 bH c) m') d)) ∧
    (∀ d, d < 7 → colM9 (setColHFM bH c h' (colF9 bH c) m') d = if d = c then m' else colM9 tH d) := by
  have hf := colF9_lt bH c
  refine ⟨fun d hd => ?_, fun d hd => ?_, fun d hd => ?_⟩
  · rw [colH9_set hh hf hm, (seal_ok h d hd).1]
  · rw [colF9_set hh hf hm]
    by_cases hdc : d = c
    · subst hdc
      rw [ite_eq_left rfl, ite_eq_left rfl]
      have := (seal_ok h d hd).2.2; rw [h0] at this; exact this
    · rw [ite_eq_right hdc, ite_eq_right hdc]; exact (seal_ok h d hd).2.2
  · rw [colM9_set hh hf hm, (seal_ok h d hd).2.1]

/-- 把一列爬到 `last`。 -/
theorem climb_spec {R c last : Nat} (hl : colH9 x c ≤ last) (h17 : last ≤ 17) (h7 : c < 7) :
    ∃ a, climbCol19 R B x c last = (Nat.lor B a, setColHFM x c (last + 1) (colF9 x c) (colM9 x c)) ∧ Bd a ∧
      ∀ c' r, Cs a c' r ↔ c' = c ∧ colH9 x c < r ∧ r ≤ last ∧ (r - colH9 x c) % 2 = 1 ∧ ¬ (colM9 x c ≠ 0 ∧ R ≤ r ∧ r < R + 4) := by
  unfold climbCol19
  dsimp only
  have e : Nat.add last 1 = last + 1 := rfl
  have e4 : Nat.add R 4 = R + 4 := rfl
  rw [e, e4, ite_eq_right (fun h => by have := ble_t.mp h; omega)]
  refine ⟨_, rfl, ?_⟩
  generalize hs : (if Nat.beq (colM9 x c) 0 then rangeMask (colH9 x c) (last + 1)
    else Nat.sub (rangeMask (colH9 x c) (last + 1)) (Nat.land (rangeMask (colH9 x c) (last + 1)) (rangeMask R (R + 4)))) = sp
  have hsp : ∀ r, sp.testBit r = true ↔ colH9 x c ≤ r ∧ r ≤ last ∧ ¬ (colM9 x c ≠ 0 ∧ R ≤ r ∧ r < R + 4) := by
    intro r
    subst hs
    by_cases hm : colM9 x c = 0
    · rw [ite_eq_left (beq_t.mpr hm), testBit_rangeMask, decide_eq_true_iff]; omega
    · rw [ite_eq_right (fun h => hm (beq_t.mp h)), testBit_sub_land, testBit_rangeMask, testBit_rangeMask, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_iff, decide_eq_false_iff_not]; omega
  have hlow : Low19 (Nat.land (if isOddN (colH9 x c) then evenColMask else oddColMask) sp) :=
    low_land' fun i hi => by have := (hsp i).mp hi; omega
  have hcs : ∀ c' r, Cs (Nat.shiftLeft (Nat.land (if isOddN (colH9 x c) then evenColMask else oddColMask) sp) (Nat.mul 19 c)) c' r ↔
      c' = c ∧ colH9 x c < r ∧ r ≤ last ∧ (r - colH9 x c) % 2 = 1 ∧ ¬ (colM9 x c ≠ 0 ∧ R ≤ r ∧ r < R + 4) := by
    intro c' r
    rw [cs_col hlow, testBit_land, Bool.and_eq_true, hsp]
    cases ho : isOddN (colH9 x c)
    · have := odd_f.mp ho
      simp only [Bool.false_eq_true, ite_false]
      rw [testBit_oddColMask, decide_eq_true_iff]
      constructor
      · rintro ⟨a, b, d, e, f⟩; exact ⟨a, by omega, e, by omega, f⟩
      · rintro ⟨a, b, d, e, f⟩; exact ⟨a, by omega, by omega, d, f⟩
    · have := odd_t.mp ho
      simp only [ite_true]
      rw [testBit_evenColMask, decide_eq_true_iff]
      constructor
      · rintro ⟨a, b, d, e, f⟩; exact ⟨a, by omega, e, by omega, f⟩
      · rintro ⟨a, b, d, e, f⟩; exact ⟨a, by omega, by omega, d, f⟩
  refine ⟨?_, hcs⟩
  intro p hp
  rw [testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff, testBit_land, Bool.and_eq_true] at hp
  have h1 := (hsp _).mp hp.2.2
  have e : Nat.mul 19 c = 19 * c := rfl
  rw [e] at hp h1; omega

/-! ## 黑已成四 -/

theorem realFour_bad (hc : CfgR g cfg) (hB : Bd B) (h : realFourState78 cfg B (earlyF cfg B (colH9 x)) = true) : BadB g (dec B x) := by
  have hR := hc.R12
  have up : Four (fun c r => (c < 7 ∧ Cs B c r ∧ ¬ Early g ((dec B x).B c) (colH9 x c) r)) → BadB g (dec B x) := by
    intro h2
    rcases four_split0 g.R h2 with h4 | h4
    · exact Or.inl (h4.mono fun c' r' _ h => Or.inl ⟨dec_B.mpr h.1.2.1, h.2⟩)
    · exact Or.inr (h4.mono fun c' r' _ h => Or.inl ⟨dec_B.mpr h.1.2.1, h.2, h.1.2.2⟩)
  unfold realFourState78 at h
  split at h
  · rename_i h0
    refine up ((four_true hB h).mono fun c r h7 h => ⟨h7, h, fun h' => ?_⟩)
    have := early_of hc h7 h'
    rw [beq_t.mp h0] at this; exact cs_zero this
  · dsimp only at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · refine Or.inl ((four_true (bd_land hB) h).mono fun c r h7 h => ?_)
      obtain ⟨a, b⟩ := cs_land.mp h
      rw [hc.R] at b
      have b := (cs_rows (by show g.R + 4 ≤ 19; omega)).mp b
      have : r < g.R + 4 := b.2.2
      exact Or.inl ⟨dec_B.mpr a, by omega⟩
    · refine up ((four_true (bd_noearly hc hB) h).mono fun c r h7 h => ?_)
      have := cs_noearly hc h
      exact ⟨h7, this.1, fun h => this.2 (early_of hc h7 h)⟩

/-! ## 子状态 -/

/-- 表里第 `i` 个状态。 -/
def tabS (cl d : Nat) (t : PTree) (i : Nat) : ASt := dec196 (PTree.get196 cl d t i)

/-- 状态在表里（可以左右翻转），或者黑已经成四。 -/
def QT (g : BCfg) (cl d : Nat) (t : PTree) (n : Nat) (u : ASt) : Prop :=
  BadB g u ∨ ∃ i, i < n ∧ (SEq (tabS cl d t i) u ∨ SEq (tabS cl d t i) (mirS u))

theorem bd133' {B : Nat} (h : Bd B) : ∀ i, 133 ≤ i → B.testBit i = false := fun _ => bd_133 h

theorem child_ok {dag : C78Dag} {limit cB cH ps ps' : Nat} (hl : limit ≤ dag.numNodes) (hB : Bd cB)
    (h : checkChild196 dag limit cB cH ps = some ps') : QT g dag.chunkLog dag.stateDepth dag.stateTree dag.numNodes (dec cB cH) := by
  unfold checkChild196 at h
  simp only [forceN_eq] at h
  generalize he : (if Nat.beq (Nat.land ps 1) 1 then mirrorState196 (packState196 cB cH) else packState196 cB cH) = em at h
  split at h
  · rename_i h1
    rw [Bool.and_eq_true, ble_t, beq_t] at h1
    obtain ⟨h1, h2⟩ := h1
    have h1 : Nat.land (Nat.shiftRight ps 1) mask26 + 1 ≤ limit := h1
    refine Or.inr ⟨Nat.land (Nat.shiftRight ps 1) mask26, by omega, ?_⟩
    unfold tabS
    rw [h2, ← he]
    split
    · exact Or.inr ((dec_mirror _).trans (dec_pack (bd133' hB)).mir)
    · exact Or.inl (dec_pack (bd133' hB))
  · cases h

theorem four_or_child {dag : C78Dag} (hc : CfgR g dag.cfg) {limit cB cH ps ps' : Nat} (hl : limit ≤ dag.numNodes) (hB : Bd cB)
    (h : (if realFourOfState78 dag.cfg cB cH then some ps else checkChild196 dag limit cB cH ps) = some ps') :
    QT g dag.chunkLog dag.stateDepth dag.stateTree dag.numNodes (dec cB cH) := by
  split at h
  · rename_i h1; exact Or.inl (realFour_bad hc hB h1)
  · exact child_ok hl hB h

/-- 白动过之后的状态满足的条件。 -/
structure TV (g : BCfg) (cfg : C78Cfg) (tB tH fr0 : Nat) : Prop where
  bd : Bd tB
  hT : ∀ d, d < 7 → colH9 tH d ≤ g.T
  sh : ∀ d, d < 7 → colF9 tH d = 0 → colH9 tH d ≤ g.R ∨ g.R + 5 ≤ colH9 tH d ∨ ibF cfg tB tH d = true
  m2 : ∀ d, d < 7 → 2 ≤ colM9 tH d → g.R + 2 ≤ colH9 tH d
  fr : fr0 < 7 → colH9 tH fr0 = g.R

theorem ib_R (hc : CfgR g cfg) {tB tH d : Nat} (hf : colF9 tH d = 0) (hh : colH9 tH d = g.R) : ibF cfg tB tH d = true := by
  unfold ibF inBlock78
  rw [hf, hh, hc.R, ite_eq_right (by decide)]
  dsimp only
  rw [ite_eq_left (beq_t.mpr rfl)]

theorem TV.inb {tB tH fr0 : Nat} (hc : CfgR g cfg) (hT : TV g cfg tB tH fr0) {d : Nat} (hd : d < 7) (hf : colF9 tH d = 0) :
    InB g.R (colH9 tH d) ↔ ibF cfg tB tH d = true := by
  constructor
  · intro h
    rcases hT.sh d hd hf with a | a | a
    · refine ib_R hc hf ?_; unfold InB at h; omega
    · unfold InB at h; omega
    · exact a
  · intro h; exact (ib_ok hc h).2

/-- `checkReply78` 里的 `isOpenT`。 -/
def openF (cfg : C78Cfg) (tB tH fresh d : Nat) : Bool :=
  Nat.beq (colF9 tH d) 0 && Nat.ble (Nat.add (colH9 tH d) 1) cfg.T && (!ibF cfg tB tH d || Nat.beq d fresh)

theorem open_ok {tB tH fresh : Nat} (hc : CfgR g cfg) (hC : g.CAP = g.T) (hT : TV g cfg tB tH fresh) {d : Nat} (hd : d < 7)
    (h : openF cfg tB tH fresh d = true) :
    OpenT g (dec tB tH) d fresh ∧ (colH9 tH d ≤ g.R ∨ g.R + 4 ≤ colH9 tH d) ∧ colH9 tH d < g.T ∧ colF9 tH d = 0 := by
  unfold openF at h
  rw [Bool.and_eq_true, Bool.and_eq_true, beq_t, ble_t, Bool.or_eq_true, Bool.not_eq_true', beq_t, hc.T] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h2 : colH9 tH d + 1 ≤ g.T := h2
  refine ⟨⟨hd, h1, h3.imp (fun h => ?_) id, Or.inl ?_⟩, ?_, by omega, h1⟩
  · intro hb
    rw [(hT.inb hc hd h1).mp hb] at h; cases h
  · show colH9 tH d < g.CAP; omega
  · rcases h3 with h3 | h3
    · rcases hT.sh d hd h1 with a | a | a
      · exact Or.inl a
      · exact Or.inr (by omega)
      · rw [a] at h3; cases h3
    · subst h3; exact Or.inl (Nat.le_of_eq (hT.fr hd))

/-! ## `checkReply78` 的函数式写法 -/

section
variable (dag : C78Dag) (limit tB tH fresh : Nat)

def dropF (sealM r ps2 : Nat) : Option Nat :=
  if !openF dag.cfg tB tH fresh r then none
  else
    match applySealMask9 (setColHFM tH r (Nat.add (colH9 tH r) 1) 0 (colM9 tH r)) sealM with
    | none => none
    | some sHFM => checkChild196 dag limit (Nat.lor tB (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 r) (colH9 tH r)))) sHFM ps2

def flipF (sealM d ps2 : Nat) : Option Nat :=
  if openF dag.cfg tB tH fresh d || !live78 dag.cfg.T (colH9 tH d) (colF9 tH d) || !isOddN (colH9 tH d) ||
     !(Nat.beq (colF9 tH d) 3 || ibF dag.cfg tB tH d) then none
  else
    match applySealMask9 (setColHFM tH d (colH9 tH d) 2 (colM9 tH d)) sealM with
    | none => none
    | some sHFM => checkChild196 dag limit tB sHFM ps2

def fourChild (cB cH ps : Nat) : Option Nat :=
  if realFourOfState78 dag.cfg cB cH then some ps else checkChild196 dag limit cB cH ps

def lateF (sealM d ps2 : Nat) : Option Nat :=
  let R := dag.cfg.R
  if openF dag.cfg tB tH fresh d || !ibF dag.cfg tB tH d || !(Nat.beq (colH9 tH d) R) || !(Nat.beq (colM9 tH d) 0) then none
  else
    match applySealMask9 tH sealM with
    | none => none
    | some bH =>
        match fourChild dag limit (Nat.lor tB (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 d) R))) (setColHFM bH d (Nat.add R 1) (colF9 bH d) 0) ps2 with
        | none => none
        | some ps3 =>
            let q := climbCol19 R tB bH d (Nat.add R 3)
            match fourChild dag limit (Nat.lor q.1 (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 d) (Nat.add R 4))))
                (setColHFM q.2 d (Nat.add R 5) (colF9 bH d) 0) ps3 with
            | none => none
            | some ps4 => checkChild196 dag limit tB (setColHFM bH d (Nat.add R 1) (colF9 bH d) 1) ps4

def freeF (sealM d ps2 : Nat) : Option Nat :=
  let R := dag.cfg.R
  let md := colM9 tH d
  if openF dag.cfg tB tH fresh d || !ibF dag.cfg tB tH d || !(Nat.beq (colH9 tH d) (Nat.add R 1)) then none
  else
    match applySealMask9 tH sealM with
    | none => none
    | some bH =>
        match (if !(Nat.beq md 0) then some ps2 else
          fourChild dag limit (Nat.lor tB (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 d) (Nat.add R 1)))) (setColHFM bH d (Nat.add R 2) (colF9 bH d) 0) ps2) with
        | none => none
        | some ps3 =>
            let q := climbCol19 R tB bH d (Nat.add R 4)
            match fourChild dag limit (Nat.lor q.1 (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 d) (Nat.add R 5))))
                (setColHFM q.2 d (Nat.add R 6) (colF9 bH d) md) ps3 with
            | none => none
            | some ps4 => checkChild196 dag limit (Nat.sub tB (Nat.land tB (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 d) R))))
                (setColHFM bH d (Nat.add R 2) (colF9 bH d) (Nat.lor md 2)) ps4

def replyF (chg : Bool) (earlyIn ps : Nat) : Option Nat :=
  let cfg := dag.cfg
  let tEarly := if !chg then earlyIn else earlyF cfg tB (colH9 tH)
  if chg && realFourState78 cfg tB tEarly then none
  else
    let r := Nat.land ps 31
    let ps1 := Nat.shiftRight ps 5
    if Nat.beq r 31 then
      let d := Nat.land ps1 7
      if Nat.ble 7 d || !openF cfg tB tH fresh d then none
      else
        match verifyBlackCell78 cfg tB tEarly tH (anyMixInHFM tH || !(Nat.beq tEarly 0)) true d (colH9 tH d) (Nat.shiftRight ps1 3) with
        | none => none
        | some (_, ps3) => some ps3
    else
      let sealM := Nat.land ps1 127
      let ps2 := Nat.shiftRight ps1 7
      if Nat.ble (Nat.add r 1) 7 then dropF dag limit tB tH fresh sealM r ps2
      else if Nat.ble (Nat.add r 1) 14 then flipF dag limit tB tH fresh sealM (Nat.sub r 7) ps2
      else if Nat.ble (Nat.add r 1) 21 then lateF dag limit tB tH fresh sealM (Nat.sub r 14) ps2
      else if cfg.hasFreeInBlock && Nat.ble (Nat.add r 1) 28 then freeF dag limit tB tH fresh sealM (Nat.sub r 21) ps2
      else none

theorem reply_eq (chg : Bool) (earlyIn ps : Nat) :
    checkReply78 dag limit chg earlyIn tB tH fresh ps = replyF dag limit tB tH fresh chg earlyIn ps := by
  unfold checkReply78
  simp only [forceN_eq]
  rfl

end

end C4W7.Block
