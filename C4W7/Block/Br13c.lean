import C4W7.Block.Pair13

/-!
# 接 `check13`（三）：175 位状态、封列、黑的应手 (`C4W7.Block.Br13c`)
-/

namespace C4W7.Block

open C4W7 C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core
open C4W7.Check5Core (colH colF setColHF packState175 stateB stateHF isLive5 isSealed5 nextCellCol19 mirrorState175
  applySealMask boardMask19Fast mask42)

variable {B x : Nat}

theorem testBit_mask42 (i : Nat) : mask42.testBit i = decide (i < 42) := testBit_mask_pow2 mask42 42 i rfl

/-! ## 打包与翻转 -/

/-- 175 位状态的解码。 -/
def dec175 (x : Nat) : ASt := dec13 (stateB x) (stateHF x)

theorem dec_pack13 (h : ∀ i, 133 ≤ i → B.testBit i = false) : SEq (dec175 (packState175 B x)) (dec13 B x) := by
  have hB : ∀ c r, c < 7 → (Cs (stateB (packState175 B x)) c r ↔ Cs B c r) := by
    intro c r hc
    have e : stateB (packState175 B x) = Nat.land (Nat.lor B (Nat.shiftLeft x 133)) mask133 := rfl
    rw [e]
    unfold Cs
    rw [testBit_land, testBit_mask133, testBit_lor, testBit_shiftLeft]
    constructor
    · rintro ⟨hr, h1⟩
      rw [decide_eq_false (by omega : ¬ 133 ≤ 19 * c + r)] at h1
      simp at h1; exact ⟨hr, h1.1⟩
    · rintro ⟨hr, h1⟩
      rw [h1, decide_eq_true (by omega : 19 * c + r < 133)]; exact ⟨hr, rfl⟩
  have hx : ∀ i, i < 42 → (stateHF (packState175 B x)).testBit i = x.testBit i := by
    intro i hi
    unfold stateHF packState175
    rw [testBit_land, testBit_mask42, testBit_shiftRight, testBit_lor, testBit_shiftLeft, h (133 + i) (by omega),
      decide_eq_true hi, decide_eq_true (by omega : 133 ≤ 133 + i)]
    have e : 133 + i - 133 = i := by omega
    rw [e]; simp
  intro c hc
  refine ⟨fun r => ?_, ?_, ?_, rfl⟩
  · unfold dec175; rw [dec13_B, dec13_B]; exact hB c r hc
  · show colH _ c = colH _ c
    apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_colH, testBit_colH]
    by_cases hi : i < 4
    · rw [hx _ (by omega)]
    · rw [decide_eq_false hi]; rfl
  · show colF _ c = colF _ c
    apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_colF, testBit_colF]
    by_cases hi : i < 2
    · rw [hx _ (by omega)]
    · rw [decide_eq_false hi]; rfl

theorem mirrorHF_or7 (x : Nat) : Check5Core.mirrorHF x =
    or7 fun i => Nat.shiftLeft (Nat.land (Nat.shiftRight x (Nat.mul 6 (6 - i))) 63) (Nat.mul 6 i) := rfl

theorem testBit_mirrorHF {c j : Nat} (hc : c < 7) (hj : j < 6) :
    (Check5Core.mirrorHF x).testBit (6 * c + j) = x.testBit (6 * (6 - c) + j) := by
  have key : ∀ i, i < 7 → (Nat.shiftLeft (Nat.land (Nat.shiftRight x (Nat.mul 6 (6 - i))) 63) (Nat.mul 6 i)).testBit (6 * c + j) =
      (decide (i = c) && x.testBit (6 * (6 - c) + j)) := by
    intro i hi
    rw [testBit_shiftLeft, testBit_land, testBit_63, testBit_shiftRight]
    have e : Nat.mul 6 i = 6 * i := rfl
    have e2 : Nat.mul 6 (6 - i) = 6 * (6 - i) := rfl
    rw [e, e2]
    by_cases h : i = c
    · subst h
      have e3 : 6 * i + j - 6 * i = j := by omega
      rw [decide_eq_true (by omega : 6 * i ≤ 6 * i + j), e3, decide_eq_true hj]; simp
    · rw [decide_eq_false h]
      by_cases h1 : 6 * i ≤ 6 * c + j
      · rw [decide_eq_false (by omega : ¬ 6 * c + j - 6 * i < 6)]; simp
      · rw [decide_eq_false h1]; simp
  cases hb : x.testBit (6 * (6 - c) + j)
  · cases hm : (Check5Core.mirrorHF x).testBit (6 * c + j)
    · rfl
    · rw [mirrorHF_or7] at hm
      obtain ⟨i, hi, h1⟩ := or7_testBit.mp hm
      rw [key i hi, hb] at h1; simp at h1
  · rw [mirrorHF_or7]
    refine or7_testBit.mpr ⟨c, hc, ?_⟩
    rw [key c hc, hb]; simp

theorem dec_mirror13 (x : Nat) : SEq (dec175 (mirrorState175 x)) (mirS (dec175 x)) := by
  have e0 : mirrorState175 x = packState175 (mirrorB19 (stateB x)) (Check5Core.mirrorHF (stateHF x)) := rfl
  have hbd : ∀ i, 133 ≤ i → (mirrorB19 (stateB x)).testBit i = false := by
    intro p hp
    cases hb : (mirrorB19 (stateB x)).testBit p
    · rfl
    · exfalso
      rw [mirrorB_or7] at hb
      obtain ⟨i, hi, h1⟩ := or7_testBit.mp hb
      rw [testBit_shiftLeft, testBit_land, testBit_mask19] at h1
      have e : Nat.mul 19 i = 19 * i := rfl
      rw [e] at h1
      simp only [Bool.and_eq_true, decide_eq_true_iff] at h1
      omega
  rw [e0]
  refine SEq.trans (dec_pack13 hbd) ?_
  intro c hc
  refine ⟨fun r => ?_, ?_, ?_, rfl⟩
  · rw [dec13_B, cs_mirrorB]
    have e : ((mirS (dec175 x)).B c r = 1) = ((dec13 (stateB x) (stateHF x)).B (6 - c) r = 1) := rfl
    rw [e, dec13_B]; exact ⟨fun h => h.2, fun h => ⟨hc, h⟩⟩
  · show colH _ c = colH _ (6 - c)
    apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_colH, testBit_colH]
    by_cases hi : i < 4
    · rw [testBit_mirrorHF hc (by omega)]
    · rw [decide_eq_false hi]; rfl
  · show colF _ c = colF _ (6 - c)
    apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_colF, testBit_colF]
    by_cases hi : i < 2
    · have := @testBit_mirrorHF (stateHF x) c (4 + i) hc (by omega)
      rw [Nat.add_assoc, this, ← Nat.add_assoc]
    · rw [decide_eq_false hi]; rfl

/-! ## 表里的状态 -/

def tab13 (dag : C13Dag) (i : Nat) : ASt := dec175 (PTree.get175 dag.chunkLog dag.stateDepth dag.stateTree i)

def Q13 (dag : C13Dag) (u : ASt) : Prop :=
  BadB g13 u ∨ ∃ i, i < dag.numNodes ∧ (SEq (tab13 dag i) u ∨ SEq (tab13 dag i) (mirS u))

/-! ## 封列与更新 -/

theorem seal_ok13 : ∀ {x mask x' : Nat}, applySealMask x mask = some x' → ∀ c, c < 7 →
    colH x' c = colH x c ∧ FS (colF x c) (colF x' c) := by
  intro x mask x' h
  unfold applySealMask at h
  split at h
  · cases h; exact fun c _ => ⟨rfl, Or.inl rfl⟩
  · have go : ∀ (n cur rem : Nat), n ≤ 7 → applySealMask.go n cur rem = some x' →
        (∀ c, c < 7 → colH cur c = colH x c ∧ FS (colF x c) (colF cur c)) →
        ∀ c, c < 7 → colH x' c = colH x c ∧ FS (colF x c) (colF x' c) := by
      intro n
      induction n with
      | zero => intro cur rem _ h hI; unfold applySealMask.go at h; cases h; exact hI
      | succ n ih =>
        intro cur rem hn h hI
        unfold applySealMask.go at h
        split at h
        · dsimp only at h
          split at h
          · rename_i hf
            refine ih _ _ (by omega) h fun c hc => ?_
            have e : Nat.sub 6 n = 6 - n := rfl
            rw [e] at hf ⊢
            have hf := beq_t.mp hf
            obtain ⟨i1, i3⟩ := hI c hc
            rw [colH_set (colH_lt _ _) (by omega), colF_set (colH_lt _ _) (by omega)]
            by_cases hcc : c = 6 - n
            · subst hcc
              rw [ite_eq_left rfl, ite_eq_left rfl]
              refine ⟨i1, Or.inr ⟨?_, rfl⟩⟩
              rcases i3 with i3 | i3
              · rw [← i3]; exact hf
              · exact i3.1
            · rw [ite_eq_right hcc, ite_eq_right hcc]; exact ⟨i1, i3⟩
          · cases h
        · exact ih _ _ (by omega) h hI
    exact go 7 x mask (by omega) h fun c _ => ⟨rfl, Or.inl rfl⟩

theorem mkUpd13 {tB tH uB uH c h' f' : Nat} {PB : Nat → Prop} (hc : c < 7)
    (hB : ∀ d r, d ≠ c → (Cs uB d r ↔ Cs tB d r)) (hBc : ∀ r, Cs uB c r ↔ PB r)
    (hh : ∀ d, d < 7 → colH uH d = if d = c then h' else colH tH d)
    (hf : ∀ d, d < 7 → FS (if d = c then f' else colF tH d) (colF uH d)) :
    ColUpd (dec13 tB tH) (dec13 uB uH) c PB h' f' 0 where
  oB d _ hne r := by rw [dec13_B, dec13_B]; exact hB d r hne
  oh d hd hne := by have := hh d hd; rw [ite_eq_right hne] at this; exact this
  of d hd hne := by have := hf d hd; rw [ite_eq_right hne] at this; exact this
  om _ _ _ := rfl
  B r := by rw [dec13_B]; exact hBc r
  h := by have := hh c hc; rw [ite_eq_left rfl] at this; exact this
  f := by have := hf c hc; rw [ite_eq_left rfl] at this; exact this
  m := rfl

theorem set_seal13 {tH c h' f' mask uH : Nat} (hh : h' < 16) (hf : f' < 4) (h : applySealMask (setColHF tH c h' f') mask = some uH) :
    (∀ d, d < 7 → colH uH d = if d = c then h' else colH tH d) ∧
    (∀ d, d < 7 → FS (if d = c then f' else colF tH d) (colF uH d)) := by
  refine ⟨fun d hd => ?_, fun d hd => ?_⟩
  · rw [(seal_ok13 h d hd).1, colH_set hh hf]
  · have := (seal_ok13 h d hd).2; rw [colF_set hh hf] at this; exact this

/-! ## 黑的应手 -/

/-- 白动过之后的状态满足的条件。 -/
structure TV13 (tB tH fr0 : Nat) : Prop where
  bd : Bd tB
  hT : ∀ d, d < 7 → colH tH d ≤ 13
  fr : fr0 < 7 → colH tH fr0 = 12

/-- 中心对的核查结果。 -/
def PairQ13 (dag : C13Dag) (low : Nat) : Prop :=
  (∃ t, t ∈ dag.aTables ∧ ∃ i m, i < t.numNodes ∧ SCov (dec196 (tabM t i m)) (dec196 low)) ∧
  (∃ t, t ∈ dag.bTables ∧ ∃ i m, i < t.numNodes ∧ SCov (dec196 (tabM t i m)) (dec196 low))

theorem table_cov {ts : List StateTable196} {k i : Nat} {m : Bool} {low : Nat} (h : checkTableCovers196 ts k i m low = true) :
    ∃ t, t ∈ ts ∧ ∃ i m, i < t.numNodes ∧ SCov (dec196 (tabM t i m)) (dec196 low) := by
  unfold checkTableCovers196 at h
  split at h
  · cases h
  · rename_i t ht
    split at h
    · cases h
    · rename_i hj
      exact ⟨t, getTable_mem ht, _, _, Nat.lt_of_not_le fun h => hj (ble_t.mpr h), covers_ok h⟩

theorem open_ok13 {tB tH fresh d : Nat} (hT : TV13 tB tH fresh) (hd : d < 7)
    (h : (Nat.beq (colF tH d) 0 && (Nat.ble (Nat.add (colH tH d) 1) 12 || Nat.beq d fresh)) = true) :
    OpenT g13 (dec13 tB tH) d fresh ∧ colH tH d ≤ 12 := by
  rw [Bool.and_eq_true, beq_t, Bool.or_eq_true, ble_t, beq_t] at h
  obtain ⟨h1, h2⟩ := h
  have hb : colH tH d ≤ 12 := by
    rcases h2 with h2 | h2
    · have h2 : colH tH d + 1 ≤ 12 := h2; omega
    · subst h2; exact Nat.le_of_eq (hT.fr hd)
  refine ⟨⟨hd, h1, Or.inl (nib13 (h := colH tH d) (by omega)), ?_⟩, hb⟩
  rcases h2 with h2 | h2
  · exact Or.inl h2
  · exact Or.inr ⟨rfl, h2, hb⟩

theorem child_ok13 {dag : C13Dag} {limit cB cH i : Nat} {mir : Bool} (hl : limit ≤ dag.numNodes) (hB : Bd cB)
    (h : (Nat.ble (Nat.add i 1) limit && Nat.beq (PTree.get175 dag.chunkLog dag.stateDepth dag.stateTree i)
      (if mir = true then mirrorState175 (packState175 cB cH) else packState175 cB cH)) = true) : Q13 dag (dec13 cB cH) := by
  rw [Bool.and_eq_true, ble_t, beq_t] at h
  obtain ⟨h1, h2⟩ := h
  have h1 : i + 1 ≤ limit := h1
  refine Or.inr ⟨i, by omega, ?_⟩
  unfold tab13
  rw [h2]
  split
  · exact Or.inr ((dec_mirror13 _).trans (dec_pack13 (bd133' hB)).mir)
  · exact Or.inl (dec_pack13 (bd133' hB))

/-- **黑的应手检查通过 ⇒ 普通应手，或中心对。** -/
theorem reply_ok13 {dag : C13Dag} {limit tB tH fresh : Nat} (hT : TV13 tB tH fresh) (hl : limit ≤ dag.numNodes) {o3 : Bool} {oB oH ps ps' : Nat}
    (h : checkReply13 dag limit oB oH o3 tB tH fresh ps = some ps') :
    Reply g13 (Q13 dag) (dec13 tB tH) fresh ∨ (o3 = true ∧ ∃ low, inBlockModel13 oB oH = some low ∧ PairQ13 dag low) := by
  unfold checkReply13 at h
  simp only [forceN_eq] at h
  have hr16 : Nat.land ps 15 ≤ 15 := Nat.and_le_right
  generalize Nat.land ps 15 = r at h hr16
  generalize Nat.shiftRight ps 4 = ps1 at h
  split at h
  · -- 立即成四
    split at h
    · rename_i h1
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h1
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h1
      have hd : Nat.land ps1 7 < 7 := ble_t.mp h1
      obtain ⟨o1, o2⟩ := open_ok13 hT hd h2
      exact Or.inl (.imm _ o1 (now13 (r := colH tH (Nat.land ps1 7)) hT.bd hd (by omega) h4))
    · cases h
  · rename_i n15
    split at h
    · -- 中心对
      split at h
      · cases h
      · rename_i h3
        rw [Bool.not_eq_true', Bool.not_eq_false] at h3
        split at h
        · cases h
        · rename_i low hlow
          split at h
          · rename_i hq
            rw [Bool.and_eq_true] at hq
            exact Or.inr ⟨h3, low, hlow, table_cov hq.1, table_cov hq.2⟩
          · cases h
    · rename_i n14
      left
      split at h
      · cases h
      · rename_i rB rHF hrep
        split at h
        · cases h
        · rename_i sHF hs
          generalize hem : (if Nat.beq (Nat.land (Nat.shiftRight ps1 7) 1) 1 = true then mirrorState175 (packState175 rB sHF) else packState175 rB sHF) = em at h
          split at h
          · rename_i hq
            rw [← hem] at hq
            split at hrep
            · -- 落子
              rename_i hr
              have hr : r < 7 := ble_t.mp hr
              split at hrep
              · rename_i ho
                obtain ⟨o1, o2⟩ := open_ok13 hT hr ho
                cases hrep
                obtain ⟨s1, s2⟩ := set_seal13 (by show colH tH r + 1 < 16; omega) (by omega) hs
                refine .drop r _ o1 (mkUpd13 hr (add_ne (by omega)) (fun r' => ?_) s1 s2) (child_ok13 (cB := Nat.lor tB (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 r) (colH tH r)))) hl (bd_lor hT.bd (bd_bit hr (by omega))) hq)
                rw [add_eq (by omega), dec13_B]; exact Iff.rfl
              · cases hrep
            · -- 翻
              rename_i hr7
              have hd : Nat.sub r 7 < 7 := by
                have h1 : ¬ r + 1 ≤ 7 := fun h => hr7 (ble_t.mpr h)
                have h2 : r ≠ 15 := fun h => n15 (beq_t.mpr h)
                have h3 : r ≠ 14 := fun h => n14 (beq_t.mpr h)
                show r - 7 < 7; omega
              generalize Nat.sub r 7 = d at hrep hd
              split at hrep
              · rename_i ho
                simp only [Bool.and_eq_true, live5_t] at ho
                obtain ⟨⟨⟨_, o1⟩, o2⟩, _⟩ := ho
                have o2 := odd_t.mp o2
                cases hrep
                obtain ⟨s1, s2⟩ := set_seal13 (colH_lt _ _) (by omega) hs
                refine .flip d _ hd o1 o2 (mkUpd13 hd (fun _ _ _ => Iff.rfl) (fun r' => ?_) s1 s2) (child_ok13 (cB := tB) hl hT.bd hq)
                rw [dec13_B]
              · cases hrep
          · cases h

end C4W7.Block
