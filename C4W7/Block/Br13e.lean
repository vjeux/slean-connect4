import C4W7.Block.Br13d

/-!
# 接 `check13`（五）：中心对的拼装，白的动作 (`C4W7.Block.Br13e`)
-/

namespace C4W7.Block

open C4W7 C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core
open C4W7.Check5Core (colH colF setColHF packState175 stateB stateHF isLive5 isSealed5 nextCellCol19 mirrorState175
  applySealMask boardMask19Fast mask42)

variable {B x : Nat} {pa : Nat → Nat} {dag : C13Dag}

/-- `inBlockModel13` 拆成逐列。 -/
theorem model_split {low : Nat} (h : inBlockModel13 B x = some low) :
    (colF x 3 = 0 ∧ colH x 3 = 11 ∧ Nat.land (Nat.shiftRight B 57) mask19 = 0x555) ∧
    ∃ bs hs fs ms : Nat → Nat, (∀ c, c < 7 → c ≠ 3 → inBlockModelCol13 B x c = some (bs c, hs c, fs c, ms c)) ∧
      bs 3 = 0x1555 ∧ hs 3 = 13 ∧ fs 3 = 0 ∧ ms 3 = 0 ∧
      low = packState196 (or7 fun i => Nat.shiftLeft (bs i) (Nat.mul 19 i)) (or7 fun i => Nat.shiftLeft (pk9 (hs i) (fs i) (ms i)) (Nat.mul 9 i)) := by
  unfold inBlockModel13 at h
  dsimp only at h
  split at h; · cases h
  rename_i h0
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false] at h0
  refine ⟨⟨beq_t.mp h0.1.1, beq_t.mp h0.1.2, beq_t.mp h0.2⟩, ?_⟩
  clear h0
  split at h; · cases h
  rename_i b0 h0 f0 m0 e0
  split at h; · cases h
  rename_i b1 h1 f1 m1 e1
  split at h; · cases h
  rename_i b2 h2 f2 m2 e2
  split at h; · cases h
  rename_i b4 h4 f4 m4 e4
  split at h; · cases h
  rename_i b5 h5 f5 m5 e5
  split at h; · cases h
  rename_i b6 h6 f6 m6 e6
  refine ⟨fun i => match i with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => 0x1555 | 4 => b4 | 5 => b5 | _ => b6,
    fun i => match i with | 0 => h0 | 1 => h1 | 2 => h2 | 3 => 13 | 4 => h4 | 5 => h5 | _ => h6,
    fun i => match i with | 0 => f0 | 1 => f1 | 2 => f2 | 3 => 0 | 4 => f4 | 5 => f5 | _ => f6,
    fun i => match i with | 0 => m0 | 1 => m1 | 2 => m2 | 3 => 0 | 4 => m4 | 5 => m5 | _ => m6, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · intro c hc h3
    match c, hc, h3 with
    | 0, _, _ => exact e0
    | 1, _, _ => exact e1
    | 2, _, _ => exact e2
    | 3, _, h => exact absurd rfl h
    | 4, _, _ => exact e4
    | 5, _, _ => exact e5
    | 6, _, _ => exact e6
    | _ + 7, h, _ => omega
  · injection h with h
    exact h.symm

theorem tb_555 (r : Nat) : (0x555 : Nat).testBit r = true ↔ r < 11 ∧ r % 2 = 0 := by
  by_cases hr : r < 11
  · match r, hr with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => decide
    | _ + 11, h => omega
  · rw [tb_ge (n := 11) (by decide) (by omega)]; exact ⟨fun h => (by cases h), fun h => absurd h.1 hr⟩

theorem tb_1555 (r : Nat) : (0x1555 : Nat).testBit r = true ↔ r < 13 ∧ r % 2 = 0 := by
  by_cases hr : r < 13
  · match r, hr with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ => decide
    | _ + 13, h => omega
  · rw [tb_ge (n := 13) (by decide) (by omega)]; exact ⟨fun h => (by cases h), fun h => absurd h.1 hr⟩

theorem Low13.congr {Bc B1 B2 : Nat → Nat} {h f h' f' m' : Nat} (H : Low13 Bc h f B1 h' f' m') (e : ∀ r, B2 r = 1 ↔ B1 r = 1) :
    Low13 Bc h f B2 h' f' m' := by
  cases H with
  | a p1 p2 hB => exact .a p1 p2 fun r => (e r).trans (hB r)
  | b p1 p2 p3 p4 p5 hB => exact .b p1 p2 p3 p4 p5 fun r => (e r).trans (hB r)
  | c p1 p2 p3 p4 p5 hB => exact .c p1 p2 p3 p4 p5 fun r => (e r).trans (hB r)
  | d p1 p2 p3 p4 p5 p6 hB => exact .d p1 p2 p3 p4 p5 p6 fun r => (e r).trans (hB r)
  | e _ p1 p2 p3 p4 hB => exact .e _ p1 p2 p3 p4 fun r => (e r).trans (hB r)
  | f _ p1 p2 p3 p4 p5 p6 p7 p8 hB => exact .f _ p1 p2 p3 p4 p5 p6 p7 p8 fun r => (e r).trans (hB r)
  | g p1 p2 hB => exact .g p1 p2 fun r => (e r).trans (hB r)

theorem closeL13 (h : Nat) : closeL g13 h = if h < 12 then 11 else h - 1 := by
  unfold closeL
  have e : g13.known = false := rfl
  rw [e, ite_eq_right (by decide)]
  rfl

/-- **`inBlockModel13` 给出的状态就是中心对之后的盘面。** -/
theorem model_ok (hv : Val13 B x) {low : Nat} (h : inBlockModel13 B x = some low) : LowS13 (dec13 B x) (dec196 low) := by
  obtain ⟨⟨c1, c2, c3⟩, bs, hs, fs, ms, k1, k2, k3, k4, k5, rfl⟩ := model_split h
  have hbc : ∀ c r, (Nat.land (Nat.shiftRight B (Nat.mul 19 c)) mask19).testBit r = true ↔ (dec13 B x).B c r = 1 := by
    intro c r
    rw [dec13_B, testBit_land, testBit_mask19, testBit_shiftRight, Bool.and_eq_true, decide_eq_true_iff]
    exact ⟨fun a => ⟨a.2, a.1⟩, fun a => ⟨a.2, a.1⟩⟩
  have hcol : ∀ c, c < 7 → c ≠ 3 → _ := fun c hc h3 =>
    model_col (hbc c) (fun r hr => hv.occ c r (dec13_B.mp hr)) (hv.hT c hc) (k1 c hc h3)
  have hbs : ∀ i, i < 7 → ∀ j, (bs i).testBit j = true → j < 18 := by
    intro i hi j hj
    by_cases h3 : i = 3
    · subst h3; rw [k2, tb_1555] at hj; omega
    · exact (hcol i hi h3).1.2.2.2 j hj
  have hhs : ∀ i, i < 7 → hs i < 32 ∧ fs i < 4 ∧ ms i < 4 := by
    intro i hi
    by_cases h3 : i = 3
    · subst h3; rw [k3, k4, k5]; exact ⟨by omega, by omega, by omega⟩
    · exact ⟨(hcol i hi h3).1.1, (hcol i hi h3).1.2.1, (hcol i hi h3).1.2.2.1⟩
  obtain ⟨b1, b2⟩ := asm_B hbs
  have hS := dec_pack (x := or7 fun i => Nat.shiftLeft (pk9 (hs i) (fs i) (ms i)) (Nat.mul 9 i)) fun i hi => bd_133 b1 hi
  have hc' : ∀ c, c < 7 → (∀ r, (dec196 (packState196 (or7 fun i => Nat.shiftLeft (bs i) (Nat.mul 19 i))
        (or7 fun i => Nat.shiftLeft (pk9 (hs i) (fs i) (ms i)) (Nat.mul 9 i)))).B c r = 1 ↔ (bs c).testBit r = true) ∧
      (dec196 (packState196 (or7 fun i => Nat.shiftLeft (bs i) (Nat.mul 19 i))
        (or7 fun i => Nat.shiftLeft (pk9 (hs i) (fs i) (ms i)) (Nat.mul 9 i)))).h c = hs c ∧
      (dec196 (packState196 (or7 fun i => Nat.shiftLeft (bs i) (Nat.mul 19 i))
        (or7 fun i => Nat.shiftLeft (pk9 (hs i) (fs i) (ms i)) (Nat.mul 9 i)))).f c = fs c ∧
      (dec196 (packState196 (or7 fun i => Nat.shiftLeft (bs i) (Nat.mul 19 i))
        (or7 fun i => Nat.shiftLeft (pk9 (hs i) (fs i) (ms i)) (Nat.mul 9 i)))).m c = ms c := by
    intro c hc
    obtain ⟨s1, s2, s3, s4⟩ := hS c hc
    obtain ⟨t1, t2, t3⟩ := asm_hfm hhs hc
    refine ⟨fun r => ?_, s2.trans t1, s3.trans t2, s4.trans t3⟩
    rw [s1 r, dec_B, b2 c hc r]
  obtain ⟨q1, q2, q3, q4⟩ := hc' 3 (by omega)
  refine ⟨c2, c1, fun _ => rfl, fun r => ?_, q2.trans k3, q3.trans k4, q4.trans k5, fun r => ?_, fun c hc h3 => ?_⟩
  · rw [← hbc]
    have e : Nat.land (Nat.shiftRight B (Nat.mul 19 3)) mask19 = 0x555 := c3
    rw [e]; exact tb_555 r
  · rw [q1, k2]; exact tb_1555 r
  · obtain ⟨p1, p2, p3, p4⟩ := hc' c hc
    rw [p2, p3, p4]
    have := (hcol c hc h3).2
    have hB : ∀ r, (dec196 (packState196 (or7 fun i => Nat.shiftLeft (bs i) (Nat.mul 19 i))
        (or7 fun i => Nat.shiftLeft (pk9 (hs i) (fs i) (ms i)) (Nat.mul 9 i)))).B c r = 1 ↔ bitB (bs c) r = 1 := fun r => by rw [p1, bitB_one]
    exact this.congr hB

/-- 第一、二阶段的表都已经证完。 -/
structure Tabs13 (dag : C13Dag) : Prop where
  a : ∀ t, t ∈ dag.aTables → ∃ g' : BCfg, g'.Ok ∧ g'.known = false ∧ g'.CAP = 14 ∧ g'.R = 6 ∧
    ∀ i, i < t.numNodes → ∀ N, WinN g' N (tabS t.chunkLog t.stateDepth t.stateTree i)
  b : ∀ t, t ∈ dag.bTables → ∃ g' : BCfg, g'.Ok ∧ g'.known = true ∧ g'.T = 14 ∧ g'.R = 6 ∧
    ∀ i, i < t.numNodes → ∀ N, WinN g' N (tabS t.chunkLog t.stateDepth t.stateTree i)

theorem pair_open13 (hv : Val13 B x) (hT : Tabs13 dag) {N low : Nat} (hl : inBlockModel13 B x = some low) (hq : PairQ13 dag low) :
    OpenW g13 N (dec13 B x) 3 := by
  obtain ⟨⟨t, ht, i, m, hi, q1⟩, t', ht', j, m', hj, q2⟩ := hq
  obtain ⟨gA, a1, a2, a3, a4, a5⟩ := hT.a t ht
  obtain ⟨gB, b1, b2, b3, b4, b5⟩ := hT.b t' ht'
  exact openW_pair13 (model_ok hv hl) ⟨gA, a1, a2, a3, a4, fun N' => (tabM_win (a5 i hi N')).cov q1⟩
    ⟨gB, b1, b2, b3, b4, fun N' => (tabM_win (b5 j hj N')).cov q2⟩

/-! ## 白的动作 -/

/-- 白在开放列落子、应手检查通过 ⇒ 之后黑必胜。 -/
theorem open_act13 (hv : Val13 B x) (hT : Tabs13 dag) {N limit : Nat} (hi : limit ≤ dag.numNodes)
    (hQ : ∀ u, Q13 dag u → (∀ N', N' < N → WinN g13 N' u) ∨ BadB g13 u)
    {c ps pn : Nat} (h7 : c < 7) (hna : ¬ Ans g13 (colH x c) (colF x c))
    (hr : checkReply13 dag limit B x (Nat.beq c 3) B (setColHF x c (Nat.add (colH x c) 1) (colF x c))
      (if Nat.beq (Nat.add (colH x c) 1) 12 then c else 7) ps = some pn) : OpenW g13 N (dec13 B x) c := by
  have hf4 := colF_lt x c
  have f0 : colF x c = 0 := Classical.byContradiction fun h => hna (Or.inl h)
  have hh : colH x c < 12 := Nat.lt_of_not_le fun h => hna (Or.inr (Or.inl h))
  have e1 : Nat.add (colH x c) 1 = colH x c + 1 := rfl
  have a3 : colH x c + 1 < 16 := by omega
  rw [e1] at hr
  have hfr : ((if Nat.beq (colH x c + 1) 12 = true then c else 7) < 7 → colH x c + 1 = 12 ∧ (if Nat.beq (colH x c + 1) 12 = true then c else 7) = c) ∧
      ((if Nat.beq (colH x c + 1) 12 = true then c else 7) = c ∨ 7 ≤ (if Nat.beq (colH x c + 1) 12 = true then c else 7)) := by
    split
    · rename_i h; exact ⟨fun _ => ⟨beq_t.mp h, rfl⟩, Or.inl rfl⟩
    · exact ⟨fun h => by omega, Or.inr (by omega)⟩
  have hTV : TV13 B (setColHF x c (colH x c + 1) (colF x c)) (if Nat.beq (colH x c + 1) 12 = true then c else 7) := by
    refine ⟨hv.bd, fun d hd => ?_, fun h => ?_⟩
    · rw [colH_set a3 hf4]; split
      · omega
      · exact hv.hT d hd
    · obtain ⟨h1, h2⟩ := hfr.1 h
      rw [h2, colH_set a3 hf4, ite_eq_left rfl]; exact h1
  rcases reply_ok13 hTV hi hr with hrep | ⟨h3, low, hl, hq⟩
  · refine openW_reply (s := dec13 B x) g13_ok hQ hna (mkUpd13 h7 (fun _ _ _ => Iff.rfl) (fun r => dec13_B.symm) (fun d _ => ?_) (f' := 0) (fun d _ => ?_)) hfr.2 hrep
    · exact colH_set a3 hf4
    · rw [colF_set a3 hf4, f0]; exact Or.inl rfl
  · have h3 := beq_t.mp h3
    subst h3
    exact pair_open13 hv hT hl hq

theorem act_ok13 (hv : Val13 B x) (hT : Tabs13 dag) {N i : Nat} (hi : i ≤ dag.numNodes)
    (hQ : ∀ u, Q13 dag u → (∀ N', N' < N → WinN g13 N' u) ∨ BadB g13 u)
    {c p p' : Nat} (h7 : c < 7) {sym ok : Bool} (hS : SafeOK g13 (dec13 B x) pa pa c)
    (h : stepActionCol13 dag i B x sym c (colH x c) (colF x c) (pa c) p = some (ok, p')) :
    (sym = true ∧ 4 ≤ c) ∨ ActG g13 (Q13 dag) N (dec13 B x) pa pa c := by
  have hhc := hv.hT c h7
  have hf4 := colF_lt x c
  have hAns := ans_ok13 hv h7
  have hnib : ¬ InBlk g13.R (colH x c) (colF x c) := fun h => nib13 hhc h.2
  unfold stepActionCol13 at h
  dsimp only at h
  have ea : isSealed5 12 (colH x c) (colF x c) = ans13 x c := rfl
  rw [ea] at h
  cases ha : ans13 x c
  · -- 开放落子
    have hna : ¬ Ans g13 (colH x c) (colF x c) := fun h => by rw [hAns.mpr h] at ha; cases ha
    rw [ha] at h
    simp only [Bool.not_false, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false, ite_true, Bool.true_and] at h
    split at h
    · rename_i hs; rw [Bool.and_eq_true, ble_t] at hs; exact Or.inl hs
    · right
      split at h
      · cases h
      · rename_i pn hr
        obtain ⟨k1, k2⟩ := hS.opn hna
        exact ⟨fun _ => ⟨k1, k2, open_act13 hv hT hi hQ h7 hna hr⟩, fun hib => absurd hib hnib, fun hf _ _ _ => absurd (by
          rcases hf with hf | hf
          · have hf : colF x c = 3 := hf; exact Or.inl (by omega)
          · exact Or.inr (Or.inl hf.2.2)) hna⟩
  · -- 用尽
    have hA := hAns.mp ha
    rw [ha] at h
    simp only [Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_eq_true, ite_false, Bool.false_and] at h
    cases hcl : (isLive5 (colF x c) && isOddN (colH x c) && Nat.beq (pa c) 0)
    · refine Or.inr ⟨fun h => absurd hA h, fun hib => absurd hib hnib, fun hf ho hpa _ => ?_⟩
      exfalso
      have : (isLive5 (colF x c) && isOddN (colH x c) && Nat.beq (pa c) 0) = true := by
        rw [Bool.and_eq_true, Bool.and_eq_true, live5_t, odd_t, beq_t]
        refine ⟨⟨?_, ho⟩, hpa⟩
        rcases hf with hf | hf
        · exact Or.inr hf
        · exact Or.inl hf.2.1
      rw [this] at hcl; cases hcl
    · have e5 : Check5Core.isOddN = isOddN := rfl
      rw [hcl] at h
      simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
      split at h
      · rename_i hs; rw [Bool.and_eq_true, ble_t] at hs; exact Or.inl hs
      · right
        rw [Bool.and_eq_true, Bool.and_eq_true, live5_t, odd_t, beq_t] at hcl
        obtain ⟨⟨h1, h2⟩, h3⟩ := hcl
        split at h
        · cases h
        · rename_i pn hr
          have e6 : Check5Core.evenColMask = evenColMask := rfl
          have e7 : Check5Core.rangeMask = rangeMask := rfl
          rw [e6, e7] at hr
          have eb : ∀ {a b : Nat}, Nat.add a 1 = a + 1 := rfl
          have hlow : Low19 (Nat.land evenColMask (rangeMask (colH x c) 12)) := low_land' (low_range (by omega))
          have ca : ∀ c' r, Cs (Nat.shiftLeft (Nat.land evenColMask (rangeMask (colH x c) 12)) (Nat.mul 19 c)) c' r ↔ c' = c ∧ colH x c ≤ r ∧ r < 12 ∧ r % 2 = 0 := by
            intro c' r
            rw [cs_col hlow, testBit_land, testBit_rangeMask, testBit_evenColMask, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]
            constructor
            · rintro ⟨a, ⟨b, d⟩, e, f⟩; exact ⟨a, e, f, d⟩
            · rintro ⟨a, b, d, e⟩; exact ⟨a, ⟨by omega, e⟩, b, d⟩
          have hBo : ∀ d r, d ≠ c → (Cs (Nat.lor B (Nat.shiftLeft (Nat.land evenColMask (rangeMask (colH x c) 12)) (Nat.mul 19 c))) d r ↔ Cs B d r) :=
            fun d r hne => by rw [cs_lor, ca]; exact ⟨fun h => h.resolve_right fun h => hne h.1, Or.inl⟩
          have hBd : Bd (Nat.lor B (Nat.shiftLeft (Nat.land evenColMask (rangeMask (colH x c) 12)) (Nat.mul 19 c))) := by
            refine bd_lor hv.bd fun p hp => ?_
            rw [testBit_shiftLeft, testBit_land, testBit_rangeMask, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at hp
            have e : Nat.mul 19 c = 19 * c := rfl
            rw [e] at hp; omega
          have hcL : closeL g13 (colH x c) + 1 ≤ 13 ∧ 12 ≤ closeL g13 (colH x c) + 1 ∧ (colH x c < 12 → closeL g13 (colH x c) = 11) ∧
              (12 ≤ colH x c → closeL g13 (colH x c) + 1 = colH x c) := by
            rw [closeL13]; split <;> omega
          have hnh : (if Nat.ble (Nat.add (colH x c) 1) 12 = true then 12 else colH x c) = closeL g13 (colH x c) + 1 := by
            by_cases hlo : colH x c < 12
            · rw [ite_eq_left (show Nat.ble (Nat.add (colH x c) 1) 12 = true from ble_t.mpr hlo)]; omega
            · rw [ite_eq_right (show ¬ Nat.ble (Nat.add (colH x c) 1) 12 = true from fun h => hlo (ble_t.mp h))]; omega
          rw [hnh] at hr
          have hTV : TV13 (Nat.lor B (Nat.shiftLeft (Nat.land evenColMask (rangeMask (colH x c) 12)) (Nat.mul 19 c)))
              (setColHF x c (closeL g13 (colH x c) + 1) 1) 7 := by
            refine ⟨hBd, fun d hd => ?_, fun h => absurd h (by omega)⟩
            rw [colH_set (by omega) (by omega)]; split
            · omega
            · exact hv.hT d hd
          have hrep := (reply_ok13 hTV hi hr).resolve_right (fun h => by cases h.1)
          refine ⟨fun h => absurd hA h, fun hib => absurd hib hnib, fun _ _ _ _ =>
            ⟨fun hk => (by cases hk), _, (dec13 (Nat.lor B (Nat.shiftLeft (Nat.land evenColMask (rangeMask (colH x c) 12)) (Nat.mul 19 c))) 0).B c, fun r => ?_,
              mkUpd13 h7 hBo (fun r => dec13_B.symm) (fun d _ => colH_set (h := closeL g13 (colH x c) + 1) (by omega) (by omega)) (fun d _ => by
                rw [colF_set (h := closeL g13 (colH x c) + 1) (by omega) (by omega)]; exact Or.inl rfl), hrep⟩⟩
          rw [dec13_B, cs_lor, ca, dec13_B]
          show _ ↔ _ ∨ (colH x c < r ∧ r < closeL g13 (colH x c) ∧ (r - colH x c) % 2 = 1 ∧ ¬ (0 ≠ 0 ∧ _)) ∨ (_ ∧ _ ∧ Player.white = .black)
          constructor
          · rintro (h | ⟨_, a, b, d⟩)
            · exact Or.inl h
            · exact Or.inr (Or.inl ⟨by omega, by omega, by omega, fun h => h.1 rfl⟩)
          · rintro (h | ⟨a, b, d, _⟩ | h)
            · exact Or.inl h
            · refine Or.inr ⟨rfl, by omega, ?_, by omega⟩
              omega
            · cases h.2.2

end C4W7.Block
