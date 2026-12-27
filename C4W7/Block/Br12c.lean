import C4W7.Block.Br12b

/-!
# 接 `check12`（三）：白方的格子集合与安全检查 (`C4W7.Block.Br12c`)
-/

namespace C4W7.Block

open C4W7 C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

variable {g : BCfg} {cfg : C12Cfg} {B x : Nat}

theorem ib_eq12 (cfg : C12Cfg) (B x c : Nat) : ibF12 cfg B x c = ibF cfg.asC78 B x c := rfl

theorem valid_ok12 (hc : C12R g cfg) (h : validF12 cfg B x = true) :
    Val g B x ∧ ∀ c, c < 7 → colH9 x c ≤ g.CAP + 1 ∧ colM9 x c ≤ 1 := by
  have hc' := hc.c
  have hR := hc'.R12
  have hT := hc.T
  have h14 := hc.C14
  obtain ⟨h1, h2, h3⟩ := and9 h
  have h3 := h3 (fun c => colValid12 cfg B c (colH9 x c) (colF9 x c) (colM9 x c)) rfl rfl rfl rfl rfl rfl rfl
  have h4 : ∀ c, c < 7 → colH9 x c ≤ g.CAP + 1 ∧ colM9 x c ≤ 1 := by
    intro c hc'
    have := h3 c hc'
    unfold colValid12 at this
    simp only [Bool.and_eq_true] at this
    have a := this.1.1.1.1.1.1
    have b := this.1.1.1.1.1.2
    rw [ble_t, hc.C] at a
    rw [ble_t] at b
    exact ⟨a, b⟩
  have hh18 : ∀ c, c < 7 → colH9 x c ≤ 18 := fun c h => by have := (h4 c h).1; omega
  have h1 := nat_land_self_iff.mp (beq_t.mp h1)
  have hbd : Bd B := fun p hp => bd_occ hh18 p (h1 p hp)
  have hib : ∀ c, c < 7 → colF9 x c = 0 → colH9 x c ≤ g.R + 4 → g.R ≤ colH9 x c → ibF ⟨g.T, g.R, g.free⟩ B x c = true := by
    intro c hc1 hf hb1 hb2
    rw [← cfg_eq hc', ← ib_eq12]
    have h4 := h3 c hc1
    unfold colValid12 at h4
    dsimp only at h4
    rw [hc.R] at h4
    simp only [Bool.and_eq_true] at h4
    obtain ⟨⟨_, h5⟩, h6⟩ := h4
    have f0 : Nat.beq (colF9 x c) 0 = true := beq_t.mpr hf
    unfold ibF12 inBlock12
    rw [f0, hc.R]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    by_cases h2' : g.R + 2 ≤ colH9 x c
    · have e1 : Nat.ble (Nat.add g.R 2) (colH9 x c) = true := ble_t.mpr h2'
      have e2 : Nat.ble (colH9 x c) (Nat.add g.R 4) = true := ble_t.mpr hb1
      rw [f0, e1, e2] at h5
      cases h5
    · have hb : colH9 x c = g.R ∨ colH9 x c = g.R + 1 := by omega
      rcases hb with hb | hb
      · rw [ite_eq_left (beq_t.mpr hb)]
      · have e1 : Nat.beq (colH9 x c) (Nat.add g.R 1) = true := beq_t.mpr hb
        have e0 : ¬ Nat.beq (colH9 x c) g.R = true := fun h => by have := beq_t.mp h; omega
        rw [ite_eq_right e0, ite_eq_left e1]
        rw [f0, e1] at h6
        simpa using h6
  refine ⟨⟨fun c h => by rw [hT]; exact hh18 c h, hbd, ?_, ?_, fun c hc' hf hb => ?_, fun c hc' hf => ?_, fun c hc' hm => ?_⟩, h4⟩
  · intro c r h
    exact ((cs_occ hh18).mp ⟨h.1, h1 _ h.2⟩).2
  · intro c r hc' hm a b d hB
    have hx : Cs (xF cfg.R (colH9 x) (colM9 x)) c r := (cs_x (by rw [hc.R]; omega)).mpr ⟨hc', hm, by rw [hc.R]; exact a, b, by rw [hc.R]; exact d⟩
    have := cs_land.mpr ⟨hB, hx⟩
    rw [beq_t.mp h2] at this; exact cs_zero this
  · unfold InB at hb; exact hib c hc' hf (by omega) (by omega)
  · by_cases h1 : colH9 x c ≤ g.R
    · exact Or.inl h1
    · by_cases h2 : g.R + 5 ≤ colH9 x c
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (hib c hc' hf (by omega) (by omega)))
  · have := (h4 c hc').2; omega

theorem ans_ok12 (hc : C12R g cfg) (hv : Val g B x) {c : Nat} (h7 : c < 7) :
    ansF12 cfg B x c = true ↔ Ans g (colH9 x c) (colF9 x c) := by
  unfold ansF12
  rw [ib_eq12]
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_f, ble_t, hc.C]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (ib_ok hc.c h).2)
  · intro h
    by_cases hf : colF9 x c = 0
    · rcases h with h | h | h
      · exact absurd hf h
      · exact Or.inl (Or.inr h)
      · refine Or.inr ?_
        rw [cfg_eq hc.c]; exact hv.ib c h7 hf h
    · exact Or.inl (Or.inl hf)

/-- `ownCol12` 的一列掩码。 -/
theorem cs_own12 (hc : C12R g cfg) {fin : Bool} {c h f m pa pl r : Nat} {ib : Bool}
    (hib : ib = true → InBlk g.R h f) (h' : OwnC g h f m pa pl (fin = true) r) :
    Cs (ownCol12 cfg.R c h f m ib pa pl fin) c r := by
  have hR := hc.c.R12
  have hT := hc.T
  obtain ⟨h1, h2, h3⟩ := h'
  have hr : r < 18 := by omega
  unfold ownCol12
  rw [hc.R]
  have R4 : Nat.add g.R 4 = g.R + 4 := rfl
  dsimp only
  rw [R4]
  by_cases f1 : f = 1
  · rw [ite_eq_left (beq_t.mpr f1)]
    refine (cs_col (low_land' (low_range (by omega)))).mpr ⟨rfl, ?_⟩
    rw [testBit_land, testBit_rangeMask, testBit_oddColMask, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]
    rcases h3 with h | h | h
    · omega
    · omega
    · omega
  · rw [ite_eq_right (fun h => f1 (beq_t.mp h))]
    by_cases f2 : f = 2
    · rw [ite_eq_left (beq_t.mpr f2)]
      refine (cs_col (low_range (by omega))).mpr ⟨rfl, ?_⟩
      rw [testBit_rangeMask, decide_eq_true_iff]
      omega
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
      have hl2 : min (anyV pa) 18 ≤ 19 := by omega
      generalize hp1 : (if Nat.ble (g.R + 4) (anyV pa) && (fin || !ib) then
          Nat.lor (Nat.land (if isOddN h then oddColMask else evenColMask) (rangeMask h (min (lowV g.R pa pl) (g.R + 4))))
            (Nat.land (if isOddN h then oddColMask else evenColMask) (rangeMask h (min (anyV pa) 18)))
        else Nat.land (if isOddN h then oddColMask else evenColMask) (rangeMask h (min (lowV g.R pa pl) (g.R + 4)))) = p1
      have low1 : Low19 p1 := by
        subst hp1; split
        · exact low_lor (lowp _ hl1) (lowp _ hl2)
        · exact lowp _ hl1
      have key : ((r - h) % 2 = 0 ∧ (r < min (lowV g.R pa pl) (g.R + 4) ∨ (g.R + 4 ≤ anyV pa ∧ (fin = true ∨ ¬ InBlk g.R h f) ∧ r < anyV pa)) ∧
            ¬ (g.known = true ∧ h % 2 = 1 ∧ r + 1 = g.T)) → p1.testBit r = true := by
        rintro ⟨k1, k2, _⟩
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
          rw [ite_eq_left hcond, testBit_lor, par k1 (by omega : r < min (anyV pa) 18), Bool.or_true]
      by_cases m0 : m = 0
      · have : (!(Nat.beq m 0)) = false := by rw [beq_t.mpr m0]; rfl
        rw [ite_eq_right (by rw [this]; decide)]
        refine (cs_col low1).mpr ⟨rfl, key ?_⟩
        rcases h3 with h | h
        · exact h
        · exact absurd m0 h.1
      · have : (!(Nat.beq m 0)) = true := by rw [Bool.not_eq_true', beq_f]; exact m0
        rw [ite_eq_left this]
        refine (cs_col (low_lor low1 (low_range (by omega)))).mpr ⟨rfl, ?_⟩
        rw [testBit_lor, Bool.or_eq_true]
        rcases h3 with h | h
        · exact Or.inl (key h)
        · right; rw [testBit_rangeMask, decide_eq_true_iff]; exact ⟨h2, h.2⟩

variable {pa pl : Nat → Nat}

theorem ib_ok12 (hc : C12R g cfg) {c : Nat} (h : ibF12 cfg B x c = true) : InBlk g.R (colH9 x c) (colF9 x c) := ib_ok hc.c h

theorem cs_ow12 (hc : C12R g cfg) (hv : Val g B x) {c r : Nat} (h7 : c < 7)
    (ha : Ans g (colH9 x c) (colF9 x c)) (ho : OwnC g (colH9 x c) (colF9 x c) (colM9 x c) (pa c) (pl c) False r) :
    Cs (owF12 cfg B x pa pl c) c r := by
  unfold owF12
  rw [ite_eq_left ((ans_ok12 hc hv h7).mpr ha)]
  exact cs_own12 hc (ib_ok12 hc) (by simpa using ho)

theorem wp_ok12 (hc : C12R g cfg) (hv : Val g B x) {c r : Nat} (h7 : c < 7)
    (h : WPs g (dec B x) pa pl False c r) : Cs (wpF12 cfg B x pa pl) c r := by
  unfold wpF12
  rcases h with h | ⟨h1, h2⟩
  · exact cs_lor.mpr (Or.inl (cs_wx hc.c hv h7 h))
  · exact cs_lor.mpr (Or.inr (cs_or7.mpr ⟨c, h7, cs_ow12 hc hv h7 (h1.resolve_left id) h2⟩))

theorem cs_next12 (hc : C12R g cfg) {c h m : Nat} (hT : h < g.T) (hm : ¬ (m ≠ 0 ∧ h < g.R + 4)) : Cs (nextCell12 cfg.R c h m) c h :=
  cs_next hc.c hT hm

theorem wv_ok12 (hc : C12R g cfg) (hv : Val g B x) {c r : Nat} (h7 : c < 7)
    (h : WVs g (dec B x) pa pl False c r) : Cs (wvF12 cfg B x pa pl) c r := by
  unfold wvF12
  rcases h with h | ⟨h1, h2, h3, h4⟩
  · exact cs_lor.mpr (Or.inl (cs_w hc.c hv h7 h))
  · have ha := h1.resolve_left id
    refine cs_lor.mpr (Or.inr (cs_or7.mpr ⟨c, h7, ?_⟩))
    rw [ite_eq_left ((ans_ok12 hc hv h7).mpr ha)]
    refine cs_land.mpr ⟨cs_ow12 hc hv h7 ha h4, ?_⟩
    have hT := h4.1
    rw [h2] at hT ⊢
    exact cs_next12 hc hT h3

theorem exV_zero12 {c : Nat} (h : exPF12 cfg B x pa c = 0) : exVF12 cfg B x c = 0 := by
  unfold exPF12 at h; unfold exVF12
  split at h
  · exact absurd h bit_ne
  · rename_i h1; rw [ite_eq_right h1]

theorem safe_eq12 (WP WV C : Nat) (exP exV : Nat → Nat) : safeF12 WP WV C exP exV = safeF cfg.asC78 WP WV C 0 exP exV := by
  have e : ∀ P V C, can78 cfg.asC78 P V C 0 = canLit P V C := by
    intro P V C
    unfold can78
    simp only [forceN_eq]
    have : canUpperExtra78 cfg.asC78 P 0 C = false := by unfold canUpperExtra78; rfl
    rw [this, Bool.or_false]
  unfold safeF12 safeF
  simp only [e]

/-- 白的动作安全。 -/
theorem safeOK_of12 (hc : C12R g cfg) (hv : Val g B x) {C : Nat}
    (hCc : ∀ c r, Cs C c r → c < 7 ∧ Cov g (dec B x) c r)
    (h : safeF12 (wpF12 cfg B x pa pl) (wvF12 cfg B x pa pl) C (exPF12 cfg B x pa) (exVF12 cfg B x) = true) :
    FlatOK g.T (WPs g (dec B x) pa pl False) (Cov g (dec B x)) ∧ VertOK (WVs g (dec B x) pa pl False) ∧
      ∀ c, c < 7 → SafeOK g (dec B x) pa pl c := by
  have h18 := hc.c.T18
  have hR := hc.c.R12
  rw [safe_eq12 (cfg := cfg)] at h
  obtain ⟨h1, h2⟩ := safe_ok (fun c _ h => exV_zero12 h) h
  have flat : ∀ {P : Nat} {P' : Nat → Nat → Prop}, flatLit P C = false → (∀ c r, c < 7 → r < g.T → P' c r → Cs P c r) →
      FlatOK g.T P' (Cov g (dec B x)) := fun h hP => (flat_ok h).weaken hP fun c r _ h => (hCc c r h).2
  have cf : ∀ {P V : Nat}, canLit P V C = false → flatLit P C = false := fun h => by
    rw [canLit_eq] at h; rw [flatLit_eq]; exact canBitPar19_false_flatBitPar19 h
  refine ⟨flat (cf h1) fun c r hc' _ h => wp_ok12 hc hv hc' h, (can_ok (T := g.T) h1).2.weaken fun c r hc' h => wv_ok12 hc hv hc' h, ?_⟩
  intro c h7
  obtain ⟨P, V, h3, hP, hV⟩ := h2 c h7
  have hTc := hv.hT c h7
  refine ⟨fun ha => ?_, fun hib hpa => ?_, fun hk => ?_⟩
  · have hna : (!(ansF12 cfg B x c)) = true := by
      rw [Bool.not_eq_true']
      cases hb : ansF12 cfg B x c
      · rfl
      · exact absurd ((ans_ok12 hc hv h7).mp hb) ha
    have e1 : exPF12 cfg B x pa c = Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) (colH9 x c)) := by unfold exPF12; rw [ite_eq_left hna]
    have e2 : exVF12 cfg B x c = Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) (colH9 x c)) := by unfold exVF12; rw [ite_eq_left hna]
    rw [e1] at hP; rw [e2] at hV
    refine ⟨flat (cf h3) fun c' r hc' _ h => hP c' r (h.imp (wp_ok12 hc hv hc') fun h => (cs_bit (by omega)).mpr h),
      (can_ok (T := g.T) h3).2.weaken fun c' r hc' h => hV c' r (h.imp (wv_ok12 hc hv hc') fun h => (cs_bit (by omega)).mpr h)⟩
  · have hibt : ibF12 cfg B x c = true := by rw [ib_eq12, cfg_eq hc.c]; exact hv.ib c h7 hib.1 hib.2
    have hna : ¬ (!(ansF12 cfg B x c)) = true := by
      rw [Bool.not_eq_true', Bool.not_eq_false]; exact (ans_ok12 hc hv h7).mpr (Or.inr (Or.inr hib.2))
    have el : leaveTarget78 cfg.R (colH9 x c) = leaveT g.R (colH9 x c) := by
      unfold leaveTarget78 leaveT; rw [hc.R]
      by_cases h : colH9 x c = g.R + 1
      · rw [ite_eq_left h, ite_eq_left (beq_t.mpr h)]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (beq_t.mp h'))]
    have hcl : canLeave78 cfg.R (colH9 x c) (pa c) (ibF12 cfg B x c) = true := by
      unfold canLeave78
      rw [hibt, ite_eq_right (by decide)]
      dsimp only
      rw [el, Bool.or_eq_true, beq_t, ble_t]; exact hpa
    have e1 : exPF12 cfg B x pa c = Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) (leaveT g.R (colH9 x c))) := by
      unfold exPF12; rw [ite_eq_right hna, ite_eq_left hcl, el]
    rw [e1] at hP
    have hlt : leaveT g.R (colH9 x c) < 19 := by unfold leaveT; split <;> omega
    exact flat (cf h3) fun c' r hc' _ h => hP c' r (h.imp (wp_ok12 hc hv hc') fun h => (cs_bit hlt).mpr h)
  · rw [hc.un] at hk; cases hk

end C4W7.Block
