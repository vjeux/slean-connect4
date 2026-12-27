import C4W7.Block.Br12d

/-!
# 接 `check12`（五）：`checkPlan12` 通过 ⇒ 计划条件成立 (`C4W7.Block.Br12e`)
-/

namespace C4W7.Block

open C4W7 C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

variable {g : BCfg} {cfg : C12Cfg} {B x : Nat} {pa pl : Nat → Nat}

theorem cs_owP12 (hc : C12R g cfg) {c r : Nat}
    (ho : OwnC g (colH9 x c) (colF9 x c) (colM9 x c) (pa c) (pl c) True r) : Cs (owPF12 cfg B x pa pl c) c r :=
  cs_own12 hc (ib_ok12 hc) (by simpa using ho)

theorem cs_ul12 (hc : C12R g cfg) {c r : Nat} (h : UUc g (colH9 x c) r) : Cs (ulF12 (colH9 x) c) c r := by
  have hT := hc.T
  unfold ulF12
  refine (cs_col (low_range (by omega))).mpr ⟨rfl, ?_⟩
  rw [testBit_rangeMask, decide_eq_true_iff]
  have := h.1
  exact ⟨h.2.1, by omega⟩

/-- 只剩已翻列的补充格。 -/
theorem cs_e0 (hc : C12R g cfg) {m y c r : Nat} (hy : y = g.R + 4) (hm : colF9 x m = 0) :
    Cs (e0F12 cfg.R B x m y) c r ↔ c < 7 ∧ E0s g (dec B x) c r := by
  have ef : (dec B x).f c = colF9 x c := rfl
  have eh : (dec B x).h c = colH9 x c := rfl
  unfold e0F12 E0s
  rw [ite_eq_left (beq_t.mpr (by rw [hc.R]; exact hy)), ef, eh, dec_B]
  have e : or7 (rowRNow78 cfg.R B x m) = or7 (rowRNow78 cfg.asC78.R B x m) := rfl
  rw [e, cs_rowN hc.c]
  unfold TbC
  rw [hc.nf]
  constructor
  · rintro ⟨h7, h2, _, h3, h4, h1⟩
    exact ⟨h7, h1, Or.inr ⟨h2, h3, h4⟩⟩
  · rintro ⟨h7, h1, h2 | ⟨h2, h3, h4⟩⟩
    · cases h2.1
    · exact ⟨h7, h2, fun h => by rw [h, hm] at h2; omega, h3, h4, h1⟩

/-- **计划检查通过 ⇒ `PlanD`。** -/
theorem planF_ok12 (hc : C12R g cfg) (hv : Val g B x) (hcap : ∀ c, c < 7 → colH9 x c ≤ g.CAP + 1) {C ps ps' : Nat} {am : Bool}
    (hCc : ∀ c r, Cs C c r → c < 7 ∧ Cov g (dec B x) c r)
    (h : planF12 cfg B (wF cfg.R B (colH9 x) (colM9 x)) (xF cfg.R (colH9 x) (colM9 x)) x C am pa pl ps = some ps') :
    ∃ mm y both bo E n, PlanD g (dec B x) pa pl mm y both bo E n := by
  have hR := hc.c.R12
  have hT18 := hc.T
  have h18 := hc.c.T18
  have hun := hc.un
  have h14 := hc.C14
  have hL := hc.L
  have hoddT : ∀ c, c < 7 → colH9 x c % 2 = 1 → colH9 x c < 18 := fun c h7 _ => by have := hcap c h7; omega
  unfold planF12 at h
  dsimp only at h
  generalize Nat.land (Nat.shiftRight ps 1) 7 = m at h
  generalize Nat.shiftRight ps 4 = ps1 at h
  split at h
  · cases h
  rename_i hm7
  have hm7 : m < 7 := Nat.lt_of_not_le fun h => hm7 (ble_t.mpr h)
  have eE : ∀ c, c < 7 → TbC g ((dec B x).B c) → E0s g (dec B x) c g.R := fun c _ h => ⟨rfl, Or.inl h⟩
  have eF : ∀ c, c < 7 → (dec B x).f c = 2 → (dec B x).h c = g.R + 1 → (dec B x).B c g.R = 1 → E0s g (dec B x) c g.R :=
    fun c _ h1 h2 h3 => ⟨rfl, Or.inr ⟨h1, h2, h3⟩⟩
  split at h
  · -- 模式一
    split at h
    · cases h
    · rename_i hbm
      have hbm : (add7 (frzF 18 (colH9 x) (colF9 x) pa)).testBit m = true := by
        rw [← land_bit]
        cases hz : Nat.beq (Nat.land (add7 (frzF 18 (colH9 x) (colF9 x) pa)) (Nat.shiftLeft 1 m)) 0
        · rfl
        · exact absurd hz hbm
      split at h
      · rename_i h1
        rw [Bool.and_eq_true, Bool.not_eq_true'] at h1
        obtain ⟨h1, h2⟩ := h1
        have c1 := h1
        have c2 : ∀ P, canUpperExtra78 cfg.asC78 P 0 C = false := fun P => rfl
        have hX : ¬ XX g 7 0 := fun h => absurd h.1 (by omega)
        have hCc' : ∀ c r, Cs C c r → C2 g (dec B x) 7 0 c r := fun c r h => ⟨(hCc c r h).2, fun h' => by have := (hCc c r h).1; omega⟩
        have hP : ∀ c r, c < 7 → r < g.T → P0s g (dec B x) pa pl 7 0 c r → Cs (Nat.lor (Nat.lor (wF cfg.R B (colH9 x) (colM9 x))
            (xF cfg.R (colH9 x) (colM9 x))) (or7 (owPF12 cfg B x pa pl))) c r := by
          rintro c r h7 _ (h | ⟨_, h⟩ | ⟨h, _⟩)
          · exact cs_lor.mpr (Or.inl (cs_wx hc.c hv h7 h))
          · exact cs_lor.mpr (Or.inr (cs_or7.mpr ⟨c, h7, cs_owP12 hc h⟩))
          · omega
        have hV : ∀ c r, c < 7 → V0s g (dec B x) pa pl 7 0 c r → Cs (Nat.lor (wF cfg.R B (colH9 x) (colM9 x))
            (or7 fun c => Nat.land (owPF12 cfg B x pa pl c) (nextCell12 cfg.R c (colH9 x c) (colM9 x c)))) c r := by
          rintro c r h7 (h | ⟨_, h1, h2, h3⟩ | ⟨h, _⟩)
          · exact cs_lor.mpr (Or.inl (cs_w hc.c hv h7 h))
          · refine cs_lor.mpr (Or.inr (cs_or7.mpr ⟨c, h7, cs_land.mpr ⟨cs_owP12 hc h3, ?_⟩⟩))
            have hT := h3.1
            rw [h1] at hT ⊢
            exact cs_next12 hc hT h2
          · omega
        refine ⟨7, 0, _, _, E0s g (dec B x), 4, ⟨fun h => absurd h (by omega), fun c r h => h.1, ?_, fun h => absurd h (by omega), ?_, ?_, eE, eF,
          safeP_of hc.c (by omega) (can_ok c1).1 (can_ok (T := g.T) c1).2 (c2 _) hCc' hP hV (fun h => absurd h hX),
          tempo_ok12 (s := dec B x) hc.c hun (by omega) hCc' ?_ (fun h => absurd h hX) 4 _ _ _ _ _
            (fun c => (Nat.sub (add7 (oddF 18 (colH9 x) (colF9 x))) (add7 (frzF 18 (colH9 x) (colF9 x) pa))).testBit c = true)
            (fun c => (Nat.sub (add7 (frzF 18 (colH9 x) (colF9 x) pa)) (Nat.shiftLeft 1 m)).testBit c = true) _ _ _ h2
            (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) ?_ hP hV (fun h => absurd h hX)⟩⟩
        · intro c h7 _ hf ho hpa
          exact both7.mpr ⟨h7, hf, hoddT c h7 ho, ho, hpa⟩
        · rintro c h7 _ (h | h)
          · have := both7.mp h; exact ⟨this.2.1, this.2.2.2.1⟩
          · have := frz7.mp ((sub_bit hbm).mp h).1; exact ⟨this.2.1, this.2.2.2.1⟩
        · intro c h7 h
          exact (frz7.mp ((sub_bit hbm).mp h).1).2.2.2.2
        · rintro f c r hf ⟨rfl, ⟨_, h⟩ | ⟨h, _⟩⟩
          · rw [getU hf]; exact cs_ul12 hc h
          · omega
        · intro c h7 h h'
          exact (frz7.mp ((sub_bit hbm).mp h').1).2.2.2.2 (both7.mp h).2.2.2.2
      · cases h
  · -- 模式二
    generalize Nat.land ps1 31 = y at h
    split at h
    · cases h
    rename_i h1
    simp only [Bool.or_eq_true, not_or, Bool.and_eq_true, ble_t, low_eq hc, hc.R] at h1
    obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ := h1
    have a1 : ¬ ansF12 cfg B x m = true := a1
    have a1 : ¬ Ans g (colH9 x m) (colF9 x m) := fun h => a1 ((ans_ok12 hc hv hm7).mpr h)
    have a2 : colH9 x m % 2 = 0 := odd_f.mp (by simpa using a2)
    have a3 : ¬ y ≤ colH9 x m + 1 := a3
    have a4 : ¬ g.CAP + 2 ≤ y := a4
    have a5 : y % 2 = 0 := odd_f.mp (by simpa using a5)
    have a6 : ¬ (g.R ≤ y ∧ y + 1 ≤ g.R + 4) := a6
    split at h
    · cases h
    rename_i o ps3 hvb
    have hyr : y < g.R ∨ g.R + 4 ≤ y := by omega
    have hnow := vNow12 hc hv.bd hm7 hvb (by omega)
    have pm : PM g (dec B x) m y := {
      f0 := Classical.byContradiction fun h => a1 (Or.inl h)
      nc := Nat.lt_of_not_le fun h => a1 (Or.inr (Or.inl h))
      nb := fun h => a1 (Or.inr (Or.inr h))
      he := a2, ye := a5
      hy := by have : (dec B x).h m = colH9 x m := rfl; omega
      yr := hyr, yl := by omega, nw := hnow.2.2 }
    have hf0 : colF9 x m = 0 := pm.f0
    split at h
    · cases h
    rename_i h1
    rw [Bool.not_eq_true, Bool.or_eq_false_iff] at h1
    split at h
    · rename_i h2
      obtain ⟨c1, c2⟩ := h1
      have y1 : Nat.sub y 1 = y - 1 := rfl
      have h1' : colH9 x m + 2 ≤ y := by omega
      have hmine : ∀ r, MineC (colH9 x m) y r → Cs (mineF x m y) m r := by
        intro r h
        unfold mineF
        refine (cs_col (low_lor (low_land' (low_range (by omega))) (low_bit (by omega)))).mpr ⟨rfl, ?_⟩
        rw [testBit_lor, testBit_land, testBit_evenColMask, testBit_rangeMask, testBit_pow2, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff, y1]
        unfold MineC at h; omega
      have hC2 : ∀ c r, Cs (Nat.sub C (Nat.land C (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 m) (Nat.sub y 1))))) c r → C2 g (dec B x) m y c r := by
        intro c r h
        obtain ⟨h3, h4⟩ := cs_sub_land.mp h
        refine ⟨(hCc c r h3).2, fun h5 => h4 ((cs_bit (by omega)).mpr ⟨h5.1, by omega⟩)⟩
      have hP : ∀ c r, c < 7 → r < g.T → P0s g (dec B x) pa pl m y c r →
          Cs (qF (wF cfg.R B (colH9 x) (colM9 x)) (xF cfg.R (colH9 x) (colM9 x)) (mineF x m y) m (owPF12 cfg B x pa pl)) c r := by
        unfold qF
        rintro c r h7 _ (h | ⟨hne, h⟩ | ⟨rfl, h⟩)
        · exact cs_lor.mpr (Or.inl (cs_lor.mpr (Or.inl (cs_wx hc.c hv h7 h))))
        · refine cs_lor.mpr (Or.inr (cs_or7.mpr ⟨c, h7, ?_⟩))
          rw [ite_eq_right (fun h => hne (beq_t.mp h))]; exact cs_owP12 hc h
        · exact cs_lor.mpr (Or.inl (cs_lor.mpr (Or.inr (hmine r h))))
      have hV : ∀ c r, c < 7 → V0s g (dec B x) pa pl m y c r →
          Cs (vvF (wF cfg.R B (colH9 x) (colM9 x)) (mineF x m y) m (colH9 x m) (owPF12 cfg B x pa pl)
            (fun c => nextCell12 cfg.R c (colH9 x c) (colM9 x c))) c r := by
        unfold vvF
        rintro c r h7 (h | ⟨hne, h1, h2, h3⟩ | ⟨rfl, h, h'⟩)
        · exact cs_lor.mpr (Or.inl (cs_lor.mpr (Or.inl (cs_w hc.c hv h7 h))))
        · refine cs_lor.mpr (Or.inr (cs_or7.mpr ⟨c, h7, ?_⟩))
          rw [ite_eq_right (fun h => hne (beq_t.mp h))]
          refine cs_land.mpr ⟨cs_owP12 hc h3, ?_⟩
          have hT := h3.1
          rw [h1] at hT ⊢
          exact cs_next12 hc hT h2
        · refine cs_lor.mpr (Or.inl (cs_lor.mpr (Or.inr (cs_land.mpr ⟨hmine r h, cs_lor.mpr ?_⟩))))
          exact h'.imp (fun h => (cs_bit (by omega)).mpr ⟨rfl, h⟩) fun h => (cs_bit (by show colH9 x c + 1 < 19; omega)).mpr ⟨rfl, h⟩
      have hE : XX g m y → ∀ c r, c < 7 → (E0s g (dec B x) c r ↔ Cs (e0F12 cfg.R B x m y) c r) := by
        intro hX c r h7
        rw [cs_e0 hc hX.2 hf0]
        exact ⟨fun h => ⟨h7, h⟩, fun h => h.2⟩
      have hRw : XX g m y → ∀ f c r, f < 7 → c = f → (RC g (dec B x) m f c r ↔ Cs (rwF cfg.R B x m y) c r) := by
        intro hX f c r hf hcf
        have hyR := hX.2
        subst hcf
        unfold rwF RC
        rw [ite_eq_left (beq_t.mpr (by rw [hc.R]; exact hyR))]
        have e : or7 (rowRCol78 cfg.R B x m) = or7 (rowRCol78 cfg.asC78.R B x m) := rfl
        rw [e, cs_rowR hc.c]
        have eh : (dec B x).h c = colH9 x c := rfl
        rw [eh, dec_B]
        exact ⟨fun h => ⟨hf, h.2⟩, fun h => ⟨rfl, h.2⟩⟩
      have hU : ∀ f c r, f < 7 → UC g (dec B x) m y f c r → Cs (tempoGetU (upF12 x m y 0) (upF12 x m y 1) (upF12 x m y 2)
          (upF12 x m y 3) (upF12 x m y 4) (upF12 x m y 5) (upF12 x m y 6) f) c r := by
        rintro f c r hf ⟨rfl, h⟩
        rw [getU (U := upF12 x m y) hf]
        unfold upF12
        rcases h with ⟨hne, h⟩ | ⟨rfl, h⟩
        · rw [ite_eq_right (fun h => hne (beq_t.mp h).symm)]; exact cs_ul12 hc h
        · rw [ite_eq_left (beq_t.mpr rfl)]
          refine (cs_col (low_range (by omega))).mpr ⟨rfl, ?_⟩
          rw [testBit_rangeMask, decide_eq_true_iff]; exact h
      have hbo : ∀ c, (Nat.lor (Nat.sub (add7 (oddF 18 (colH9 x) (colF9 x))) (add7 (frzF 18 (colH9 x) (colF9 x) pa)))
          (Nat.shiftLeft 1 m)).testBit c = true ↔ ((c < 7 ∧ (colF9 x c = 0 ∨ colF9 x c = 3) ∧ colH9 x c < 18 ∧ colH9 x c % 2 = 1 ∧ pa c = 0) ∨ c = m) := by
        intro c
        rw [testBit_lor, Bool.or_eq_true, both7, testBit_pow2, decide_eq_true_iff]
      refine ⟨m, y, _, _, E0s g (dec B x), 4, ⟨fun _ => pm, fun c r h => h.1, ?_, ?_, ?_, ?_, eE, eF,
        safeP_of hc.c (by omega) (can_ok c1).1 (can_ok (T := g.T) c1).2 c2 hC2 hP hV hE,
        tempo_ok12 (s := dec B x) hc.c hun (by omega) hC2 hU hRw 4 _ _ _ _ _
          (fun c => (Nat.lor (Nat.sub (add7 (oddF 18 (colH9 x) (colF9 x))) (add7 (frzF 18 (colH9 x) (colF9 x) pa)))
            (Nat.shiftLeft 1 m)).testBit c = true)
          (fun c => (add7 (frzF 18 (colH9 x) (colF9 x) pa)).testBit c = true) _ _ _ h2
          (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) ?_ hP hV hE⟩⟩
      · intro c h7 _ hf ho hpa
        exact (hbo c).mpr (Or.inl ⟨h7, hf, hoddT c h7 ho, ho, hpa⟩)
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
    · cases h

end C4W7.Block
