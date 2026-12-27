import C4W7.Block.Br12f

/-!
# 接 `check12`（七）：白的每一种动作 (`C4W7.Block.Br12g`)
-/

namespace C4W7.Block

open C4W7 C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

variable {g : BCfg} {dag : C12Dag} {B x : Nat}

theorem ib_congr12 {cfg : C12Cfg} (hR : cfg.R + 1 < 19) {B' x' d : Nat} (eh : colH9 x' d = colH9 x d) (ef : colF9 x' d = colF9 x d)
    (em : colM9 x' d = colM9 x d) (hB : ∀ r, Cs B' d r ↔ Cs B d r) : ibF12 cfg B' x' d = ibF12 cfg B x d :=
  ib_congr (cfg := cfg.asC78) hR eh ef em hB

theorem act_ok12 {pa pl : Nat → Nat} {N : Nat} (hc : C12R g dag.cfg) (hv : Val g B x) (hcap : ∀ c, c < 7 → colH9 x c ≤ g.CAP + 1)
    {i : Nat} (hi : i ≤ dag.numNodes) (hQ : ∀ u, QD12 g dag u → (∀ N', N' < N → WinN g N' u) ∨ BadB g u)
    (hP : ¬ Ans g (colH9 x 3) (colF9 x 3) → ∀ low, lowered196 dag.cfg B x = some low → PairQ dag low → OpenW g N (dec B x) 3)
    {c p p' : Nat} (h7 : c < 7) {sym ok : Bool} (hS : SafeOK g (dec B x) pa pl c)
    (h : stepActionCol12 dag i B x sym c (colH9 x c) (colF9 x c) (colM9 x c)
      (ansF12 dag.cfg B x c) (ibF12 dag.cfg B x c) (pa c) p = some (ok, p')) :
    (sym = true ∧ 4 ≤ c) ∨ ActG g (QD12 g dag) N (dec B x) pa pl c := by
  have hg := hc.ok
  have hun := hc.un
  have hblk := hc.blk
  have h14 := hc.C14
  have R2 := hg.R2
  have C2 := hg.C2
  have Rp := hg.Rpos
  have eR := hc.R
  have eC := hc.C
  have hhc := hcap c h7
  have hf4 := colF9_lt x c
  have hm4 := colM9_lt x c
  have hAns := ans_ok12 hc hv h7
  -- 除第 `c` 列外都没动时，`TV12` 成立
  have tv : ∀ {tB h' f' m' fr0 : Nat}, Bd tB → (∀ d r, d ≠ c → (Cs tB d r ↔ Cs B d r)) → h' ≤ g.CAP + 1 → f' < 4 → m' < 4 →
      (f' = 0 → h' ≤ g.R ∨ g.R + 5 ≤ h') → (fr0 < 7 → fr0 = c ∧ (h' = g.R ∨ h' = g.CAP)) →
      TV12 g dag.cfg tB (setColHFM x c h' f' m') fr0 := by
    intro tB h' f' m' fr0 a1 a2 a3 a4 a5 a6 a8
    have a3' : h' < 32 := by omega
    refine ⟨a1, fun d hd => ?_, fun d hd hf => ?_, fun h => ?_⟩
    · rw [colH9_set a3' a4 a5]; split
      · exact a3
      · exact hcap d hd
    · rw [colF9_set a3' a4 a5] at hf
      by_cases hdc : d = c
      · subst hdc
        rw [ite_eq_left rfl] at hf
        rw [colH9_set a3' a4 a5, ite_eq_left rfl]
        exact (a6 hf).imp id Or.inl
      · rw [ite_eq_right hdc] at hf
        have e1 : colH9 (setColHFM x c h' f' m') d = colH9 x d := by rw [colH9_set a3' a4 a5, ite_eq_right hdc]
        have e2 : colF9 (setColHFM x c h' f' m') d = colF9 x d := by rw [colF9_set a3' a4 a5, ite_eq_right hdc]
        have e3 : colM9 (setColHFM x c h' f' m') d = colM9 x d := by rw [colM9_set a3' a4 a5, ite_eq_right hdc]
        rw [ib_congr12 (by omega) e1 e2 e3 (fun r => a2 d r hdc), e1, ib_eq12, cfg_eq hc.c]
        exact hv.sh d hd hf
    · obtain ⟨h1, h2⟩ := a8 h
      rw [h1, colH9_set a3' a4 a5, ite_eq_left rfl]; exact h2
  have fset : ∀ {h' f' m' : Nat}, h' ≤ g.CAP + 1 → f' < 4 → m' < 4 →
      (∀ d, d < 7 → colH9 (setColHFM x c h' f' m') d = if d = c then h' else colH9 x d) ∧
      (∀ d, d < 7 → FS (if d = c then f' else colF9 x d) (colF9 (setColHFM x c h' f' m') d)) ∧
      (∀ d, d < 7 → colM9 (setColHFM x c h' f' m') d = if d = c then m' else colM9 x d) := by
    intro h' f' m' a3 a4 a5
    have a3' : h' < 32 := by omega
    exact ⟨fun d _ => colH9_set a3' a4 a5, fun d _ => by rw [colF9_set a3' a4 a5]; exact Or.inl rfl, fun d _ => colM9_set a3' a4 a5⟩
  have el : leaveTarget78 dag.cfg.R (colH9 x c) = leaveT g.R (colH9 x c) := by
    unfold leaveTarget78 leaveT; rw [eR]
    by_cases h : colH9 x c = g.R + 1
    · rw [ite_eq_left h, ite_eq_left (beq_t.mpr h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (beq_t.mp h'))]
  unfold stepActionCol12 at h
  dsimp only at h
  cases ha : ansF12 dag.cfg B x c
  · -- 开放落子
    have hna : ¬ Ans g (colH9 x c) (colF9 x c) := fun h => by rw [hAns.mpr h] at ha; cases ha
    rw [ha] at h
    simp only [Bool.not_false, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false, ite_true, Bool.true_and] at h
    split at h
    · rename_i hs; rw [Bool.and_eq_true, ble_t] at hs; exact Or.inl hs
    · right
      have f0 : colF9 x c = 0 := Classical.byContradiction fun h => hna (Or.inl h)
      have hh : colH9 x c < g.CAP := Nat.lt_of_not_le fun h => hna (Or.inr (Or.inl h))
      have hnb : ¬ InB g.R (colH9 x c) := fun h => hna (Or.inr (Or.inr h))
      have hsh : colH9 x c < g.R ∨ g.R + 5 ≤ colH9 x c := by
        have h1 := hv.sh c h7 f0
        rw [← cfg_eq hc.c] at h1
        unfold InB at hnb
        rcases h1 with a | a | a
        · omega
        · omega
        · exact absurd ((ib_ok hc.c a).2) hnb
      split at h
      · cases h
      · rename_i pn hr
        obtain ⟨s1, s2, s3⟩ := fset (h' := colH9 x c + 1) (f' := colF9 x c) (m' := colM9 x c) (by omega) hf4 hm4
        have hfr : ∀ {q : Nat}, q = (if Nat.beq (Nat.add (colH9 x c) 1) dag.cfg.R || Nat.beq (Nat.add (colH9 x c) 1) dag.cfg.cap then c else 7) →
            (q < 7 → q = c ∧ (colH9 x c + 1 = g.R ∨ colH9 x c + 1 = g.CAP)) ∧ (q = c ∨ 7 ≤ q) := by
          intro q hq
          have e1 : Nat.add (colH9 x c) 1 = colH9 x c + 1 := rfl
          by_cases h1 : colH9 x c + 1 = g.R ∨ colH9 x c + 1 = g.CAP
          · rw [ite_eq_left (by rw [Bool.or_eq_true, beq_t, beq_t, eR, eC, e1]; exact h1)] at hq
            exact ⟨fun _ => ⟨hq, h1⟩, Or.inl hq⟩
          · rw [ite_eq_right (fun h => h1 (by rw [Bool.or_eq_true, beq_t, beq_t, eR, eC, e1] at h; exact h))] at hq
            exact ⟨fun h => by omega, Or.inr (by omega)⟩
        have hfr := hfr rfl
        have hrep := reply_ok12 ⟨hc, tv hv.bd (fun _ _ _ => Iff.rfl) (by show colH9 x c + 1 ≤ g.CAP + 1; omega) hf4 hm4
          (fun _ => by show colH9 x c + 1 ≤ g.R ∨ g.R + 5 ≤ colH9 x c + 1; omega) hfr.1, hi⟩ hr
        obtain ⟨k1, k2⟩ := hS.opn hna
        refine ⟨fun _ => ⟨k1, k2, ?_⟩, fun hib => absurd (Or.inr (Or.inr hib.2)) hna, fun hf => absurd ?_ hna⟩
        · rcases hrep with hrep | ⟨h3, low, hl, hq⟩
          · refine openW_reply hg hQ hna (mkUpd h7 (fun _ _ _ => Iff.rfl) (fun r => ?_) s1 (f' := 0) ?_ s3) hfr.2 hrep
            · rw [dec_B]
            · intro d hd; have := s2 d hd; rw [f0] at this ⊢; exact this
          · have h3 := beq_t.mp h3
            subst h3
            exact hP hna low hl hq
        · rcases hf with hf | hf
          · have hf : colF9 x c = 3 := hf; omega
          · exact Or.inr (Or.inl hf.2.2)
  · -- 只应不攻的列：用尽或走出块
    have hA := hAns.mp ha
    rw [ha] at h
    simp only [Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_eq_true, ite_false, Bool.false_and] at h
    cases hcl : ((Nat.beq (colF9 x c) 3 || (Nat.beq (colF9 x c) 0 && Nat.ble dag.cfg.cap (colH9 x c))) && isOddN (colH9 x c) && Nat.beq (pa c) 0)
    · rw [hcl] at h
      simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ite_false] at h
      have closA : ∀ {Z : Prop}, (colF9 x c = 3 ∨ (g.known = false ∧ colF9 x c = 0 ∧ g.CAP ≤ colH9 x c)) → colH9 x c % 2 = 1 → pa c = 0 → Z := by
        intro Z hf ho hpa
        exfalso
        have : ((Nat.beq (colF9 x c) 3 || (Nat.beq (colF9 x c) 0 && Nat.ble dag.cfg.cap (colH9 x c))) && isOddN (colH9 x c) && Nat.beq (pa c) 0) = true := by
          rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_t, beq_t, ble_t, odd_t, beq_t, eC]
          exact ⟨⟨hf.imp id (fun h => h.2), ho⟩, hpa⟩
        rw [this] at hcl; cases hcl
      cases hlv : canLeave78 dag.cfg.R (colH9 x c) (pa c) (ibF12 dag.cfg B x c)
      · -- 没有动作
        refine Or.inr ⟨fun h => absurd hA h, fun hib hpa => ?_, fun a b d _ => closA a b d⟩
        exfalso
        have hibt : ibF12 dag.cfg B x c = true := by rw [ib_eq12, cfg_eq hc.c]; exact hv.ib c h7 hib.1 hib.2
        unfold canLeave78 at hlv
        rw [hibt, ite_eq_right (by decide)] at hlv
        dsimp only at hlv
        rw [Bool.or_eq_false_iff, beq_f, ble_f] at hlv
        rw [el] at hlv
        have eh : (dec B x).h c = colH9 x c := rfl
        rw [eh] at hpa; omega
      · rw [hlv] at h
        simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
        split at h
        · rename_i hs; rw [Bool.and_eq_true, ble_t] at hs; exact Or.inl hs
        · right
          have hib : InBlk g.R (colH9 x c) (colF9 x c) := by
            refine ib_ok12 hc (B := B) ?_
            cases hb : ibF12 dag.cfg B x c
            · unfold canLeave78 at hlv; rw [hb] at hlv; exact absurd hlv (by simp)
            · rfl
          have f0 := hib.1
          have hlt : colH9 x c ≤ leaveT g.R (colH9 x c) ∧ g.R + 4 ≤ leaveT g.R (colH9 x c) ∧ leaveT g.R (colH9 x c) ≤ g.R + 5 ∧
              (leaveT g.R (colH9 x c) - colH9 x c) % 2 = 0 := by
            have := hib.2; unfold InB at this; unfold leaveT; split <;> omega
          rw [el, eR] at h
          obtain ⟨a, ea, ba, ca⟩ := climb_spec (B := B) (x := x) (R := g.R) (c := c) (last := leaveT g.R (colH9 x c)) hlt.1 (by omega) h7
          rw [ea] at h
          dsimp only at h
          split at h
          · cases h
          · rename_i pn hr
            obtain ⟨s1, s2, s3⟩ := fset (h' := leaveT g.R (colH9 x c) + 1) (f' := colF9 x c) (m' := colM9 x c) (by omega) hf4 hm4
            have hBo : ∀ d r, d ≠ c → (Cs (Nat.lor B a) d r ↔ Cs B d r) := fun d r hne => by
              rw [cs_lor, ca]; exact ⟨fun h => h.resolve_right fun h => hne h.1, Or.inl⟩
            have hfr : ∀ {q : Nat}, q = (if Nat.beq (Nat.add (leaveT g.R (colH9 x c)) 1) dag.cfg.cap then c else 7) →
                (q < 7 → q = c ∧ (leaveT g.R (colH9 x c) + 1 = g.R ∨ leaveT g.R (colH9 x c) + 1 = g.CAP)) ∧ (q = c ∨ 7 ≤ q) := by
              intro q hq
              have e1 : Nat.add (leaveT g.R (colH9 x c)) 1 = leaveT g.R (colH9 x c) + 1 := rfl
              by_cases h1 : leaveT g.R (colH9 x c) + 1 = g.CAP
              · rw [ite_eq_left (by rw [beq_t, eC, e1]; exact h1)] at hq
                exact ⟨fun _ => ⟨hq, Or.inr h1⟩, Or.inl hq⟩
              · rw [ite_eq_right (fun h => h1 (by rw [beq_t, eC, e1] at h; exact h))] at hq
                exact ⟨fun h => by omega, Or.inr (by omega)⟩
            have hfr := hfr rfl
            have hrep := (reply_ok12 ⟨hc, tv (bd_lor hv.bd ba) hBo (by omega) hf4 hm4 (fun _ => by omega) hfr.1, hi⟩ hr).resolve_right
              (fun h => by cases h.1)
            refine ⟨fun h => absurd hA h, fun _ hpa => ⟨hS.leave hib hpa, _, _, (dec (Nat.lor B a) 0).B c, fun r => ?_,
              mkUpd h7 hBo (fun r => ?_) s1 (f' := 0) ?_ s3, hfr.2, hrep⟩, fun a b d _ => closA a b d⟩
            · rw [dec_B, cs_lor, ca, dec_B]
              have eh : (dec B x).h c = colH9 x c := rfl
              have em : (dec B x).m c = colM9 x c := rfl
              rw [eh, em]
              constructor
              · rintro (h | h)
                · exact Or.inl h
                · refine Or.inr (Or.inl ⟨h.2.1, ?_, h.2.2.2.1, h.2.2.2.2⟩)
                  have := h.2.2.1
                  have h9 : r ≠ leaveT g.R (colH9 x c) := fun h' => by rw [h'] at h; omega
                  omega
              · rintro (h | h | h)
                · exact Or.inl h
                · exact Or.inr ⟨rfl, h.1, by omega, h.2.2.1, h.2.2.2⟩
                · cases h.2.2
            · rw [dec_B]
            · intro d hd; have := s2 d hd; rw [f0] at this ⊢; exact this
    · rw [hcl] at h
      simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false, ite_true] at h
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_t, beq_t, ble_t, odd_t, beq_t, eC] at hcl
      obtain ⟨⟨h1, h2⟩, h3⟩ := hcl
      have hnib : ¬ InBlk g.R (colH9 x c) (colF9 x c) := fun h => by
        have a := h.1; have b := h.2; unfold InB at b; omega
      split at h
      · rename_i hs; rw [Bool.and_eq_true, ble_t] at hs; exact Or.inl hs
      · right
        have C1 : Nat.sub dag.cfg.cap 1 = g.CAP - 1 := by rw [eC]; rfl
        by_cases hlo : colH9 x c + 1 ≤ g.CAP
        · rw [ite_eq_left (ble_t.mpr (by rw [eC]; exact hlo)), C1, eR] at h
          obtain ⟨a, ea, ba, ca⟩ := climb_spec (B := B) (x := x) (R := g.R) (c := c) (last := g.CAP - 1) (by omega) (by omega) h7
          rw [ea] at h
          dsimp only at h
          rw [colH9_set (by omega) hf4 hm4, ite_eq_left rfl] at h
          split at h
          · cases h
          · rename_i pn hr
            have hBo : ∀ d r, d ≠ c → (Cs (Nat.lor B a) d r ↔ Cs B d r) := fun d r hne => by
              rw [cs_lor, ca]; exact ⟨fun h => h.resolve_right fun h => hne h.1, Or.inl⟩
            have e9 : g.CAP - 1 + 1 = g.CAP := by omega
            rw [set_set (by omega) hf4 hm4 (by omega) (by omega) hm4, e9] at hr
            obtain ⟨s1, s2, s3⟩ := fset (h' := g.CAP) (f' := 1) (m' := colM9 x c) (by omega) (by omega) hm4
            have hrep := (reply_ok12 ⟨hc, tv (bd_lor hv.bd ba) hBo (by omega) (by omega) hm4 (fun h => by omega)
              (fun h => absurd h (by omega)), hi⟩ hr).resolve_right (fun h => by cases h.1)
            have ecl : closeL g ((dec B x).h c) = g.CAP - 1 := by
              unfold closeL; rw [hun, ite_eq_right (by decide), ite_eq_left (by show colH9 x c < g.CAP; omega)]
            refine ⟨fun h => absurd hA h, fun hib => absurd hib hnib, fun _ _ _ _ =>
              ⟨fun hk => (by rw [hun] at hk; cases hk), _, (dec (Nat.lor B a) 0).B c, fun r => ?_, mkUpd h7 hBo (fun r => ?_) ?_ s2 s3, hrep⟩⟩
            · rw [ecl, dec_B, cs_lor, ca, dec_B]
              have eh : (dec B x).h c = colH9 x c := rfl
              have em : (dec B x).m c = colM9 x c := rfl
              rw [eh, em]
              constructor
              · rintro (h | h)
                · exact Or.inl h
                · refine Or.inr (Or.inl ⟨h.2.1, ?_, h.2.2.2.1, h.2.2.2.2⟩)
                  have := h.2.2.1
                  have := h.2.2.2.1
                  omega
              · rintro (h | h | h)
                · exact Or.inl h
                · exact Or.inr ⟨rfl, h.1, by omega, h.2.2.1, h.2.2.2⟩
                · cases h.2.2
            · rw [dec_B]
            · intro d hd
              rw [s1 d hd, ecl, e9]
        · rw [ite_eq_right (fun h => hlo (by have := ble_t.mp h; rw [eC] at this; exact this))] at h
          dsimp only at h
          split at h
          · cases h
          · rename_i pn hr
            obtain ⟨s1, s2, s3⟩ := fset (h' := colH9 x c) (f' := 1) (m' := colM9 x c) hhc (by omega) hm4
            have hrep := (reply_ok12 ⟨hc, tv hv.bd (fun _ _ _ => Iff.rfl) hhc (by omega) hm4 (fun h => by omega)
              (fun h => absurd h (by omega)), hi⟩ hr).resolve_right (fun h => by cases h.1)
            have ecl : closeL g ((dec B x).h c) = colH9 x c - 1 := by
              unfold closeL; rw [hun, ite_eq_right (by decide), ite_eq_right (by show ¬ colH9 x c < g.CAP; omega)]; rfl
            refine ⟨fun h => absurd hA h, fun hib => absurd hib hnib, fun _ _ _ _ =>
              ⟨fun hk => (by rw [hun] at hk; cases hk), _, (dec B x).B c, fun r => ?_, mkUpd h7 (fun _ _ _ => Iff.rfl) (fun r => ?_) ?_ s2 s3, hrep⟩⟩
            · rw [ecl]
              have eh : (dec B x).h c = colH9 x c := rfl
              rw [eh]
              constructor
              · exact Or.inl
              · rintro (h | h | h)
                · exact h
                · omega
                · cases h.2.2
            · rw [dec_B]
            · intro d hd
              rw [s1 d hd, ecl]
              have : colH9 x c - 1 + 1 = colH9 x c := by omega
              rw [this]

end C4W7.Block
