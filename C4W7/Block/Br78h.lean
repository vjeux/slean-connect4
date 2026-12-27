import C4W7.Block.Br78g

/-!
# 接检查器（八）：白的每一步都查过 (`C4W7.Block.Br78h`)
-/

namespace C4W7.Block

open C4W7 C4W7.PackTree C4W7.Check78Core

variable {g : BCfg} {cfg : C78Cfg} {dag : C78Dag} {B x : Nat}

theorem ib_congr {tB tH d : Nat} (hR : cfg.R + 1 < 19) (hh : colH9 tH d = colH9 x d) (hf : colF9 tH d = colF9 x d) (hm : colM9 tH d = colM9 x d)
    (hB : ∀ r, Cs tB d r ↔ Cs B d r) : ibF cfg tB tH d = ibF cfg B x d := by
  have e1 : hasBit19 tB d cfg.R = hasBit19 B d cfg.R := by
    rw [Bool.eq_iff_iff, cs_hasBit (by omega), cs_hasBit (by omega)]; exact hB _
  have e2 : twoBlackCol tB cfg.R d = twoBlackCol B cfg.R d := by
    rw [Bool.eq_iff_iff, cs_two hR, cs_two hR, hB, hB]
  unfold ibF inBlock78
  dsimp only
  rw [hh, hf, hm, e1, e2]

theorem or7_congr {a b : Nat → Nat} (h : ∀ i, i < 7 → a i = b i) : or7 a = or7 b := by
  unfold or7
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega), h 6 (by omega)]

theorem set_set {c h1 f1 m1 h' f' m' : Nat} (a1 : h1 < 32) (a2 : f1 < 4) (a3 : m1 < 4) (b1 : h' < 32) (b2 : f' < 4) (b3 : m' < 4) :
    setColHFM (setColHFM x c h1 f1 m1) c h' f' m' = setColHFM x c h' f' m' := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_set9 b1 b2 b3, testBit_set9 b1 b2 b3, testBit_set9 a1 a2 a3]
  by_cases h : 9 * c ≤ i ∧ i < 9 * c + 9
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]

theorem act_ok {pa pl : Nat → Nat} (hg : g.Ok) (hc : CfgR g dag.cfg) (hk : g.known = true) (hv : Val g B x) {i : Nat} (hi : i ≤ dag.numNodes)
    {c p p' : Nat} (h7 : c < 7) {sym ok : Bool} (hS : SafeOK g (dec B x) pa pl c)
    (h : stepActionCol78 dag i B (earlyF dag.cfg B (colH9 x)) x sym c (colH9 x c) (colF9 x c) (colM9 x c)
      (ansF dag.cfg B x c) (ibF dag.cfg B x c) (pa c) p = some (ok, p')) :
    (sym = true ∧ 4 ≤ c) ∨ ActOK g (QD g dag) (dec B x) pa pl c := by
  obtain ⟨hC, hL, hRT⟩ := hg.kn hk
  have hR := hc.R12
  have h18 := hc.T18
  have R2 := hg.R2
  have C2 := hg.C2
  have eR := hc.R
  have hcfg := cfg_eq hc
  have hhc := hv.hT c h7
  have hf4 := colF9_lt x c
  have hm4 := colM9_lt x c
  have hAns := ans_ok hc hC hv h7
  -- 除第 `c` 列外都没动时，`TV` 成立
  have tv : ∀ {tB h' f' m' fr0 : Nat}, Bd tB → (∀ d r, d ≠ c → (Cs tB d r ↔ Cs B d r)) → h' ≤ g.T → f' < 4 → m' < 4 →
      (f' = 0 → h' ≤ g.R ∨ g.R + 5 ≤ h') → (2 ≤ m' → g.R + 2 ≤ h') → (fr0 < 7 → fr0 = c ∧ h' = g.R) →
      TV g dag.cfg tB (setColHFM x c h' f' m') fr0 := by
    intro tB h' f' m' fr0 a1 a2 a3 a4 a5 a6 a7 a8
    have a3' : h' < 32 := by omega
    refine ⟨a1, fun d hd => ?_, fun d hd hf => ?_, fun d hd hm => ?_, fun h => ?_⟩
    · rw [colH9_set a3' a4 a5]; split
      · exact a3
      · exact hv.hT d hd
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
        rw [ib_congr (by omega) e1 e2 e3 (fun r => a2 d r hdc), e1, hcfg]
        exact hv.sh d hd hf
    · rw [colM9_set a3' a4 a5] at hm
      rw [colH9_set a3' a4 a5]
      by_cases hdc : d = c
      · rw [ite_eq_left hdc] at hm ⊢; exact a7 hm
      · rw [ite_eq_right hdc] at hm ⊢; exact hv.m2 d hd hm
    · obtain ⟨h1, h2⟩ := a8 h
      rw [h1, colH9_set a3' a4 a5, ite_eq_left rfl]; exact h2
  have fset : ∀ {h' f' m' : Nat}, h' ≤ g.T → f' < 4 → m' < 4 →
      (∀ d, d < 7 → colH9 (setColHFM x c h' f' m') d = if d = c then h' else colH9 x d) ∧
      (∀ d, d < 7 → FS (if d = c then f' else colF9 x d) (colF9 (setColHFM x c h' f' m') d)) ∧
      (∀ d, d < 7 → colM9 (setColHFM x c h' f' m') d = if d = c then m' else colM9 x d) := by
    intro h' f' m' a3 a4 a5
    have a3' : h' < 32 := by omega
    exact ⟨fun d _ => colH9_set a3' a4 a5, fun d _ => by rw [colF9_set a3' a4 a5]; exact Or.inl rfl, fun d _ => colM9_set a3' a4 a5⟩
  unfold stepActionCol78 at h
  dsimp only at h
  cases ha : ansF dag.cfg B x c
  · -- 开放落子
    have hna : ¬ Ans g (colH9 x c) (colF9 x c) := fun h => by rw [hAns.mpr h] at ha; cases ha
    rw [ha] at h
    simp only [Bool.not_false, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false, ite_true] at h
    split at h
    · rename_i hs; rw [Bool.and_eq_true, ble_t] at hs; exact Or.inl hs
    · right
      have f0 : colF9 x c = 0 := Classical.byContradiction fun h => hna (Or.inl h)
      have hh : colH9 x c < g.T := by rw [← hC]; exact Nat.lt_of_not_le fun h => hna (Or.inr (Or.inl h))
      have hnb : ¬ InB g.R (colH9 x c) := fun h => hna (Or.inr (Or.inr h))
      have hsh : colH9 x c < g.R ∨ g.R + 5 ≤ colH9 x c := by
        have h1 := hv.sh c h7 f0
        rw [← hcfg] at h1
        unfold InB at hnb
        rcases h1 with a | a | a
        · omega
        · omega
        · exact absurd ((ib_ok hc a).2) hnb
      split at h
      · cases h
      · rename_i pn hr
        obtain ⟨s1, s2, s3⟩ := fset (h' := colH9 x c + 1) (f' := colF9 x c) (m' := colM9 x c) (by omega) hf4 hm4
        have hE : earlyF dag.cfg B (colH9 x) = earlyF dag.cfg B (colH9 (setColHFM x c (colH9 x c + 1) (colF9 x c) (colM9 x c))) := by
          unfold earlyF
          split
          · rfl
          · refine or7_congr fun d hd => ?_
            rw [s1 d hd]
            by_cases hdc : d = c
            · subst hdc
              rw [ite_eq_left rfl]
              have e2 : Nat.add dag.cfg.R 2 = g.R + 2 := by rw [eR]
              unfold InB at hnb
              rw [e2, beq_f.mpr (by omega : colH9 x d ≠ g.R + 2), beq_f.mpr (by omega : colH9 x d + 1 ≠ g.R + 2)]
            · rw [ite_eq_right hdc]
        have hfr : ∀ {q : Nat}, q = (if Nat.beq (Nat.add (colH9 x c) 1) dag.cfg.R then c else 7) → (q < 7 → q = c ∧ colH9 x c + 1 = g.R) ∧ (q = c ∨ 7 ≤ q) := by
          intro q hq
          by_cases h1 : colH9 x c + 1 = g.R
          · rw [ite_eq_left (beq_t.mpr (by rw [eR]; exact h1))] at hq
            exact ⟨fun _ => ⟨hq, h1⟩, Or.inl hq⟩
          · rw [ite_eq_right (fun h => h1 (by have := beq_t.mp h; rw [eR] at this; exact this))] at hq
            exact ⟨fun h => by omega, Or.inr (by omega)⟩
        have hfr := hfr rfl
        have hrep := reply_ok ⟨hg, hc, hk, tv hv.bd (fun _ _ _ => Iff.rfl) (by show colH9 x c + 1 ≤ g.T; omega) hf4 hm4
          (fun _ => by show colH9 x c + 1 ≤ g.R ∨ g.R + 5 ≤ colH9 x c + 1; omega)
          (fun h => by have := hv.m2 c h7 h; show g.R + 2 ≤ colH9 x c + 1; omega) hfr.1, hi⟩ (fun _ => hE) hr
        obtain ⟨k1, k2⟩ := hS.opn hna
        refine ⟨fun _ => ⟨k1, k2, _, _, mkUpd h7 (fun _ _ _ => Iff.rfl) (fun r => ?_) s1 (f' := 0) ?_ s3, hfr.2, hrep⟩,
          fun hib => absurd (Or.inr (Or.inr hib.2)) hna, fun hf => absurd (Or.inl ?_) hna⟩
        · rw [dec_B]
        · intro d hd; have := s2 d hd; rw [f0] at this ⊢; exact this
        · rcases hf with hf | hf
          · intro h; have hf : colF9 x c = 3 := hf; omega
          · rw [hk] at hf; exact absurd hf.1 (by decide)
  · -- 只应不攻的列：用尽或走出块
    have hA := hAns.mp ha
    rw [ha] at h
    simp only [Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_eq_true, ite_false] at h
    have T1 : Nat.sub dag.cfg.T 1 = g.T - 1 := by rw [hc.T]; rfl
    cases hcl : (Nat.beq (colF9 x c) 3 && live78 dag.cfg.T (colH9 x c) (colF9 x c) && isOddN (colH9 x c) && Nat.beq (pa c) 0)
    · rw [hcl] at h
      simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ite_false] at h
      have hnoc : colF9 x c = 3 → colH9 x c % 2 = 1 → pa c = 0 → colH9 x c < g.T → False := by
        intro h1 h2 h3 h4
        have : (Nat.beq (colF9 x c) 3 && live78 dag.cfg.T (colH9 x c) (colF9 x c) && isOddN (colH9 x c) && Nat.beq (pa c) 0) = true := by
          rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_t, live_t, odd_t, beq_t, hc.T]
          exact ⟨⟨⟨h1, Or.inr h1, h4⟩, h2⟩, h3⟩
        rw [this] at hcl; cases hcl
      have closA : ∀ {Z : Prop}, (colF9 x c = 3 ∨ (g.known = false ∧ colF9 x c = 0 ∧ g.CAP ≤ colH9 x c)) → colH9 x c % 2 = 1 → pa c = 0 →
          (g.known = true → colH9 x c < g.T) → Z := by
        intro Z hf ho hpa hT
        rcases hf with hf | hf
        · exact (hnoc hf ho hpa (hT hk)).elim
        · rw [hk] at hf; exact absurd hf.1 (by decide)
      cases hlv : canLeave78 dag.cfg.R (colH9 x c) (pa c) (ibF dag.cfg B x c)
      · -- 没有动作
        refine Or.inr ⟨fun h => absurd hA h, fun hib hpa => ?_, closA⟩
        exfalso
        have hibt : ibF dag.cfg B x c = true := by rw [hcfg]; exact hv.ib c h7 hib.1 hib.2
        unfold canLeave78 at hlv
        rw [hibt, ite_eq_right (by decide)] at hlv
        dsimp only at hlv
        rw [Bool.or_eq_false_iff, beq_f, ble_f] at hlv
        have el : leaveTarget78 dag.cfg.R (colH9 x c) = leaveT g.R (colH9 x c) := by
          unfold leaveTarget78 leaveT; rw [eR]
          by_cases h : colH9 x c = g.R + 1
          · rw [ite_eq_left h, ite_eq_left (beq_t.mpr h)]
          · rw [ite_eq_right h, ite_eq_right (fun h' => h (beq_t.mp h'))]
        rw [el] at hlv
        have eh : (dec B x).h c = colH9 x c := rfl
        rw [eh] at hpa; omega
      · rw [hlv] at h
        simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
        split at h
        · rename_i hs; rw [Bool.and_eq_true, ble_t] at hs; exact Or.inl hs
        · right
          have hib : InBlk g.R (colH9 x c) (colF9 x c) := by
            refine ib_ok hc (cfg := dag.cfg) (B := B) ?_
            cases hb : ibF dag.cfg B x c
            · unfold canLeave78 at hlv; rw [hb] at hlv; exact absurd hlv (by simp)
            · rfl
          have f0 := hib.1
          have el : leaveTarget78 dag.cfg.R (colH9 x c) = leaveT g.R (colH9 x c) := by
            unfold leaveTarget78 leaveT; rw [eR]
            by_cases h : colH9 x c = g.R + 1
            · rw [ite_eq_left h, ite_eq_left (beq_t.mpr h)]
            · rw [ite_eq_right h, ite_eq_right (fun h' => h (beq_t.mp h'))]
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
            have hrep := reply_ok ⟨hg, hc, hk, tv (bd_lor hv.bd ba) hBo (by omega) hf4 hm4 (fun _ => by omega) (fun _ => by omega)
              (fun h => absurd h (by omega)), hi⟩ (fun h => by cases h) hr
            refine ⟨fun h => absurd hA h, fun _ hpa => ⟨hS.leave hib hpa, _, 7, (dec (Nat.lor B a) 0).B c, fun r => ?_,
              mkUpd h7 hBo (fun r => ?_) s1 (f' := 0) ?_ s3, Or.inr (Nat.le_refl _), hrep⟩, closA⟩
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
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_t, live_t, odd_t, beq_t, hc.T] at hcl
      obtain ⟨⟨⟨h1, _, h4⟩, h2⟩, h3⟩ := hcl
      split at h
      · rename_i hs; rw [Bool.and_eq_true, ble_t] at hs; exact Or.inl hs
      · right
        rw [T1, eR] at h
        obtain ⟨a, ea, ba, ca⟩ := climb_spec (B := B) (x := x) (R := g.R) (c := c) (last := g.T - 1) (by omega) (by omega) h7
        rw [ea, hc.T] at h
        dsimp only at h
        split at h
        · cases h
        · rename_i pn hr
          have hBo : ∀ d r, d ≠ c → (Cs (Nat.lor B a) d r ↔ Cs B d r) := fun d r hne => by
            rw [cs_lor, ca]; exact ⟨fun h => h.resolve_right fun h => hne h.1, Or.inl⟩
          rw [set_set (by omega) hf4 hm4 (by omega) (by omega) hm4] at hr
          obtain ⟨s1, s2, s3⟩ := fset (h' := g.T) (f' := 1) (m' := colM9 x c) (Nat.le_refl _) (by omega) hm4
          have hrep := reply_ok ⟨hg, hc, hk, tv (bd_lor hv.bd ba) hBo (Nat.le_refl _) (by omega) hm4 (fun h => by omega) (fun _ => by omega)
            (fun h => absurd h (by omega)), hi⟩ (fun h => by cases h) hr
          have ecl : closeL g ((dec B x).h c) = g.T - 1 := by unfold closeL; rw [hk]; rfl
          refine ⟨fun h => absurd hA h, fun hib => absurd hib.1 (fun h => by have h : colF9 x c = 0 := h; omega), fun _ _ _ _ =>
            ⟨fun _ => hS.clos hk h1 h2 h3, _, (dec (Nat.lor B a) 0).B c, fun r => ?_, mkUpd h7 hBo (fun r => ?_) ?_ s2 s3, hrep⟩⟩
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
            rw [s1 d hd, ecl]
            have : g.T - 1 + 1 = g.T := by omega
            rw [this]

/-! ## 整个节点 -/

variable {pa pl : Nat → Nat}

theorem acts_ok {i early : Nat} {sym : Bool} {psB ps' : Nat} (h : actsF dag i B x early sym pa psB = some ps') :
    ∀ c, c < 7 → ∃ p ok p', stepActionCol78 dag i B early x sym c (colH9 x c) (colF9 x c) (colM9 x c)
      (ansF dag.cfg B x c) (ibF dag.cfg B x c) (pa c) p = some (ok, p') := by
  unfold actsF at h
  dsimp only at h
  split at h; · cases h
  rename_i e0
  split at h; · cases h
  rename_i e1
  split at h; · cases h
  rename_i e2
  split at h; · cases h
  rename_i e3
  split at h; · cases h
  rename_i e4
  split at h; · cases h
  rename_i e5
  split at h; · cases h
  rename_i e6
  intro c hc
  match c, hc with
  | 0, _ => exact ⟨_, _, _, e0⟩
  | 1, _ => exact ⟨_, _, _, e1⟩
  | 2, _ => exact ⟨_, _, _, e2⟩
  | 3, _ => exact ⟨_, _, _, e3⟩
  | 4, _ => exact ⟨_, _, _, e4⟩
  | 5, _ => exact ⟨_, _, _, e5⟩
  | 6, _ => exact ⟨_, _, _, e6⟩
  | _ + 7, h => omega

theorem dblF_ok (hg : g.Ok) (hc : CfgR g cfg) (hk : g.known = true) (hv : Val g B x) {am : Bool} {psB ps' : Nat}
    (h : dblF cfg B x (earlyF cfg B (colH9 x)) am psB = some ps') : DblOK g (dec B x) := by
  obtain ⟨hC, hL, hRT⟩ := hg.kn hk
  have key : ∀ {c}, c < 7 → ¬ answered78 cfg B c (colH9 x c) (colF9 x c) (colM9 x c) = true →
      ¬ Ans g (colH9 x c) (colF9 x c) ∧ (colH9 x c ≤ g.R ∨ g.R + 4 ≤ colH9 x c) := by
    intro c h7 ha
    have ha : ¬ ansF cfg B x c = true := ha
    have hna := fun h => ha ((ans_ok hc hC hv h7).mpr h)
    refine ⟨hna, ?_⟩
    have f0 : colF9 x c = 0 := Classical.byContradiction fun h => hna (Or.inl h)
    rcases hv.sh c h7 f0 with h | h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
    · rw [← cfg_eq hc] at h
      exact absurd (Or.inr (Or.inr (ib_ok hc h).2)) hna
  unfold dblF at h
  dsimp only at h
  split at h; · cases h
  rename_i h1
  split at h; · cases h
  rename_i h2
  split at h; · cases h
  rename_i v1
  split at h; · cases h
  rename_i h3
  split at h; · cases h
  rename_i h4
  split at h; · cases h
  rename_i v2
  rw [ble_t] at h1
  rw [Bool.or_eq_true, not_or, ble_t, beq_t] at h3
  have k1 := key (Nat.lt_of_not_le h1) h2
  have k2 := key (Nat.lt_of_not_le h3.1) h4
  exact ⟨_, _, Nat.lt_of_not_le h1, Nat.lt_of_not_le h3.1, h3.2, k1.1, k2.1, (vNow hc hv.bd (Nat.lt_of_not_le h1) v1 k1.2).2.2,
    (vNow hc hv.bd (Nat.lt_of_not_le h3.1) v2 k2.2).2.2⟩

theorem pois_ok (hc : CfgR g cfg) (hL : g.LOW = g.T) (hB : Bd B) {am : Bool} {ps : Nat}
    {pa0 pa1 pa2 pa3 pa4 pa5 pa6 pl0 pl1 pl2 pl3 pl4 pl5 pl6 psB : Nat}
    (h : poisF cfg B x (earlyF cfg B (colH9 x)) am ps = some (pa0, pa1, pa2, pa3, pa4, pa5, pa6, pl0, pl1, pl2, pl3, pl4, pl5, pl6, psB)) :
    ∀ c, c < 7 → PoiOK g (dec B x) c (vec7 pa0 pa1 pa2 pa3 pa4 pa5 pa6 c) (vec7 pl0 pl1 pl2 pl3 pl4 pl5 pl6 c) := by
  unfold poisF at h
  dsimp only at h
  split at h
  · cases h
    intro c hc
    have e : vec7 0 0 0 0 0 0 0 c = 0 := by unfold vec7; split <;> rfl
    rw [e]; exact ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩
  · split at h
    · split at h
      · rename_i h1
        have h1 := and7_iff.mp h1
        cases h
        intro c h7
        have := fast_ok hc (by rw [hL]; exact id) hB h7 (h1 c h7)
        match c, h7 with
        | 0, _ => exact this
        | 1, _ => exact this
        | 2, _ => exact this
        | 3, _ => exact this
        | 4, _ => exact this
        | 5, _ => exact this
        | 6, _ => exact this
        | _ + 7, h => omega
      · cases h
    · split at h; · cases h
      rename_i e0
      split at h; · cases h
      rename_i e1
      split at h; · cases h
      rename_i e2
      split at h; · cases h
      rename_i e3
      split at h; · cases h
      rename_i e4
      split at h; · cases h
      rename_i e5
      split at h; · cases h
      rename_i e6
      cases h
      intro c h7
      match c, h7 with
      | 0, _ => exact ext_ok hc hB (by rw [hL]; exact id) (by omega) e0
      | 1, _ => exact ext_ok hc hB (by rw [hL]; exact id) (by omega) e1
      | 2, _ => exact ext_ok hc hB (by rw [hL]; exact id) (by omega) e2
      | 3, _ => exact ext_ok hc hB (by rw [hL]; exact id) (by omega) e3
      | 4, _ => exact ext_ok hc hB (by rw [hL]; exact id) (by omega) e4
      | 5, _ => exact ext_ok hc hB (by rw [hL]; exact id) (by omega) e5
      | 6, _ => exact ext_ok hc hB (by rw [hL]; exact id) (by omega) e6
      | _ + 7, h => omega

theorem sym_ok {s196 : Nat} (h : s196 = mirrorState196 s196) : SymS (dec196 s196) := by
  have := dec_mirror s196
  rw [← h] at this
  exact fun c hc => this c hc

/-- **一个状态的检查通过 ⇒ 该状态的归纳步。** -/
theorem step_ok (hg : g.Ok) (hc : CfgR g dag.cfg) (hk : g.known = true) {i s196 ps ps' N : Nat} (hi : i ≤ dag.numNodes)
    (h : check78Step dag i s196 ps = some ps') (hQ : ∀ u, QD g dag u → (∀ N', N' < N → WinN g N' u) ∨ BadB g u)
    (hself : ∀ N', N' < N → WinN g N' (dec196 s196)) : WinN g N (dec196 s196) := by
  obtain ⟨hC, hL, hRT⟩ := hg.kn hk
  have hTe : g.T % 2 = 0 := by have := hg.C2; omega
  rw [step_eq] at h
  have eB : Nat.land s196 mask133 = state196B s196 := rfl
  have eH : Nat.land (Nat.shiftRight s196 133) mask63 = state196HFM s196 := rfl
  have eD : dec196 s196 = dec (state196B s196) (state196HFM s196) := rfl
  rw [eB, eH] at h
  rw [eD] at hself ⊢
  have hsy : s196 = mirrorState196 s196 → SymS (dec (state196B s196) (state196HFM s196)) := sym_ok
  generalize state196B s196 = B at h hself hsy ⊢
  generalize state196HFM s196 = x at h hself hsy ⊢
  unfold stepF at h
  dsimp only at h
  split at h; · cases h
  rename_i hv
  have hv := valid_ok hc (by simpa using hv)
  split at h; · cases h
  split at h; · cases h
  rename_i hp
  have hpoi := pois_ok hc hL hv.bd hp
  generalize vec7 _ _ _ _ _ _ _ = pa at h hpoi
  generalize vec7 _ _ _ _ _ _ _ = pl at h hpoi
  unfold tailF at h
  dsimp only at h
  have hCc : ∀ c r, Cs (covF dag.cfg.T dag.cfg.R B (colH9 x) (colM9 x) (Nat.beq (xF dag.cfg.R (colH9 x) (colM9 x)) 0)) c r →
      c < 7 ∧ Cov g (dec B x) c r := fun c r h => cs_cov hc hv h
  split at h
  · rw [plan_eq] at h
    obtain ⟨mm, y, both, bo, E, n, hD⟩ := planF_ok hg hc hk hv hCc h
    exact plan_sound hg hpoi hD N
  · split at h; · cases h
    rename_i hs
    obtain ⟨b1, b2, b3⟩ := safeOK_of hc hk hC hTe hv hCc (by simpa using hs)
    have hBase : BaseOK g (dec B x) pa pl := ⟨hpoi, b1, b2⟩
    split at h
    · exact dbl_sound hg hBase b3 (dblF_ok hg hc hk hv h) N
    · split at h
      · split at h; · cases h
        rename_i hsym
        have hsym : Nat.beq (Nat.land (Nat.shiftRight ps 2) 1) 1 = true → s196 = mirrorState196 s196 := by
          intro h1
          rw [h1, Bool.true_and, Bool.not_eq_true', Bool.not_eq_false, beq_t] at hsym; exact hsym
        have ha := acts_ok h
        refine node_sound hg hQ hself hBase fun c h7 => ?_
        obtain ⟨p, ok, p', h1⟩ := ha c h7
        rcases act_ok hg hc hk hv hi h7 (b3 c h7) h1 with ⟨h2, h3⟩ | h2
        · obtain ⟨p, ok, p', h1⟩ := ha (6 - c) (by omega)
          rcases act_ok hg hc hk hv hi (by omega) (b3 (6 - c) (by omega)) h1 with ⟨_, h4⟩ | h4
          · omega
          · exact Or.inr ⟨hsy (hsym h2), h4⟩
        · exact Or.inl h2
      · cases h

end C4W7.Block
