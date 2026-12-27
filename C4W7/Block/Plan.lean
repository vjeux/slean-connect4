import C4W7.Block.PlanD

/-!
# 计划（五）：计划叶子必胜 (`C4W7.Block.Plan`)
-/

namespace C4W7.Block

open C4W7

variable {g : BCfg} {k H : Nat} {s : ASt} {pa pl : Nat → Nat} {mm y : Nat}
variable {both bo : Nat → Prop} {P V E : Nat → Nat → Prop}

/-- 致胜格：黑占到实盘 `Yr` 行就成四。 -/
theorem nowY {b b0 : Board} {φ e fr G0 : Nat → Nat} (D : MData g k H (setF s φ) b0 e fr G0) (hyr : y < g.R ∨ g.R + 4 ≤ y)
    (hw : NowW g s mm y) {b' : Board} (hv : Valid H b') (hE0 : ExtB b0 b) (hE : ExtB b b') (hy : cl (colN b' mm) (Yr g k y) = 2) :
    HasFour H b' .black := by
  have hE1 := hE0.trans hE
  have yc := yr_cases g k y
  rcases hw with ⟨h1, h⟩ | ⟨h1, h⟩ | h
  · refine lw_real D (s := setF s φ) h _ hv hE1 ?_
    have : Yr g k y = y := by omega
    rw [this] at hy; exact hy
  · refine h.real hv (2 * k) fun c r hc hb => ?_
    rcases hb with hb | ⟨rfl, rfl⟩
    · exact hE1 _ _ (bu_real (D.col c hc) hb)
    · have : Yr g k r = r + 2 * k := by omega
      rw [this] at hy; exact hy
  · exact (four_of_real D.valid (badB_real D (s := setF s φ) h)).real hv 0 fun c r _ hb => hE1 _ _ hb

/-- 白在 `c0` 落子后不成四。 -/
theorem plan_safe {b : Board} {c0 : Fin 7} (hg : g.Ok) (hH : HOk g k H) (hm : mm < 7 → PM g s mm y)
    (hPoi : ∀ c, c < 7 → PoiOK g s c (pa c) (pl c)) (hv : Valid H b) (hnb : ¬ HasFour H b .black) (hnw : ¬ HasFour H b .white)
    (I : ∀ c, c < 7 → ColI g k H s pa pl mm y both bo P V E c (colN b c)) (hE : ∀ c r, E c r → r = g.R)
    (hS : SafeP g s mm y P V E) (hl : Legal H b c0)
    (hT1 : (colN b c0.val).length + 1 = H → c0.val ≠ mm → g.known = true → ∀ r, r + 1 = g.T → P c0.val r)
    (hT2 : (colN b c0.val).length + 1 = H → c0.val ≠ mm → g.known = true → s.h c0.val + 1 = g.T → V c0.val (s.h c0.val)) :
    ¬ HasFour H (play b c0 .white) .white := by
  have hl' : (colN b c0.val).length < H := by rw [colN_fin]; exact hl
  have hPo : ∀ c, c < 7 → ∀ e fr G0, ColM g k H (s.B c) (s.h c) 3 (s.m c) (colN b c) e fr G0 →
      PoiL g k (pa c) (pl c) (s.h c) 3 (s.m c) (colN b c).length :=
    fun c hc e fr G0 M => planPoi hg hv hnb I (hPoi c hc) M
  refine white_safe' hg hH.nb hv hnb hnw hl (X := XX g mm y) (P := P) (C := C2 g s mm y) (E := E) ?_ hS.1 hS.2.2 ?_
  · intro c hc
    refine (I c hc).csafe hg hH hm hc (hPo c hc) (hE c) ?_ ?_
    · rintro rfl; exact hl'
    · rintro rfl h1 h2 h3 r h4; exact hT1 h1 h2 h3 r h4
  · exact (I c0.val c0.isLt).vert hg hH hm c0.isLt (hPo _ c0.isLt) hl' hS.2.1 hT2

/-- **计划执行必胜。** -/
theorem plan_run (hg : g.Ok) (hH : HOk g k H) (hm : mm < 7 → PM g s mm y)
    (hPoi : ∀ c, c < 7 → PoiOK g s c (pa c) (pl c)) :
    ∀ (N : Nat) (b : Board) (n : Nat) (both bo : Nat → Prop) (P V E : Nat → Nat → Prop), empties H b ≤ N → Valid H b →
      toMove b = .white → ¬ HasFour H b .white →
      (∀ c, c < 7 → ColI g k H s pa pl mm y both bo P V E c (colN b c)) → (∀ c r, E c r → r = g.R) →
      SafeP g s mm y P V E → TempoOK g s mm y n both bo P V E → Won H b := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
  intro b n both bo P V E hN hv ht hnw I hE hS hT
  by_cases hnb : HasFour H b .black
  · exact won_of_hasFour_black hnb hnw
  refine won_step_white ht hnw (not_full hH.H2 ht) fun c0 hl => ?_
  have hc0 := c0.isLt
  have hl' : (colN b c0.val).length < H := by rw [colN_fin]; exact hl
  have hv1 : Valid H (play b c0 .white) := valid_play hv hl
  have he := empties_play (p := .white) hv hl
  have ht1 := black_move (c := c0) ht
  have hcol1 : ∀ d, d ≠ c0.val → colN (play b c0 .white) d = colN b d := fun d hd => colN_play_ne hd
  have hcol0 : colN (play b c0 .white) c0.val = colN b c0.val ++ [.white] := colN_play_eq
  have hPo : ∀ c, c < 7 → ∀ e fr G0, ColM g k H (s.B c) (s.h c) 3 (s.m c) (colN b c) e fr G0 →
      PoiL g k (pa c) (pl c) (s.h c) 3 (s.m c) (colN b c).length :=
    fun c hc e fr G0 M => planPoi hg hv hnb I (hPoi c hc) M
  by_cases hL : LastAt g k H mm y c0.val (colN b c0.val).length
  · -- 白用掉一列，黑翻另一列
    obtain ⟨⟨hb0, hbo0⟩, hlast⟩ := (I _ hc0).last hg hH hc0 (hPoi _ hc0) (hPo _ hc0) hm hL
    cases n with
    | zero => exact absurd hb0 (hT _ hc0)
    | succ n =>
      obtain ⟨S1, f, hf, hfw, hbf, S2, hT2⟩ := hT _ hc0 hb0
      have hnw1 : ¬ HasFour H (play b c0 .white) .white := by
        refine plan_safe (both := both) (bo := bo) hg hH hm hPoi hv hnb hnw
          (fun c hc => (I c hc).mono (fun _ h => Or.inl h) (fun _ h => Or.inl h) (fun _ h => h) (fun h => h) (fun h => h) (fun h => h))
          hE S1 hl ?_ ?_
        · intro _ h2 h3 r h4; exact Or.inr ⟨rfl, h2, h3, h4⟩
        · intro _ h2 h3 h4; exact Or.inr ⟨⟨rfl, h2, h3, h4⟩, h4⟩
      obtain ⟨hlf, hflip⟩ := (I f hf).flipB hg hH hf hm hbf
      have hl1 : Legal H (play b c0 .white) ⟨f, hf⟩ := legal_of hf (by rw [hcol1 f hfw]; exact hlf)
      have he1 := empties_play (p := .black) hv1 hl1
      refine won_step_black ht1 hnw1 hl1 ?_
      refine ih _ (by omega) (play (play b c0 .white) ⟨f, hf⟩ .black) n _ _ _ _ _ (Nat.le_refl _)
        (valid_play hv1 hl1) (white_move ht1) (no_white_play_black hnw1) ?_ ?_ S2 hT2
      · intro c hc
        by_cases h1 : c = f
        · subst h1
          rw [show colN (play (play b c0 .white) ⟨c, hf⟩ .black) c = colN (play b c0 .white) c ++ [.black] from colN_play_eq,
            hcol1 c hfw]
          refine hflip _ _ _ _ _ (fun _ h => Or.inl (Or.inl h)) (fun _ h => Or.inl h) (fun _ h => Or.inr h)
            (fun _ h => Or.inr h) ⟨fun h => h.2.2 rfl, fun h => h.2 rfl⟩
        · rw [show colN (play (play b c0 .white) ⟨f, hf⟩ .black) c = colN (play b c0 .white) c from colN_play_ne h1]
          by_cases h2 : c = c0.val
          · subst h2
            rw [hcol0]
            refine hlast _ _ _ _ _ (fun _ h => Or.inl (Or.inl h)) (fun _ h => Or.inl h) (fun _ h => Or.inl h)
              (fun _ h => Or.inl (Or.inr h)) ⟨fun h => h.2.1 rfl, fun h => hbo0 h.1⟩
          · rw [hcol1 c h2]
            exact (I c hc).mono (fun _ h => Or.inl (Or.inl h)) (fun _ h => Or.inl h) (fun _ h => Or.inl h)
              (fun h => ⟨h, h2, h1⟩) (fun h => h.1) (fun h => h.1)
      · rintro c r (h | h)
        · exact hE c r h
        · exact h.2.2.2.2
  · have hnw1 : ¬ HasFour H (play b c0 .white) .white := by
      refine plan_safe hg hH hm hPoi hv hnb hnw I hE hS hl ?_ ?_
      · intro h1 h2; exact absurd (Or.inl ⟨h2, h1⟩) hL
      · intro h1 h2; exact absurd (Or.inl ⟨h2, h1⟩) hL
    by_cases hY : c0.val = mm ∧ (colN b c0.val).length + 1 = Yr g k y
    · -- 黑下到致胜格
      obtain ⟨hmm, hy⟩ := hY
      have hpm := hm (by omega)
      have hyr := (yr_facts hg hH hpm).1
      have hl1 : Legal H (play b c0 .white) c0 := by
        have h9 := colN_fin (play b c0 .white) c0
        unfold Legal; rw [← h9, hcol0, len_app]; omega
      obtain ⟨φ, b0, e, fr, G0, D, hE0⟩ := baseBoard I
      refine won_now ht1 hnw1 hl1 ?_
      refine nowY (b := b) D hpm.yr hpm.nw (valid_play hv1 hl1) hE0 (extB_play.trans extB_play) ?_
      rw [← hmm, colN_play_eq, hcol0]
      exact cl_app_eq (by rw [len_app]; omega)
    · obtain ⟨h1, I1⟩ := (I _ hc0).stay hg hH hc0 hm hl' hL (fun h h' => hY ⟨h, h'⟩)
      have hl1 : Legal H (play b c0 .white) c0 := by
        have h9 := colN_fin (play b c0 .white) c0
        unfold Legal; rw [← h9, hcol0, len_app]; exact h1
      have he1 := empties_play (p := .black) hv1 hl1
      refine won_step_black ht1 hnw1 hl1 ?_
      refine ih _ (by omega) (play (play b c0 .white) c0 .black) n both bo P V E (Nat.le_refl _)
        (valid_play hv1 hl1) (white_move ht1) (no_white_play_black hnw1) ?_ hE hS hT
      intro c hc
      by_cases h2 : c = c0.val
      · subst h2
        rw [colN_play_eq, hcol0]; exact I1
      · rw [colN_play_ne h2, hcol1 c h2]; exact I c hc

/-! ## 叶子处的计划 -/

/-- 计划起始时白可能占的格。 -/
def P0s (g : BCfg) (s : ASt) (pa pl : Nat → Nat) (mm y c r : Nat) : Prop :=
  WX (s.B c) (s.h c) r ∨ (c ≠ mm ∧ OwnC g (s.h c) (s.f c) (s.m c) (pa c) (pl c) True r) ∨ (c = mm ∧ MineC (s.h c) y r)

def V0s (g : BCfg) (s : ASt) (pa pl : Nat → Nat) (mm y c r : Nat) : Prop :=
  WW g (s.B c) (s.h c) (s.m c) r ∨
  (c ≠ mm ∧ r = s.h c ∧ ¬ (s.m c ≠ 0 ∧ s.h c < g.R + 4) ∧ OwnC g (s.h c) (s.f c) (s.m c) (pa c) (pl c) True r) ∨
  (c = mm ∧ MineC (s.h c) y r ∧ (r = s.h c ∨ r = s.h c + 1))

/-- 计划叶子查过的全部条件。 -/
structure PlanD (g : BCfg) (s : ASt) (pa pl : Nat → Nat) (mm y : Nat) (both bo : Nat → Prop) (E : Nat → Nat → Prop) (n : Nat) : Prop where
  pm : mm < 7 → PM g s mm y
  eR : ∀ c r, E c r → r = g.R
  bL : ∀ c, c < 7 → c ≠ mm → (s.f c = 0 ∨ s.f c = 3) → s.h c % 2 = 1 → pa c = 0 → both c
  bM : mm < 7 → both mm ∧ ¬ bo mm
  bO : ∀ c, c < 7 → c ≠ mm → both c ∨ bo c → (s.f c = 0 ∨ s.f c = 3) ∧ s.h c % 2 = 1
  bZ : ∀ c, c < 7 → bo c → pa c ≠ 0
  eT : ∀ c, c < 7 → TbC g (s.B c) → E c g.R
  eF : ∀ c, c < 7 → s.f c = 2 → s.h c = g.R + 1 → s.B c g.R = 1 → E c g.R
  safe : SafeP g s mm y (P0s g s pa pl mm y) (V0s g s pa pl mm y) E
  tempo : TempoOK g s mm y n both bo (P0s g s pa pl mm y) (V0s g s pa pl mm y) E

theorem own_seal {h f m p q r : Nat} (hf : f = 0 ∨ f = 3) (ho : OwnC g h 3 m p q True r) : OwnC g h f m p q True r := by
  obtain ⟨a, b, c⟩ := ho
  refine ⟨a, b, ?_⟩
  rcases c with ⟨c, _⟩ | ⟨c, _⟩ | ⟨_, c⟩
  · omega
  · omega
  · refine Or.inr (Or.inr ⟨hf, ?_⟩)
    rcases c with ⟨c1, c2, c3⟩ | c
    · refine Or.inl ⟨c1, ?_, c3⟩
      rcases c2 with c2 | ⟨c2, _, c4⟩
      · exact Or.inl c2
      · exact Or.inr ⟨c2, Or.inl trivial, c4⟩
    · exact Or.inr c

theorem colM_f {Bc : Nat → Nat} {h f m : Nat} {col : List Player} {e fr G0 : Nat} (M : ColM g k H Bc h f m col e fr G0) :
    f = 0 ∨ f = 3 ∨ (f = 2 ∧ h % 2 = 1) ∨ (f = 1 ∧ col.length = H ∧ g.CAP ≤ h) := by
  rcases M.tail with ⟨h, _⟩ | ⟨h, h2, _⟩ | ⟨h, h2, h3, _⟩ <;> omega

/-- **计划叶子必胜。** -/
theorem plan_sound {n : Nat} (hg : g.Ok) (hPoi : ∀ c, c < 7 → PoiOK g s c (pa c) (pl c)) (D : PlanD g s pa pl mm y both bo E n) :
    ∀ N, WinN g N s := by
  intro N k H b hH hM ht hnw hN
  by_cases hnb : HasFour H b .black
  · exact won_of_hasFour_black hnb hnw
  refine plan_run hg hH D.pm hPoi N b n both bo _ _ E hN hM.valid ht hnw ?_ D.eR D.safe D.tempo
  obtain ⟨e, fr, G0, DM⟩ := hM.data
  intro c hc
  have M := DM.col c hc
  have hPL := poiL_of hg DM hnb hc (hPoi c hc)
  by_cases hcm : c = mm
  · subst hcm
    have pm := D.pm hc
    have M0 := M
    rw [pm.f0] at M0
    obtain ⟨n0, n1, n2⟩ := open_len M0 rfl pm.nb pm.nc
    have hy := pm.hy
    have hyr := pm.yr
    have yc := yr_cases g k y
    refine .mlive rfl M0.seal ?_ ?_ ?_ ?_ ?_ (D.bM hc).1 (D.bM hc).2
    · unfold rh at n1; split at n1 <;> omega
    · rintro r (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨rfl, h⟩)
    · intro r h; exact Or.inl h
    · exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨Nat.le_refl _, hy, pm.he⟩, Or.inl rfl⟩)
    · intro h; exact Or.inr (Or.inr ⟨rfl, Or.inr (by omega), Or.inr rfl⟩)
  · have hL : (s.f c = 0 ∨ s.f c = 3) → ColI g k H s pa pl mm y both bo (P0s g s pa pl mm y) (V0s g s pa pl mm y) E c (colN b c) := by
      intro hf
      have M3 : ColM g k H (s.B c) (s.h c) 3 (s.m c) (colN b c) (e c) (fr c) (G0 c) := by
        rcases hf with hf | hf
        · have M0 := M
          rw [hf] at M0; exact M0.seal
        · rw [hf] at M; exact M
      refine .live hcm hf M3 ?_ ?_ ?_ (D.eT c hc) (D.bL c hc hcm hf) (fun h => (D.bO c hc hcm h).2) (D.bZ c hc)
      · rintro r (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨hcm, own_seal hf h⟩)
      · intro r h; exact Or.inl h
      · intro h1 h2; exact Or.inr (Or.inl ⟨hcm, rfl, h1, own_seal hf h2⟩)
    rcases colM_f M with hf | hf | ⟨hf, ho⟩ | ⟨hf, hfull, hcap⟩
    · exact hL (Or.inl hf)
    · exact hL (Or.inr hf)
    · rw [hf] at M
      refine .flipd hcm M ?_ ?_ ⟨fun h => ?_, fun h => ?_⟩
      · rintro r (h | h)
        · exact Or.inl h
        · refine Or.inr (Or.inl ⟨hcm, h.1, h.2.1, Or.inr (Or.inl ⟨hf, h.2.2⟩)⟩)
      · rintro (h | h)
        · exact D.eT c hc h
        · exact D.eF c hc hf h.1 h.2
      · have := (D.bO c hc hcm (Or.inl h)).1; omega
      · have := (D.bO c hc hcm (Or.inr h)).1; omega
    · refine .shut hcm M (Or.inl ⟨hf, rfl⟩) ?_ (fun h => by omega) (D.eT c hc) ⟨fun h => ?_, fun h => ?_⟩
      · rintro r (h | h)
        · exact Or.inl h
        · refine Or.inr (Or.inl ⟨hcm, h.1, h.2.1, ?_⟩)
          rcases h.2.2 with h | ⟨h, _⟩ | ⟨h, _⟩
          · exact Or.inl h
          · omega
          · omega
      · have := (D.bO c hc hcm (Or.inl h)).1; omega
      · have := (D.bO c hc hcm (Or.inr h)).1; omega

end C4W7.Block
