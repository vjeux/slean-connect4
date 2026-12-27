import C4W7.Block.Step

/-!
# 内部节点与双威胁叶子 (`C4W7.Block.Node`)
-/

namespace C4W7.Block

open C4W7

/-- 整个状态的公共核查：毒格见证、只应列里白怎么走都不成四。 -/
structure BaseOK (g : BCfg) (s : ASt) (pa pl : Nat → Nat) : Prop where
  poi : ∀ c, c < 7 → PoiOK g s c (pa c) (pl c)
  flat : FlatOK g.T (WPs g s pa pl False) (Cov g s)
  vert : VertOK (WVs g s pa pl False)

/-- 白在第 `c` 列的动作（开放落子、走出块、用尽）都核查过，并给出黑的应手。 -/
structure ActOK (g : BCfg) (Q : ASt → Prop) (s : ASt) (pa pl : Nat → Nat) (c : Nat) : Prop where
  opn : ¬ Ans g (s.h c) (s.f c) →
    FlatOK g.T (fun c' r => WPs g s pa pl False c' r ∨ Cell c (s.h c) c' r) (Cov g s) ∧
    VertOK (fun c' r => WVs g s pa pl False c' r ∨ Cell c (s.h c) c' r) ∧
    ∃ t fr0, ColUpd s t c (fun r => s.B c r = 1) (s.h c + 1) 0 (s.m c) ∧ (fr0 = c ∨ 7 ≤ fr0) ∧ Reply g Q t fr0
  leave : InBlk g.R (s.h c) (s.f c) → (pa c = 0 ∨ leaveT g.R (s.h c) ≤ pa c) →
    FlatOK g.T (fun c' r => WPs g s pa pl False c' r ∨ Cell c (leaveT g.R (s.h c)) c' r) (Cov g s) ∧
    ∃ t fr0 B', ClimbB g (s.B c) B' (s.h c) (s.m c) (leaveT g.R (s.h c)) .white ∧
      ColUpd s t c (fun r => B' r = 1) (leaveT g.R (s.h c) + 1) 0 (s.m c) ∧ (fr0 = c ∨ 7 ≤ fr0) ∧ Reply g Q t fr0
  clos : (s.f c = 3 ∨ (g.known = false ∧ s.f c = 0 ∧ g.CAP ≤ s.h c)) → s.h c % 2 = 1 → pa c = 0 →
    (g.known = true → s.h c < g.T) →
    (g.known = true →
      FlatOK g.T (fun c' r => WPs g s pa pl False c' r ∨ Cell c (g.T - 1) c' r) (Cov g s) ∧
      VertOK (fun c' r => WVs g s pa pl False c' r ∨ (s.h c = g.T - 1 ∧ Cell c (g.T - 1) c' r))) ∧
    ∃ t B', ClimbB g (s.B c) B' (s.h c) (s.m c) (closeL g (s.h c)) .white ∧
      ColUpd s t c (fun r => B' r = 1) (closeL g (s.h c) + 1) 1 (s.m c) ∧ Reply g Q t 7

/-- 白在开放的第 `c` 列落子之后黑必胜（不管靠哪一种应手）。 -/
def OpenW (g : BCfg) (N : Nat) (s : ASt) (c : Nat) : Prop :=
  ∀ k H b (h7 : c < 7), HOk g k H → Matches g k H s b → toMove b = .white → Legal H b ⟨c, h7⟩ →
    ¬ HasFour H (play b ⟨c, h7⟩ .white) .white → ¬ HasFour H b .black → empties H b ≤ N → Won H (play b ⟨c, h7⟩ .white)

/-- `ActOK` 的一般形式：开放落子之后怎么赢不限（普通应手，或中心对）。 -/
structure ActG (g : BCfg) (Q : ASt → Prop) (N : Nat) (s : ASt) (pa pl : Nat → Nat) (c : Nat) : Prop where
  opn : ¬ Ans g (s.h c) (s.f c) →
    FlatOK g.T (fun c' r => WPs g s pa pl False c' r ∨ Cell c (s.h c) c' r) (Cov g s) ∧
    VertOK (fun c' r => WVs g s pa pl False c' r ∨ Cell c (s.h c) c' r) ∧ OpenW g N s c
  leave : InBlk g.R (s.h c) (s.f c) → (pa c = 0 ∨ leaveT g.R (s.h c) ≤ pa c) →
    FlatOK g.T (fun c' r => WPs g s pa pl False c' r ∨ Cell c (leaveT g.R (s.h c)) c' r) (Cov g s) ∧
    ∃ t fr0 B', ClimbB g (s.B c) B' (s.h c) (s.m c) (leaveT g.R (s.h c)) .white ∧
      ColUpd s t c (fun r => B' r = 1) (leaveT g.R (s.h c) + 1) 0 (s.m c) ∧ (fr0 = c ∨ 7 ≤ fr0) ∧ Reply g Q t fr0
  clos : (s.f c = 3 ∨ (g.known = false ∧ s.f c = 0 ∧ g.CAP ≤ s.h c)) → s.h c % 2 = 1 → pa c = 0 →
    (g.known = true → s.h c < g.T) →
    (g.known = true →
      FlatOK g.T (fun c' r => WPs g s pa pl False c' r ∨ Cell c (g.T - 1) c' r) (Cov g s) ∧
      VertOK (fun c' r => WVs g s pa pl False c' r ∨ (s.h c = g.T - 1 ∧ Cell c (g.T - 1) c' r))) ∧
    ∃ t B', ClimbB g (s.B c) B' (s.h c) (s.m c) (closeL g (s.h c)) .white ∧
      ColUpd s t c (fun r => B' r = 1) (closeL g (s.h c) + 1) 1 (s.m c) ∧ Reply g Q t 7

theorem FlatOK.mono {T : Nat} {P P' C : Nat → Nat → Prop} (h : ∀ c r, P' c r → P c r) (hF : FlatOK T P C) :
    FlatOK T P' C := fun d c r hc hT hP => hF d c r hc hT fun i hi => h _ _ (hP i hi)

/-- 尾段第一格在模型盘上的像就是第 `h` 行。 -/
theorem img_G0 {g : BCfg} {k H : Nat} {Bc : Nat → Nat} {h f m : Nat} {col : List Player} {e fr G0 : Nat}
    (hg : g.Ok) (hH : HOk g k H) (M : ColM g k H Bc h f m col e fr G0) (hG : G0 < H)
    (hm : ¬ (m ≠ 0 ∧ h < g.R + 4)) : Img g k G0 h := by
  have hb := h_bd hg hH M
  have hs := shape_num M.shape
  have hx : (h ≤ g.R + 2 ∧ G0 = h) ∨ (g.R + 5 ≤ h ∧ G0 = h + 2 * k) := by
    rcases hs with a | a | a | a
    · omega
    · omega
    · have hm0 : m = 0 := by omega
      have := a.2.2.2.2.2.2.2.1 hm0
      omega
    · omega
  refine ⟨?_, ?_⟩
  · rcases hb with b | b
    · rcases hx with a | a <;> omega
    · omega
  · rcases hx with a | a
    · exact Or.inl ⟨by omega, a.2.symm⟩
    · exact Or.inr ⟨by omega, by omega⟩

/-- **白在第 `c0` 列落子之后黑必胜。** -/
theorem colG_sound {g : BCfg} {Q : ASt → Prop} {N k H : Nat} {s : ASt} {pa pl : Nat → Nat} {b : Board} {c0 : Fin 7}
    (hg : g.Ok) (hH : HOk g k H) (hQ : ∀ u, Q u → (∀ N', N' < N → WinN g N' u) ∨ BadB g u)
    (hself : ∀ N', N' < N → WinN g N' s)
    (hB : BaseOK g s pa pl) (hA : ActG g Q N s pa pl c0.val)
    (hM : Matches g k H s b) (ht : toMove b = .white) (hnw : ¬ HasFour H b .white) (hnb : ¬ HasFour H b .black)
    (hN : empties H b ≤ N) (hl : Legal H b c0) : Won H (play b c0 .white) := by
  obtain ⟨e, fr, G0, D⟩ := hM.data
  have hc := c0.isLt
  have M := D.col _ hc
  have hP : ∀ c, c < 7 → PoiL g k (pa c) (pl c) (s.h c) (s.f c) (s.m c) (colN b c).length :=
    fun c hc => poiL_of hg D hnb hc (hB.poi c hc)
  have hP0 := hP _ hc
  have hl' : (colN b c0.val).length < H := by rw [colN_fin]; exact hl
  have hv := D.valid
  have hv1 : Valid H (play b c0 .white) := valid_play hv hl
  have he := empties_play (p := .white) hv hl
  have ht1 := black_move (c := c0) ht
  have H2 := hH.H2
  have hGp := G0_par hg.R2 M.shape
  have hbd := h_bd hg hH M
  have hlo := M.lo
  have hoth : ∀ d, d < 7 → d ≠ c0.val → ColMatch g k H (s.B d) (s.h d) (s.f d) (s.m d) (colN b d) :=
    fun d hd _ => hM d hd
  have hcol1 : ∀ d, d ≠ c0.val → colN (play b c0 .white) d = colN b d := fun d hd => colN_play_ne hd
  have hcol0 : colN (play b c0 .white) c0.val = colN b c0.val ++ [.white] := colN_play_eq
  -- 黑应在正上方，状态不变
  have stay : Ans g (s.h c0.val) (s.f c0.val) → (colN b c0.val).length + 1 < H →
      (InBlk g.R (s.h c0.val) (s.f c0.val) → (colN b c0.val).length < g.R + 4 + 2 * k) →
      Won H (play b c0 .white) := by
    intro hAns h1 h2
    have hnw1 : ¬ HasFour H (play b c0 .white) .white := by
      refine white_safe hg hH D hnb hnw hP hl (fin := False) (P := WPs g s pa pl False) (V := WVs g s pa pl False)
        (fun c r _ h => h) ?_ (fun c r _ h => Or.inl h) ?_ hB.flat hB.vert
      · intro r hr
        refine Or.inr ⟨Or.inr hAns, white_new_stay hg hH M hP0 False hl' ?_ (fun _ _ _ => h1) hr⟩
        by_cases hib : InBlk g.R (s.h c0.val) (s.f c0.val)
        · exact Or.inr (Or.inr (h2 hib))
        · exact Or.inr (Or.inl hib)
      · intro hn hm
        refine Or.inr ⟨Or.inr hAns, rfl, hm, white_new_stay hg hH M hP0 False hl' ?_ (fun _ _ _ => h1) ?_⟩
        · by_cases hib : InBlk g.R (s.h c0.val) (s.f c0.val)
          · exact Or.inr (Or.inr (h2 hib))
          · exact Or.inr (Or.inl hib)
        · rw [hn]; exact img_G0 hg hH M (by omega) hm
    have hl1 : Legal H (play b c0 .white) c0 := by
      have h9 := colN_fin (play b c0 .white) c0
      unfold Legal; rw [← h9, hcol0, len_app]; exact h1
    have he1 := empties_play (p := .black) hv1 hl1
    refine won_step_black ht1 hnw1 hl1 ?_
    refine hself (empties H (play (play b c0 .white) c0 .black)) (by omega) k H _ hH ?_ (white_move ht1)
      (no_white_play_black hnw1) (Nat.le_refl _)
    intro d hd
    by_cases hdc : d = c0.val
    · subst hdc
      rw [colN_play_eq, hcol0]
      exact ⟨_, _, _, M.stay hg hAns h1 h2⟩
    · rw [colN_play_ne hdc, hcol1 d hdc]; exact hM d hd
  by_cases hAns : Ans g (s.h c0.val) (s.f c0.val)
  · by_cases hf1 : s.f c0.val = 1
    · exfalso
      rcases M.tail with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
    · by_cases hf2 : s.f c0.val = 2
      · refine stay hAns ?_ (fun h => by have := h.1; omega)
        rcases M.tail with ⟨h, _⟩ | ⟨_, h1, q, q1, q2, q3, q4, _⟩ | ⟨h, _⟩
        · omega
        · omega
        · omega
      · have hf : s.f c0.val = 0 ∨ s.f c0.val = 3 := by
          rcases tail_flag M.tail with a | a | a | a | a | a <;> omega
        have htc := (tail_col M hf).1
        by_cases hib : InBlk g.R (s.h c0.val) (s.f c0.val)
        · -- 停在块里
          have hin := inblk_n M hib.1 hib.2
          have hmd := inB_mode hg M hib.2
          have hbig : g.R + 6 + 2 * k ≤ H := by
            rcases hbd with a | a <;> rcases hmd with c | c
            · omega
            · rw [a.1] at c; cases c.1
            · rw [a.1] at c; cases c.1
            · omega
          by_cases hlv : (colN b c0.val).length < g.R + 4 + 2 * k
          · exact stay hAns (by omega) (fun _ => hlv)
          · have hlen : (colN b c0.val).length = leaveT g.R (s.h c0.val) + 2 * k := by
              have h3 := hib.2
              have R2 := hg.R2
              unfold leaveT; unfold InB at h3
              split at hin <;> split <;> omega
            have hpa : pa c0.val = 0 ∨ leaveT g.R (s.h c0.val) ≤ pa c0.val := by
              by_cases h0 : pa c0.val = 0
              · exact Or.inl h0
              · have := hP0.any h0; right; omega
            obtain ⟨hF, t, fr0, B', hCl, hU, hfr, hR⟩ := hA.leave hib hpa
            have hf0 := hib.1
            rw [hf0] at M
            obtain ⟨e', fr', M', hn'⟩ := M.leave hg hib.2 (by omega) hl' hCl
            have hnw1 : ¬ HasFour H (play b c0 .white) .white := by
              refine white_safe hg hH D hnb hnw hP hl (fin := False) (V := WVs g s pa pl False)
                (fun c r _ h => Or.inl h) ?_ (fun c r _ h => Or.inl h) ?_ hF hB.vert
              · intro r hr
                have := white_new_leave hg M (hf0 ▸ hib) (by omega) hr
                refine Or.inr ⟨rfl, ?_⟩
                unfold leaveT; exact this
              · intro hn _
                exfalso
                have hs := shape_num (D.col _ hc).shape
                have h3 := hib.2
                unfold InB at h3; omega
            refine reply_sound (N := N) (t := t) hg hH hQ (matches_upd (Bc' := B') hoth hU hcol1 ?_ (fun r => Iff.rfl)) ht1 hnw1 (by omega) ?_ hR
            · rw [hcol0]; exact ⟨e', fr', _, M'⟩
            · intro h7 _
              have hfc : fr0 = c0.val := by omega
              subst hfc
              rw [hcol0, hU.h, hU.m]
              refine ⟨e', fr', _, M'.congr hU.B, hn', ?_⟩
              right; unfold leaveT; split <;> omega
        · -- 封列，或顶口以上
          by_cases hlast : (colN b c0.val).length + 1 < H
          · exact stay hAns hlast (fun h => absurd h hib)
          · have ho : s.h c0.val % 2 = 1 := by omega
            have hpa : pa c0.val = 0 := by
              refine Classical.byContradiction fun h0 => ?_
              have h1 := hP0.any h0
              have h2 := hP0.gt h0
              rcases hbd with a | a <;> omega
            have hhT : g.known = true → s.h c0.val < g.T := by
              intro hk
              have h4 := (hg.kn hk).1
              have h5 := hg.C2
              rcases hbd with a | a
              · omega
              · rw [hk] at a; cases a.1
            have hcc : s.f c0.val = 3 ∨ (g.known = false ∧ s.f c0.val = 0 ∧ g.CAP ≤ s.h c0.val) := by
              rcases hf with h | h
              · right
                have h6 : g.CAP ≤ s.h c0.val := by
                  unfold Ans at hAns
                  rcases hAns with a | a | a
                  · exact absurd h a
                  · exact a
                  · exact absurd ⟨h, a⟩ hib
                refine ⟨Bool.eq_false_iff.mpr fun hk => ?_, h, h6⟩
                have h4 := (hg.kn hk).1
                have := hhT hk
                omega
              · exact Or.inl h
            obtain ⟨hF, t, B', hCl, hU, hR⟩ := hA.clos hcc ho hpa hhT
            obtain ⟨e', fr', G', M'⟩ := M.close hg hH hf ho (by omega) hCl
            have hnw1 : ¬ HasFour H (play b c0 .white) .white := by
              by_cases hk : g.known = true
              · obtain ⟨hF1, hV1⟩ := hF hk
                have hkn := hH.kn hk
                refine white_safe hg hH D hnb hnw hP hl (fin := False)
                  (fun c r _ h => Or.inl h) ?_ (fun c r _ h => Or.inl (Or.inl h)) ?_ hF1 hV1
                · intro r hr
                  have := white_new_close hg hH hk (by omega) hr
                  exact Or.inr ⟨rfl, by omega⟩
                · intro hn hm
                  have hs := shape_num M.shape
                  have hTb := (hg.kn hk).2.2
                  have : s.h c0.val = g.T - 1 := by omega
                  exact Or.inr ⟨this, rfl, this⟩
              · refine white_safe hg hH D hnb hnw hP hl (fin := False) (P := WPs g s pa pl False) (V := WVs g s pa pl False)
                  (fun c r _ h => h) ?_ (fun c r _ h => Or.inl h) ?_ hB.flat hB.vert
                · intro r hr
                  exact Or.inr ⟨Or.inr hAns, white_new_stay hg hH M hP0 False hl' (Or.inr (Or.inl hib)) (fun h => absurd h hk) hr⟩
                · intro hn hm
                  refine Or.inr ⟨Or.inr hAns, rfl, hm, white_new_stay hg hH M hP0 False hl' (Or.inr (Or.inl hib)) (fun h => absurd h hk) ?_⟩
                  rw [hn]; exact img_G0 hg hH M (by omega) hm
            refine reply_sound (N := N) (t := t) hg hH hQ (matches_upd (Bc' := B') hoth hU hcol1 ?_ (fun r => Iff.rfl)) ht1 hnw1 (by omega) ?_ hR
            · rw [hcol0]; exact ⟨e', fr', G', M'⟩
            · intro h7; omega
  · -- 开放列
    obtain ⟨hF, hV, hW⟩ := hA.opn hAns
    have hf0 : s.f c0.val = 0 := Classical.byContradiction fun h => hAns (Or.inl h)
    have hnw1 : ¬ HasFour H (play b c0 .white) .white := by
      refine white_safe hg hH D hnb hnw hP hl (fin := False)
        (fun c r _ h => Or.inl h) ?_ (fun c r _ h => Or.inl (Or.inl h)) (fun _ _ => Or.inr ⟨rfl, rfl⟩) hF hV
      intro r hr
      exact Or.inr ⟨rfl, (white_new_open M hAns hr).1⟩
    exact hW k H b hc hH hM ht hl hnw1 hnb hN

/-- 开放列落子后，用普通应手取胜。 -/
theorem openW_reply {g : BCfg} {Q : ASt → Prop} {N : Nat} {s t : ASt} {c fr0 : Nat} (hg : g.Ok)
    (hQ : ∀ u, Q u → (∀ N', N' < N → WinN g N' u) ∨ BadB g u) (hAns : ¬ Ans g (s.h c) (s.f c))
    (hU : ColUpd s t c (fun r => s.B c r = 1) (s.h c + 1) 0 (s.m c)) (hfr : fr0 = c ∨ 7 ≤ fr0) (hR : Reply g Q t fr0) :
    OpenW g N s c := by
  intro k H b hc hH hM ht hl hnw1 hnb hN
  obtain ⟨e, fr, G0, D⟩ := hM.data
  have M := D.col _ hc
  have hl' : (colN b c).length < H := by have := colN_fin b ⟨c, hc⟩; rw [this]; exact hl
  have he := empties_play (p := .white) D.valid hl
  have hf0 : s.f c = 0 := Classical.byContradiction fun h => hAns (Or.inl h)
  have hCap : s.h c < g.CAP := Nat.lt_of_not_le fun h => hAns (Or.inr (Or.inl h))
  have hnb' : ¬ InB g.R (s.h c) := fun h => hAns (Or.inr (Or.inr h))
  have hol := open_len M hf0 hnb' hCap
  have M0 := M
  rw [hf0] at M0
  have hocc := M.occ _ (Nat.le_refl _)
  have hcol0 : colN (play b ⟨c, hc⟩ .white) c = colN b c ++ [.white] := colN_play_eq (c0 := ⟨c, hc⟩)
  obtain ⟨e', fr', G', M', hn'⟩ := M0.drop (Bc' := s.B c) hg (q := .white) hol.1 (by omega) (fun h => by omega)
    (by
      rcases ok_num hg with ⟨a, a2, _⟩ | ⟨a, _⟩
      · rw [a]; simp only [ite_true]; omega
      · rw [a]; simp only [Bool.false_eq_true, ite_false]; exact Or.inl hCap) hl'
    (fun r _ => Iff.rfl) ⟨fun h => absurd h hocc, fun h => by cases h⟩
  refine reply_sound (N := N) (t := t) hg hH hQ (matches_upd (Bc' := s.B c) (fun d hd _ => hM d hd) hU
    (fun d hd => colN_play_ne (c0 := ⟨c, hc⟩) hd) ?_ (fun r => Iff.rfl)) (black_move ht) hnw1 (by omega) ?_ hR
  · rw [hcol0]; exact ⟨e', fr', G', M'⟩
  · intro h7 _
    have hfc : fr0 = c := by omega
    subst hfc
    rw [hcol0, hU.h, hU.m]
    refine ⟨e', fr', _, M'.congr hU.B, hn', ?_⟩
    omega

theorem ActOK.gen {g : BCfg} {Q : ASt → Prop} {N : Nat} {s : ASt} {pa pl : Nat → Nat} {c : Nat} (hg : g.Ok)
    (hQ : ∀ u, Q u → (∀ N', N' < N → WinN g N' u) ∨ BadB g u) (h : ActOK g Q s pa pl c) : ActG g Q N s pa pl c where
  opn ha := by
    obtain ⟨h1, h2, t, fr0, hU, hfr, hR⟩ := h.opn ha
    exact ⟨h1, h2, openW_reply hg hQ ha hU hfr hR⟩
  leave := h.leave
  clos := h.clos

end C4W7.Block
