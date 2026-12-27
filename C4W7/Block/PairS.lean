import C4W7.Block.Pair

/-!
# 中心对：整盘 (`C4W7.Block.PairS`)
-/

namespace C4W7.Block

open C4W7

variable {g g' : BCfg} {k k' H : Nat} {Bc Bc' : Nat → Nat} {h f m h' f' m' : Nat} {col : List Player} {e fr G0 : Nat}

/-- 中柱接着块的花纹（没动过时一定如此）。 -/
def CenOK (R : Nat) (Bc : Nat → Nat) : Prop := Bc R = 1 ∧ Bc (R + 4) = 1 ∧ Bc (R + 5) ≠ 1 ∧ Bc (R + 6) = 1

/-- 中柱落一对之后，用加长两行的块来写，还是同一个抽象列。 -/
theorem ColM.center (L : LowG g g' k k' H) (M : ColM g k H Bc (g.R + 7) 0 0 col e fr G0) (hC : g.R + 7 < g.CAP) (hP : CenOK g.R Bc)
    (hB : ∀ r, Bc' r = 1 ↔ Bc r = 1) :
    col.length = g.R + 7 + 2 * k ∧ ColMatch g' k' H Bc' (g.R + 7) 0 0 ((col ++ [.white]) ++ [.black]) := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := L.num
  have eR := L.R
  have eC := L.C
  have ek := L.k
  obtain ⟨p1, p2, p3, p4⟩ := hP
  obtain ⟨hG, hfr, e', he, hb⟩ := lower_e L M (by omega) (Or.inl ⟨Or.inr p1, p2, p3⟩)
  have he0 : e' = 0 := by
    rcases he with he | he | he
    · exact absurd p1 he.2.2.2
    · exact he.2.2.1
    · omega
  subst he0
  have hn := (open_len M rfl (fun h => by unfold InB at h; omega) hC).1
  have a6 : cl col (g.R + 6 + 2 * k) = 2 := by
    have h1 := M.up (by omega) (g.R + 6 + 2 * k) (by omega) (by omega)
    rw [show g.R + 6 + 2 * k - 2 * k = g.R + 6 by omega] at h1
    exact h1.mpr p4
  have hL : ((col ++ [Player.white]) ++ [Player.black]).length = col.length + 2 := by simp
  have hlt : ∀ y, y < col.length → cl ((col ++ [Player.white]) ++ [Player.black]) y = cl col y := by
    intro y hy; rw [cl_app_lt (by rw [len_app]; omega), cl_app_lt hy]
  have hw : cl ((col ++ [Player.white]) ++ [Player.black]) (g.R + 7 + 2 * k) = 1 := by
    rw [cl_app_lt (by rw [len_app]; omega), cl_app_eq (by omega)]; rfl
  have hbk : cl ((col ++ [Player.white]) ++ [Player.black]) (g.R + 8 + 2 * k) = 2 := by
    rw [cl_app_eq (by rw [len_app]; omega)]; rfl
  refine ⟨by omega, 0, 5 + 2 * k', g.R + 7 + 2 * k', ⟨?_, ?_, ?_, ?_, ?_, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · unfold Shape
    rw [eR]
    refine Or.inr (Or.inr (Or.inr ⟨by omega, rfl, Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), fun j hj => ?_⟩⟩))
    rw [hB]
    have hs' := M.shape
    unfold Shape at hs'
    rcases hs' with b | b | b | ⟨_, _, b⟩
    · omega
    · omega
    · omega
    · rcases b with ⟨_, _, b⟩ | b
      · rw [b j hj]
        have h1 := M.blk (by omega) (g.R + j) (by omega) (by omega) (by omega)
        have h2 := hb (g.R + j) (by omega) (by omega)
        rw [show g.R + j - g.R = j by omega] at h1 h2
        exact h1.symm.trans h2
      · unfold MixPar at b; omega
  · intro r hr h9; exact M.occ r hr ((hB r).mp h9)
  · intro h; exact absurd rfl h
  · split
    · rename_i hk
      rcases n6 with a | a
      · omega
      · rw [hk] at a; cases a.1
    · exact ⟨by omega, fun h => by omega⟩
  · intro h; omega
  · rw [hL]; rcases n6 with a | a <;> omega
  · intro y h1 h2; rw [eR] at h2; rw [hlt y (by omega), hB]; exact M.base y h1 h2
  · intro _ y h1 h2 h3
    rw [eR] at h1 h3 ⊢
    rw [hlt y (by omega)]; exact hb y h1 h3
  · intro _ y h1 h2
    rw [eR] at h1
    rw [hB]
    by_cases c1 : y = g.R + 6 + 2 * k
    · rw [c1, hlt _ (by omega), a6, show g.R + 6 + 2 * k - 2 * k' = g.R + 4 by omega]; exact ⟨fun _ => p2, fun _ => rfl⟩
    · by_cases c2 : y = g.R + 7 + 2 * k
      · rw [c2, hw, show g.R + 7 + 2 * k - 2 * k' = g.R + 5 by omega]; exact ⟨fun h => (by cases h), fun h => absurd h p3⟩
      · have c3 : y = g.R + 8 + 2 * k := by omega
        rw [c3, hbk, show g.R + 8 + 2 * k - 2 * k' = g.R + 6 by omega]; exact ⟨fun _ => p4, fun _ => rfl⟩
  · rw [hL]
    refine Or.inl ⟨Or.inl rfl, by omega, fun y h2 h3 => by omega, fun _ => ⟨fun h2 => ?_, fun _ _ => by omega⟩⟩
    unfold InB at h2; omega
  · intro _; rw [eR]; exact ⟨by omega, fun _ => rfl⟩

/-- 整个状态降两行：`s'` 是中心对之后的状态。 -/
structure LowS (g : BCfg) (s s' : ASt) : Prop where
  h3 : s.h 3 = g.R + 7
  f3 : s.f 3 = 0
  m3 : s.m 3 = 0
  cen : CenOK g.R (s.B 3)
  B3 : ∀ r, s'.B 3 r = 1 ↔ s.B 3 r = 1
  h3' : s'.h 3 = g.R + 7
  f3' : s'.f 3 = 0
  m3' : s'.m 3 = 0
  oth : ∀ c, c < 7 → c ≠ 3 → LowC g.R g.CAP (s.B c) (s.h c) (s.f c) (s.m c) (s'.B c) (s'.h c) (s'.f c) (s'.m c)

/-- 中心对之后的实盘对应降下来的状态。 -/
theorem LowS.matches {s s' : ASt} {b : Board} (L : LowG g g' k k' H) (hS : LowS g s s') (hM : Matches g k H s b) (hC : g.R + 7 < g.CAP) :
    (b 3).length = g.R + 7 + 2 * k ∧ Matches g' k' H s' (play (play b 3 .white) 3 .black) := by
  have hc := hM 3 (by omega)
  rw [hS.h3, hS.f3, hS.m3] at hc
  obtain ⟨e, fr, G0, M⟩ := hc
  obtain ⟨h1, h2⟩ := M.center (Bc' := s'.B 3) L hC hS.cen hS.B3
  refine ⟨h1, fun c hc => ?_⟩
  by_cases h3 : c = 3
  · subst h3
    have e1 : colN (play (play b 3 .white) 3 .black) 3 = (colN b 3 ++ [.white]) ++ [.black] := by
      have a := colN_play_eq (b := play b 3 .white) (c0 := 3) (p := .black)
      have b' := colN_play_eq (b := b) (c0 := 3) (p := .white)
      exact a.trans (by rw [show colN (play b 3 .white) (3 : Fin 7).val = _ from b']; rfl)
    rw [e1, hS.h3', hS.f3', hS.m3']; exact h2
  · rw [colN_play_ne h3, colN_play_ne h3]
    exact (hM c hc).lower L (hS.oth c hc h3)

/-- **中心对。** -/
theorem openW_pair {N : Nat} {s s' : ASt} (hg : g.Ok) (hun : g.known = false) (hnf : g.free = false) (hblk : g.R + 6 ≤ g.CAP)
    (hC : g.R + 7 < g.CAP) (hS : LowS g s s') (hA : ∀ N', N' < N → WinN g N' s')
    (hB : ∃ g', g'.Ok ∧ g'.known = true ∧ g'.T = g.CAP ∧ g'.R = g.R ∧ ∀ N', WinN g' N' s') : OpenW g N s 3 := by
  intro k H b h7 hH hM ht hl hnw1 hnb hN
  have hv := hM.valid
  have hLO := (hg.un hun).1
  have hlo := hH.un hun
  have R2 := hg.R2
  have C2 := hg.C2
  have H2 := hH.H2
  have e3 : (⟨3, h7⟩ : Fin 7) = 3 := rfl
  rw [e3] at hl hnw1 ⊢
  have fin : ∀ g', LowG g g' k (k + 1) H → (∀ N', N' < N → WinN g' N' s') → Won H (play b 3 .white) := by
    intro g' L hW
    obtain ⟨hlen, hM'⟩ := hS.matches L hM hC
    have hv1 := valid_play (p := .white) hv hl
    have ht1 := black_move (c := 3) ht
    have hl1 : Legal H (play b 3 .white) 3 := by
      unfold Legal; rw [play_eq, List.length_append, List.length_singleton]; omega
    have he := empties_play (p := .white) hv hl
    have he1 := empties_play (p := .black) hv1 hl1
    refine won_step_black ht1 hnw1 hl1 ?_
    exact hW (empties H (play (play b 3 .white) 3 .black)) (by omega) (k + 1) H _ L.hH' hM' (white_move ht1) (no_white_play_black hnw1) (Nat.le_refl _)
  by_cases hcase : H = g.CAP + 2 + 2 * k
  · obtain ⟨g', a1, a2, a3, a4, a5⟩ := hB
    have h1 := a1.kn a2
    refine fin g' ⟨hg, a1, hun, hnf, a4, by omega, hblk, hH, ⟨H2, fun _ => (by omega), fun h => (by rw [a2] at h; cases h), fun h => (by omega)⟩, rfl⟩
      fun N' _ => a5 N'
  · exact fin g ⟨hg, hg, hun, hnf, rfl, rfl, hblk, hH, ⟨H2, fun h => (by rw [hun] at h; cases h), fun _ => (by omega), fun h => (by omega)⟩, rfl⟩ hA

end C4W7.Block
