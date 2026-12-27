import C4W7.Block.Trans3

/-!
# 一步归纳 (`C4W7.Block.Step`)

`WinN g N s`：实盘剩余空格不超过 `N`、白先、与 `s` 匹配的局面黑都必胜。
`NodeOK`：检查器在内部节点上核对过的事实（语义版）。`node_sound`：`NodeOK` 加归纳假设 ⇒ `WinN`。
-/

namespace C4W7.Block

open C4W7

/-! ## 抽象态的更新 -/

/-- 旗标更新后允许顺手封列。 -/
def FS (a b : Nat) : Prop := b = a ∨ (a = 0 ∧ b = 3)

/-- `s'` 由 `s` 更新第 `c` 列得到（黑格集合 `PB`，高 `h'`，旗标 `f'`，混合 `m'`），其余列至多封列。 -/
structure ColUpd (s s' : ASt) (c : Nat) (PB : Nat → Prop) (h' f' m' : Nat) : Prop where
  oB : ∀ d, d < 7 → d ≠ c → ∀ r, s'.B d r = 1 ↔ s.B d r = 1
  oh : ∀ d, d < 7 → d ≠ c → s'.h d = s.h d
  of : ∀ d, d < 7 → d ≠ c → FS (s.f d) (s'.f d)
  om : ∀ d, d < 7 → d ≠ c → s'.m d = s.m d
  B : ∀ r, s'.B c r = 1 ↔ PB r
  h : s'.h c = h'
  f : FS f' (s'.f c)
  m : s'.m c = m'

theorem ColM.congr {g : BCfg} {k H : Nat} {Bc Bc' : Nat → Nat} {h f m : Nat} {col : List Player} {e fr G0 : Nat}
    (M : ColM g k H Bc h f m col e fr G0) (hB : ∀ r, Bc' r = 1 ↔ Bc r = 1) : ColM g k H Bc' h f m col e fr G0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, M.lo, M.hi, ?_, M.blk, ?_, M.tail, M.nf⟩
  · have := M.shape
    unfold Shape at this ⊢
    simp only [hB]; exact this
  · intro r h1 h2; exact M.occ r h1 ((hB r).mp h2)
  · intro h1 j h2 h3; exact M.mx h1 j h2 ((hB _).mp h3)
  · have := M.hT; simp only [hB]; exact this
  · intro h1 h2 h3; exact (hB _).mpr (M.up1 h1 h2 h3)
  · intro y h1 h2; rw [hB]; exact M.base y h1 h2
  · intro h0 y h1 h2; rw [hB]; exact M.up h0 y h1 h2

theorem ColMatch.fs {g : BCfg} {k H : Nat} {Bc Bc' : Nat → Nat} {h f f' m : Nat} {col : List Player}
    (M : ColMatch g k H Bc h f m col) (hB : ∀ r, Bc' r = 1 ↔ Bc r = 1) (hf : FS f f') :
    ColMatch g k H Bc' h f' m col := by
  obtain ⟨e, fr, G0, M⟩ := M
  rcases hf with rfl | ⟨rfl, rfl⟩
  · exact ⟨e, fr, G0, M.congr hB⟩
  · exact ⟨e, fr, G0, (M.congr hB).seal⟩

/-- 更新一列之后仍匹配。 -/
theorem matches_upd {g : BCfg} {k H : Nat} {s s' : ASt} {b b' : Board} {c : Nat} {Bc' : Nat → Nat}
    {PB : Nat → Prop} {h' f' m' : Nat} (hM : ∀ d, d < 7 → d ≠ c → ColMatch g k H (s.B d) (s.h d) (s.f d) (s.m d) (colN b d))
    (hU : ColUpd s s' c PB h' f' m') (hb : ∀ d, d ≠ c → colN b' d = colN b d)
    (hc : ColMatch g k H Bc' h' f' m' (colN b' c)) (hPB : ∀ r, Bc' r = 1 ↔ PB r) : Matches g k H s' b' := by
  intro d hd
  by_cases hdc : d = c
  · subst hdc
    rw [hU.h, hU.m]
    exact hc.fs (fun r => by rw [hU.B r, hPB r]) hU.f
  · rw [hU.oh d hd hdc, hU.om d hd hdc, hb d hdc]
    exact (hM d hd hdc).fs (hU.oB d hd hdc) (hU.of d hd hdc)

/-! ## 胜的归纳谓词 -/

def empties (H : Nat) (b : Board) : Nat := 7 * H - totalStones b

theorem total_le {H : Nat} {b : Board} (hv : Valid H b) : totalStones b ≤ 7 * H := by
  have h0 := hv 0; have h1 := hv 1; have h2 := hv 2; have h3 := hv 3
  have h4 := hv 4; have h5 := hv 5; have h6 := hv 6
  unfold totalStones; omega

theorem empties_play {H : Nat} {b : Board} {c : Fin 7} {p : Player} (hv : Valid H b) (hl : Legal H b c) :
    empties H (play b c p) + 1 = empties H b := by
  have h1 := total_le (valid_play (p := p) hv hl)
  have h2 := totalStones_play b c p
  unfold empties; omega

def WinN (g : BCfg) (N : Nat) (s : ASt) : Prop :=
  ∀ k H b, HOk g k H → Matches g k H s b → toMove b = .white → ¬ HasFour H b .white → empties H b ≤ N → Won H b

theorem Matches.valid {g : BCfg} {k H : Nat} {s : ASt} {b : Board} (hM : Matches g k H s b) : Valid H b := by
  obtain ⟨_, _, _, D⟩ := hM.data; exact D.valid

theorem black_move {b : Board} {c : Fin 7} (h : toMove b = .white) : toMove (play b c .white) = .black := by
  rw [toMove_play, h]; rfl

theorem white_move {b : Board} {c : Fin 7} (h : toMove b = .black) : toMove (play b c .black) = .white := by
  rw [toMove_play, h]; rfl

theorem no_white_play_black {H : Nat} {b : Board} {c : Fin 7} (h : ¬ HasFour H b .white) :
    ¬ HasFour H (play b c .black) .white := fun h2 => h (hasFour_of_play_other (by decide) h2)

/-- 黑下一子就成四。 -/
theorem won_now {H : Nat} {b : Board} {c : Fin 7} (ht : toMove b = .black) (hnw : ¬ HasFour H b .white)
    (hl : Legal H b c) (hw : HasFour H (play b c .black) .black) : Won H b :=
  won_step_black ht hnw hl (won_of_hasFour_black hw (no_white_play_black hnw))

/-- 黑下一子后进入归纳假设管得到的状态。 -/
theorem won_child {g : BCfg} {N : Nat} {s' : ASt} {k H : Nat} {b : Board} {c : Fin 7} (hH : HOk g k H)
    (hv : Valid H b) (ht : toMove b = .black) (hnw : ¬ HasFour H b .white) (hl : Legal H b c)
    (hw : (∀ N', N' < N → WinN g N' s') ∨ BadB g s') (hM : Matches g k H s' (play b c .black))
    (hN : empties H b ≤ N) : Won H b := by
  have he := empties_play (p := .black) hv hl
  refine won_step_black ht hnw hl ?_
  rcases hw with hw | hw
  · exact hw (empties H (play b c .black)) (by omega) k H _ hH hM (white_move ht) (no_white_play_black hnw) (Nat.le_refl _)
  · obtain ⟨_, _, _, D⟩ := hM.data
    exact won_of_hasFour_black (badB_real D hw) (no_white_play_black hnw)

/-! ## 黑的应手 -/

/-- 黑可以自由落子的列（`fr0`：刚到块口或顶口的列号，`7` 表示没有）。 -/
def OpenT (g : BCfg) (t : ASt) (d fr0 : Nat) : Prop :=
  d < 7 ∧ t.f d = 0 ∧ (¬ InB g.R (t.h d) ∨ d = fr0) ∧
    (t.h d < g.CAP ∨ (g.known = false ∧ d = fr0 ∧ t.h d ≤ g.CAP))

/-- `fr0` 列刚好停在口上：实盘高度已知。 -/
def Fresh (g : BCfg) (k H : Nat) (t : ASt) (b : Board) (fr0 : Nat) : Prop :=
  fr0 < 7 → t.f fr0 = 0 → ∃ e fr G0, ColM g k H (t.B fr0) (t.h fr0) 0 (t.m fr0) (colN b fr0) e fr G0 ∧
    (colN b fr0).length = G0 ∧ (t.h fr0 ≤ g.R ∨ g.R + 5 ≤ t.h fr0)

/-- 黑的一种应手，足以取胜（`Q`：已证状态或黑已四连的状态）。 -/
inductive Reply (g : BCfg) (Q : ASt → Prop) (t : ASt) (fr0 : Nat) : Prop
  | imm (d : Nat) (h : OpenT g t d fr0) (hw : NowW g t d (t.h d))
  | drop (d : Nat) (u : ASt) (h : OpenT g t d fr0)
      (hu : ColUpd t u d (fun r => t.B d r = 1 ∨ r = t.h d) (t.h d + 1) 0 (t.m d)) (hq : Q u)
  | flip (d : Nat) (u : ASt) (hd : d < 7) (hf : t.f d = 0 ∨ t.f d = 3) (ho : t.h d % 2 = 1)
      (hu : ColUpd t u d (fun r => t.B d r = 1) (t.h d) 2 (t.m d)) (hq : Q u)
  | late (d : Nat) (u1 u2 u3 : ASt) (hd : d < 7) (hf : t.f d = 0) (hR : t.h d = g.R)
      (h1 : ColUpd t u1 d (fun r => t.B d r = 1 ∨ r = g.R) (g.R + 1) 0 0) (q1 : Q u1)
      (B2 : Nat → Nat) (hB2 : ClimbB g (t.B d) B2 (t.h d) (t.m d) (g.R + 4) .black)
      (h2 : ColUpd t u2 d (fun r => B2 r = 1) (g.R + 5) 0 0) (q2 : Q u2)
      (h3 : ColUpd t u3 d (fun r => t.B d r = 1) (g.R + 1) 0 1) (q3 : Q u3)
  | free (d : Nat) (u1 u2 u3 : ASt) (hfr : g.free = true) (hd : d < 7) (hf : t.f d = 0) (hR : t.h d = g.R + 1)
      (h1 : t.m d = 0 → ColUpd t u1 d (fun r => t.B d r = 1 ∨ r = g.R + 1) (g.R + 2) 0 0 ∧ Q u1)
      (B2 : Nat → Nat) (hB2 : ClimbB g (t.B d) B2 (t.h d) (t.m d) (g.R + 5) .black)
      (h2 : ColUpd t u2 d (fun r => B2 r = 1) (g.R + 6) 0 (t.m d)) (q2 : Q u2)
      (h3 : ColUpd t u3 d (fun r => t.B d r = 1 ∧ r ≠ g.R) (g.R + 2) 0 (t.m d + 2)) (q3 : Q u3)

theorem legal_of {H : Nat} {b : Board} {d : Nat} (hd : d < 7) (h : (colN b d).length < H) :
    Legal H b ⟨d, hd⟩ := by
  have := colN_fin b ⟨d, hd⟩
  unfold Legal; rw [← this]; exact h

/-- 更新第 `d` 列（黑落子）之后的匹配。 -/
theorem matches_black {g : BCfg} {k H : Nat} {t u : ASt} {b : Board} {d : Nat} {p : Player} (hd : d < 7)
    (hM : Matches g k H t b) {PB : Nat → Prop} {h' f' m' : Nat} (hU : ColUpd t u d PB h' f' m')
    (hc : ∀ Bc', (∀ r, Bc' r = 1 ↔ PB r) → ColMatch g k H Bc' h' f' m' (colN b d ++ [p])) :
    Matches g k H u (play b ⟨d, hd⟩ p) := by
  refine matches_upd (c := d) (Bc' := u.B d) (fun c h1 _ => hM c h1) hU (fun c h1 => colN_play_ne h1) ?_ hU.B
  have : colN (play b ⟨d, hd⟩ p) d = colN b d ++ [p] := colN_play_eq (c0 := ⟨d, hd⟩)
  rw [this]; exact hc _ hU.B

/-- **应手有效**。 -/
theorem reply_sound {g : BCfg} {Q : ASt → Prop} {N k H : Nat} {t : ASt} {b : Board} {fr0 : Nat}
    (hg : g.Ok) (hH : HOk g k H) (hQ : ∀ u, Q u → (∀ N', N' < N → WinN g N' u) ∨ BadB g u)
    (hM : Matches g k H t b) (ht : toMove b = .black) (hnw : ¬ HasFour H b .white)
    (hN : empties H b ≤ N) (hF : Fresh g k H t b fr0) (hr : Reply g Q t fr0) : Won H b := by
  have hv := hM.valid
  -- 开放列：匹配数据、实盘高度、合法
  have hopen : ∀ d, OpenT g t d fr0 → ∃ (hd : d < 7), ∃ e fr G0,
      ColM g k H (t.B d) (t.h d) 0 (t.m d) (colN b d) e fr G0 ∧ (colN b d).length = G0 ∧
      G0 = rh g k (t.h d) ∧ (t.h d ≤ g.R ∨ g.R + 5 ≤ t.h d) ∧ (colN b d).length < H := by
    rintro d ⟨hd, hf, hb, hC⟩
    refine ⟨hd, ?_⟩
    have key : ∃ e fr G0, ColM g k H (t.B d) (t.h d) 0 (t.m d) (colN b d) e fr G0 ∧ (colN b d).length = G0 ∧
        (t.h d ≤ g.R ∨ g.R + 5 ≤ t.h d) := by
      by_cases hdf : d = fr0
      · subst hdf; exact hF hd hf
      · obtain ⟨e, fr, G0, M⟩ := hM d hd
        have h1 : ¬ InB g.R (t.h d) := by
          rcases hb with h | h
          · exact h
          · exact absurd h hdf
        have h2 : t.h d < g.CAP := by
          rcases hC with h | h
          · exact h
          · exact absurd h.2.1 hdf
        have := open_len M hf h1 h2
        rw [hf] at M
        exact ⟨e, fr, G0, M, this.1, by omega⟩
    obtain ⟨e, fr, G0, M, h1, h2⟩ := key
    have h3 := rh_shape M.shape h2
    refine ⟨e, fr, G0, M, h1, h3, h2, ?_⟩
    have hb := h_bd hg hH M
    have hC1 : g.known = true → t.h d < g.CAP := by
      intro h; rcases hC with h4 | h4
      · exact h4
      · rw [h] at h4; cases h4.1
    have hC2 : t.h d ≤ g.CAP := by omega
    rw [h1, h3]; unfold rh
    rcases hb with a | a
    · have := hC1 a.1; split <;> omega
    · split <;> omega
  -- 停在块里的列合法
  have hinb : ∀ d, d < 7 → t.f d = 0 → InB g.R (t.h d) → (colN b d).length < H := by
    intro d hd hf hb
    obtain ⟨e, fr, G0, M⟩ := hM d hd
    have h1 := inblk_n M hf hb
    have h2 := h_bd hg hH M
    have h3 := inB_mode hg M hb
    rcases h2 with a | a <;> rcases h3 with c | c
    · split at h1 <;> omega
    · rw [a.1] at c; cases c.1
    · rw [a.1] at c; cases c.1
    · split at h1 <;> omega
  rcases hr with ⟨d, h, hw⟩ | ⟨d, u, h, hu, hq⟩ | ⟨d, u, hd, hf, ho, hu, hq⟩ | ⟨d, u1, u2, u3, hd, hf, hR, h1, q1, B2, hB2, h2, q2, h3, q3⟩ |
    ⟨d, u1, u2, u3, hfr, hd, hf, hR, h1, B2, hB2, h2, q2, h3, q3⟩
  · obtain ⟨hd, e, fr, G0, M, n1, n2, n3, n4⟩ := hopen d h
    obtain ⟨_, _, _, D⟩ := hM.data
    exact won_now ht hnw (legal_of hd n4) (now_win D (c0 := ⟨d, hd⟩) (legal_of hd n4) (by rw [n1, n2]) hw)
  · obtain ⟨hd, e, fr, G0, M, n1, n2, n3, n4⟩ := hopen d h
    refine won_child hH hv ht hnw (legal_of hd n4) (hQ u hq) (matches_black hd hM hu fun Bc' hB => ?_) hN
    have hocc := M.occ (t.h d) (Nat.le_refl _)
    obtain ⟨e', fr', G', M', _⟩ := M.drop (Bc' := Bc') hg (q := .black) n1 n3 (fun _ => rfl)
      (by
        have hC := h.2.2.2
        rcases ok_num hg with ⟨a, a2, _⟩ | ⟨a, _⟩
        · rw [a] at hC ⊢; simp only [ite_true, Bool.true_eq_false, false_and, or_false] at hC ⊢; omega
        · rw [a]; simp only [Bool.false_eq_true, ite_false, and_true]
          rcases hC with h | h
          · exact Or.inl h
          · have := h.2.2; omega) n4
      (fun r hr => by
        rw [hB r]; constructor
        · rintro (a | a)
          · exact a
          · exact absurd a hr
        · exact Or.inl)
      ⟨fun _ => rfl, fun _ => (hB _).mpr (Or.inr rfl)⟩
    exact ⟨e', fr', G', M'⟩
  · obtain ⟨e, fr, G0, M⟩ := hM d hd
    have n4 : (colN b d).length < H := by
      have h1 := M.hi
      have h2 := (tail_col M hf).1
      have h3 := G0_par hg.R2 M.shape
      have h4 := M.lo
      have h5 := hH.H2
      omega
    refine won_child hH hv ht hnw (legal_of hd n4) (hQ u hq) (matches_black hd hM hu fun Bc' hB => ?_) hN
    exact ⟨e, fr, G0, (M.flip hf ho n4).congr hB⟩
  · obtain ⟨e, fr, G0, M⟩ := hM d hd
    have hb : InB g.R (t.h d) := Or.inl hR
    have n4 := hinb d hd hf hb
    rw [hf] at M
    rcases M.late hg hR n4 with ⟨_, c1⟩ | ⟨_, c1⟩ | c1
    · refine won_child hH hv ht hnw (legal_of hd n4) (hQ u1 q1) (matches_black hd hM h1 fun Bc' hB => ?_) hN
      exact c1 Bc' hB
    · refine won_child hH hv ht hnw (legal_of hd n4) (hQ u2 q2) (matches_black hd hM h2 fun Bc' hB => ?_) hN
      exact c1 Bc' (fun r => by rw [hB r]; exact hB2 r)
    · refine won_child hH hv ht hnw (legal_of hd n4) (hQ u3 q3) (matches_black hd hM h3 fun Bc' hB => ?_) hN
      obtain ⟨e', fr', G', M'⟩ := c1
      exact ⟨e', fr', G', M'.congr hB⟩
  · obtain ⟨e, fr, G0, M⟩ := hM d hd
    have hb : InB g.R (t.h d) := Or.inr (Or.inl hR)
    have n4 := hinb d hd hf hb
    rw [hf] at M
    rcases M.freeB hg hfr hR n4 with ⟨hm0, _, c1⟩ | ⟨_, c1⟩ | c1
    · refine won_child hH hv ht hnw (legal_of hd n4) (hQ u1 (h1 hm0).2) (matches_black hd hM (h1 hm0).1 fun Bc' hB => ?_) hN
      exact c1 Bc' hB
    · refine won_child hH hv ht hnw (legal_of hd n4) (hQ u2 q2) (matches_black hd hM h2 fun Bc' hB => ?_) hN
      exact c1 Bc' (fun r => by rw [hB r]; exact hB2 r)
    · refine won_child hH hv ht hnw (legal_of hd n4) (hQ u3 q3) (matches_black hd hM h3 fun Bc' hB => ?_) hN
      exact c1 Bc' hB

end C4W7.Block
