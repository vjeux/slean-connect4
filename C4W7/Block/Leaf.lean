import C4W7.Block.Node

/-!
# 镜像、节点归纳步、双威胁叶子 (`C4W7.Block.Leaf`)
-/

namespace C4W7.Block

open C4W7

/-! ## 镜像 -/

def mirS (s : ASt) : ASt where
  B := fun c => s.B (6 - c)
  h := fun c => s.h (6 - c)
  f := fun c => s.f (6 - c)
  m := fun c => s.m (6 - c)

theorem colN_mirror {b : Board} {c : Nat} (hc : c < 7) : colN (mirrorBoard b) c = colN b (6 - c) := by
  unfold colN
  rw [dite_eq_left hc, dite_eq_left (by omega : 6 - c < 7)]
  show b (Fin.rev ⟨c, hc⟩) = _
  congr 1
  exact Fin.ext (by simp only [Fin.val_rev]; omega)

/-- 状态左右对称。 -/
def SymS (s : ASt) : Prop :=
  ∀ c, c < 7 → (∀ r, s.B c r = 1 ↔ s.B (6 - c) r = 1) ∧ s.h c = s.h (6 - c) ∧ s.f c = s.f (6 - c) ∧ s.m c = s.m (6 - c)

theorem Matches.mir {g : BCfg} {k H : Nat} {s : ASt} {b : Board} (hM : Matches g k H s b) :
    Matches g k H (mirS s) (mirrorBoard b) := by
  intro c hc; rw [colN_mirror hc]; exact hM (6 - c) (by omega)

theorem Matches.of_mir {g : BCfg} {k H : Nat} {s : ASt} {b : Board} (hM : Matches g k H (mirS s) b) :
    Matches g k H s (mirrorBoard b) := by
  intro c hc
  have h := hM (6 - c) (by omega)
  have e : 6 - (6 - c) = c := by omega
  rw [colN_mirror hc]
  unfold mirS at h; simp only [e] at h; exact h

theorem Matches.symm {g : BCfg} {k H : Nat} {s : ASt} {b : Board} (hS : SymS s) (hM : Matches g k H s b) :
    Matches g k H s (mirrorBoard b) := by
  intro c hc
  obtain ⟨h1, h2, h3, h4⟩ := hS c hc
  rw [colN_mirror hc, h2, h3, h4]
  exact (hM (6 - c) (by omega)).fs h1 (Or.inl rfl)

theorem empties_mirror {H : Nat} (b : Board) : empties H (mirrorBoard b) = empties H b := by
  unfold empties; rw [totalStones_mirrorBoard]

theorem WinN.mir {g : BCfg} {N : Nat} {s : ASt} (hw : WinN g N s) : WinN g N (mirS s) := by
  intro k H b hH hM ht hnw hN
  have := hw k H (mirrorBoard b) hH hM.of_mir (by rw [toMove_mirrorBoard]; exact ht)
    (fun h => hnw (hasFour_of_mirrorBoard h)) (by rw [empties_mirror]; exact hN)
  have := won_mirrorBoard this
  rwa [mirrorBoard_involutive] at this

theorem WinN.of_mir {g : BCfg} {N : Nat} {s : ASt} (hw : WinN g N (mirS s)) : WinN g N s := by
  intro k H b hH hM ht hnw hN
  have := hw k H (mirrorBoard b) hH hM.mir (by rw [toMove_mirrorBoard]; exact ht)
    (fun h => hnw (hasFour_of_mirrorBoard h)) (by rw [empties_mirror]; exact hN)
  have := won_mirrorBoard this
  rwa [mirrorBoard_involutive] at this

/-! ## 节点 -/

/-- 白先、高度为偶数：盘不满。 -/
theorem not_full {H : Nat} {b : Board} (h2 : H % 2 = 0) (ht : toMove b = .white) : ¬ BoardFull H b := by
  intro hf
  have : totalStones b = 7 * H := by unfold totalStones; simp only [hf _]; omega
  unfold toMove at ht
  rw [ite_eq_left (by omega)] at ht; cases ht

/-- 白的每一步都有着落 ⇒ 黑必胜。 -/
theorem win_of_cols {g : BCfg} {N : Nat} {s : ASt}
    (h : ∀ k H b, HOk g k H → Matches g k H s b → toMove b = .white → ¬ HasFour H b .white →
      ¬ HasFour H b .black → empties H b ≤ N → ∀ c, Legal H b c → Won H (play b c .white)) : WinN g N s := by
  intro k H b hH hM ht hnw hN
  by_cases hnb : HasFour H b .black
  · exact won_of_hasFour_black hnb hnw
  · exact won_step_white ht hnw (not_full hH.H2 ht) (h k H b hH hM ht hnw hnb hN)

theorem nodeG_sound {g : BCfg} {Q : ASt → Prop} {N : Nat} {s : ASt} {pa pl : Nat → Nat} (hg : g.Ok)
    (hQ : ∀ u, Q u → (∀ N', N' < N → WinN g N' u) ∨ BadB g u) (hself : ∀ N', N' < N → WinN g N' s)
    (hB : BaseOK g s pa pl)
    (hA : ∀ c, c < 7 → ActG g Q N s pa pl c ∨ (SymS s ∧ ActG g Q N s pa pl (6 - c))) : WinN g N s := by
  refine win_of_cols fun k H b hH hM ht hnw hnb hN c hl => ?_
  rcases hA c.val c.isLt with h | ⟨hS, h⟩
  · exact colG_sound hg hH hQ hself hB h hM ht hnw hnb hN hl
  · have e : 6 - c.val = c.rev.val := by simp only [Fin.val_rev]; omega
    rw [e] at h
    have hl' : Legal H (mirrorBoard b) c.rev := by unfold Legal at hl ⊢; simpa using hl
    have := colG_sound (b := mirrorBoard b) (c0 := c.rev) hg hH hQ hself hB h (hM.symm hS)
      (by rw [toMove_mirrorBoard]; exact ht) (fun h => hnw (hasFour_of_mirrorBoard h))
      (fun h => hnb (hasFour_of_mirrorBoard h)) (by rw [empties_mirror]; exact hN) hl'
    rw [play_mirrorBoard, Fin.rev_rev] at this
    have := won_mirrorBoard this
    rwa [mirrorBoard_involutive] at this

theorem node_sound {g : BCfg} {Q : ASt → Prop} {N : Nat} {s : ASt} {pa pl : Nat → Nat} (hg : g.Ok)
    (hQ : ∀ u, Q u → (∀ N', N' < N → WinN g N' u) ∨ BadB g u) (hself : ∀ N', N' < N → WinN g N' s)
    (hB : BaseOK g s pa pl)
    (hA : ∀ c, c < 7 → ActOK g Q s pa pl c ∨ (SymS s ∧ ActOK g Q s pa pl (6 - c))) : WinN g N s :=
  nodeG_sound hg hQ hself hB fun c hc => (hA c hc).imp (fun h => h.gen hg hQ) fun h => ⟨h.1, h.2.gen hg hQ⟩

/-! ## 双威胁叶子 -/

/-- 白的动作安全（不含应手）。 -/
structure SafeOK (g : BCfg) (s : ASt) (pa pl : Nat → Nat) (c : Nat) : Prop where
  opn : ¬ Ans g (s.h c) (s.f c) →
    FlatOK g.T (fun c' r => WPs g s pa pl False c' r ∨ Cell c (s.h c) c' r) (Cov g s) ∧
    VertOK (fun c' r => WVs g s pa pl False c' r ∨ Cell c (s.h c) c' r)
  leave : InBlk g.R (s.h c) (s.f c) → (pa c = 0 ∨ leaveT g.R (s.h c) ≤ pa c) →
    FlatOK g.T (fun c' r => WPs g s pa pl False c' r ∨ Cell c (leaveT g.R (s.h c)) c' r) (Cov g s)
  clos : g.known = true → s.f c = 3 → s.h c % 2 = 1 → pa c = 0 →
      FlatOK g.T (fun c' r => WPs g s pa pl False c' r ∨ Cell c (g.T - 1) c' r) (Cov g s) ∧
      VertOK (fun c' r => WVs g s pa pl False c' r ∨ (s.h c = g.T - 1 ∧ Cell c (g.T - 1) c' r))

theorem now_mono {g : BCfg} {s t : ASt} {d r : Nat} (hB : ∀ c r, c < 7 → s.B c r = 1 → t.B c r = 1)
    (hm : ∀ c, c < 7 → t.m c = s.m c) (hh : ∀ c, c < 7 → s.h c ≤ t.h c)
    (hE : ∀ c, c < 7 → t.h c = g.R + 2 → s.h c = g.R + 2 ∧ ∀ r, t.B c r = 1 → s.B c r = 1)
    (h : NowW g s d r) : NowW g t d r := by
  have hbl : ∀ c r, c < 7 → BLc g (s.B c) (s.m c) r → BLc g (t.B c) (t.m c) r := by
    intro c r hc h
    rw [hm c hc]; unfold BLc at h ⊢
    rcases h with ⟨a, b⟩ | h | h
    · exact Or.inl ⟨hB c r hc a, b⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hbu : ∀ c r, c < 7 → BUc g (s.B c) (s.h c) (s.m c) r → BUc g (t.B c) (t.h c) (t.m c) r := by
    intro c r hc h
    rw [hm c hc]; unfold BUc at h ⊢
    rcases h with ⟨a, b, e⟩ | ⟨a, h⟩
    · refine Or.inl ⟨hB c r hc a, b, ?_⟩
      rintro ⟨e1, e2, e3, e4, e5⟩
      obtain ⟨h1, h2⟩ := hE c hc e2
      exact e ⟨e1, h1, h2 _ e3, h2 _ e4, e5⟩
    · exact Or.inr ⟨by have := hh c hc; omega, h⟩
  rcases h with ⟨a, h⟩ | ⟨a, h⟩ | h | h
  · refine Or.inl ⟨a, h.mono fun c r hc h => ?_⟩
    rcases h with h | h
    · exact Or.inl (hbl c r hc h)
    · exact Or.inr h
  · refine Or.inr (Or.inl ⟨a, h.mono fun c r hc h => ?_⟩)
    rcases h with h | h
    · exact Or.inl (hbu c r hc h)
    · exact Or.inr h
  · exact Or.inr (Or.inr (Or.inl (h.mono hbl)))
  · exact Or.inr (Or.inr (Or.inr (h.mono hbu)))

open Classical in
/-- 更新第 `c` 列的具体状态。 -/
noncomputable def updS (s : ASt) (c : Nat) (PB : Nat → Prop) (h' f' m' : Nat) : ASt where
  B := fun d r => if d = c then (if PB r then 1 else 0) else s.B d r
  h := fun d => if d = c then h' else s.h d
  f := fun d => if d = c then f' else s.f d
  m := fun d => if d = c then m' else s.m d

theorem updS_upd (s : ASt) (c : Nat) (PB : Nat → Prop) (h' f' m' : Nat) :
    ColUpd s (updS s c PB h' f' m') c PB h' f' m' := by
  unfold updS
  refine ⟨fun d _ hd r => ?_, fun d _ hd => ?_, fun d _ hd => Or.inl ?_, fun d _ hd => ?_, fun r => ?_, ?_, Or.inl ?_, ?_⟩
  · simp only [ite_eq_right hd]
  · simp only [ite_eq_right hd]
  · simp only [ite_eq_right hd]
  · simp only [ite_eq_right hd]
  · by_cases h : PB r <;> simp [h]
  all_goals simp

open Classical in
theorem climbB_exists (g : BCfg) (Bc : Nat → Nat) (h m last : Nat) (q : Player) : ∃ B', ClimbB g Bc B' h m last q :=
  ⟨fun r => if (Bc r = 1 ∨ (h < r ∧ r < last ∧ (r - h) % 2 = 1 ∧ ¬ (m ≠ 0 ∧ g.R ≤ r ∧ r < g.R + 4)) ∨
    (h ≤ r ∧ r = last ∧ q = .black)) then 1 else 0, fun r => by
      dsimp only
      by_cases h : (Bc r = 1 ∨ (h < r ∧ r < last ∧ (r - h) % 2 = 1 ∧ ¬ (m ≠ 0 ∧ g.R ≤ r ∧ r < g.R + 4)) ∨
        (h ≤ r ∧ r = last ∧ q = .black))
      · rw [ite_eq_left h]; exact ⟨fun _ => h, fun _ => rfl⟩
      · rw [ite_eq_right h]; exact ⟨fun h1 => absurd h1 (by decide), fun h1 => absurd h1 h⟩⟩

/-- 两个开放列各有一个现成的致胜格。 -/
def DblOK (g : BCfg) (s : ASt) : Prop :=
  ∃ c1 c2, c1 < 7 ∧ c2 < 7 ∧ c1 ≠ c2 ∧ ¬ Ans g (s.h c1) (s.f c1) ∧ ¬ Ans g (s.h c2) (s.f c2) ∧
    NowW g s c1 (s.h c1) ∧ NowW g s c2 (s.h c2)

/-- 白动了第 `c` 列之后，另一列的致胜格还在。 -/
theorem dbl_reply {g : BCfg} {Q : ASt → Prop} {s t : ASt} {c : Nat} {PB : Nat → Prop} {h' f' m' : Nat} (hD : DblOK g s)
    (hU : t = updS s c PB h' f' m') (hm : m' = s.m c) (hh : s.h c ≤ h')
    (hP : ∀ r, s.B c r = 1 → PB r) (hE : h' = g.R + 2 → s.h c = g.R + 2 ∧ ∀ r, PB r → s.B c r = 1) (fr0 : Nat) :
    Reply g Q t fr0 := by
  obtain ⟨c1, c2, h1, h2, hne, a1, a2, w1, w2⟩ := hD
  have key : ∀ d, d < 7 → d ≠ c → ¬ Ans g (s.h d) (s.f d) → NowW g s d (s.h d) → Reply g Q t fr0 := by
    intro d hd hdc ha hw
    have U := updS_upd s c PB h' f' m'
    rw [← hU] at U
    have e1 := U.oh d hd hdc
    have e2 : t.f d = s.f d := by rw [hU]; unfold updS; simp [hdc]
    refine Reply.imm d ⟨hd, ?_, Or.inl ?_, Or.inl ?_⟩ ?_
    · rw [e2]; exact Classical.byContradiction fun h => ha (Or.inl h)
    · rw [e1]; exact fun h => ha (Or.inr (Or.inr h))
    · rw [e1]; exact Nat.lt_of_not_le fun h => ha (Or.inr (Or.inl h))
    · rw [e1]
      refine now_mono (fun c' r hc' hb => ?_) (fun c' hc' => ?_) (fun c' hc' => ?_) (fun c' hc' he => ?_) hw
      · by_cases h : c' = c
        · subst h; exact (U.B r).mpr (hP r hb)
        · exact (U.oB c' hc' h r).mpr hb
      · by_cases h : c' = c
        · subst h; rw [U.m, hm]
        · exact U.om c' hc' h
      · by_cases h : c' = c
        · subst h; rw [U.h]; exact hh
        · rw [U.oh c' hc' h]; exact Nat.le_refl _
      · by_cases h : c' = c
        · subst h; rw [U.h] at he
          obtain ⟨e3, e4⟩ := hE he
          exact ⟨e3, fun r hr => e4 r ((U.B r).mp hr)⟩
        · rw [U.oh c' hc' h] at he
          exact ⟨he, fun r hr => (U.oB c' hc' h r).mp hr⟩
  by_cases h : c1 = c
  · exact key c2 h2 (fun h3 => hne (by omega)) a2 w2
  · exact key c1 h1 h a1 w1

theorem dbl_act {g : BCfg} {Q : ASt → Prop} {s : ASt} {pa pl : Nat → Nat} {c : Nat} (hg : g.Ok) (hD : DblOK g s)
    (hS : SafeOK g s pa pl c) : ActOK g Q s pa pl c where
  opn ha := by
    obtain ⟨h1, h2⟩ := hS.opn ha
    refine ⟨h1, h2, _, 7, updS_upd s c _ _ _ _, Or.inr (Nat.le_refl _), dbl_reply hD rfl rfl (by omega) (fun _ h => h) (fun h => ?_) 7⟩
    exact absurd (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))) ha
  leave hib hpa := by
    have h1 := hS.leave hib hpa
    obtain ⟨B', hB'⟩ := climbB_exists g (s.B c) (s.h c) (s.m c) (leaveT g.R (s.h c)) .white
    have h2 : s.h c ≤ leaveT g.R (s.h c) ∧ g.R + 4 ≤ leaveT g.R (s.h c) := by
      have := hib.2; unfold InB at this; unfold leaveT; split <;> omega
    refine ⟨h1, _, 7, B', hB', updS_upd s c _ _ _ _, Or.inr (Nat.le_refl _), dbl_reply hD rfl rfl (by omega) (fun r h => (hB' r).mpr (Or.inl h)) (fun h => ?_) 7⟩
    omega
  clos hf ho hpa hhT := by
    obtain ⟨B', hB'⟩ := climbB_exists g (s.B c) (s.h c) (s.m c) (closeL g (s.h c)) .white
    refine ⟨fun hk => ?_, _, B', hB', updS_upd s c _ _ _ _, ?_⟩
    · have hkn := hg.kn hk
      refine hS.clos hk ?_ ho hpa
      rcases hf with h | ⟨h, _⟩
      · exact h
      · rw [hk] at h; cases h
    · have C2 := hg.C2
      have R2 := hg.R2
      by_cases h1 : s.h c ≤ closeL g (s.h c) + 1 ∧ (closeL g (s.h c) + 1 = g.R + 2 → closeL g (s.h c) + 1 = s.h c)
      · refine dbl_reply hD rfl rfl h1.1 (fun r h => (hB' r).mpr (Or.inl h)) (fun h => ⟨by have := h1.2 h; omega, fun r hr => ?_⟩) 7
        rcases (hB' r).mp hr with a | a | a
        · exact a
        · have := h1.2 h; omega
        · cases a.2.2
      · exfalso; apply h1
        unfold closeL
        rcases ok_num hg with ⟨a, b, d, e⟩ | ⟨a, b, d, e⟩
        · have := hhT a
          rw [a]; simp only [ite_true]; omega
        · rw [a]; simp only [Bool.false_eq_true, ite_false]
          split <;> omega

theorem dbl_sound {g : BCfg} {s : ASt} {pa pl : Nat → Nat} (hg : g.Ok) (hB : BaseOK g s pa pl)
    (hS : ∀ c, c < 7 → SafeOK g s pa pl c) (hD : DblOK g s) : ∀ N, WinN g N s := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    exact node_sound (Q := fun _ => False) hg (fun _ h => h.elim) ih hB fun c hc => Or.inl (dbl_act hg hD (hS c hc))

end C4W7.Block
