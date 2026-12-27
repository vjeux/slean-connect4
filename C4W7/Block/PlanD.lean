import C4W7.Block.PlanC

/-!
# 计划（四）：黑按计划应，必胜 (`C4W7.Block.PlanD`)
-/

namespace C4W7.Block

open C4W7

variable {g : BCfg} {k H : Nat} {s : ASt} {pa pl : Nat → Nat} {mm y : Nat}

def TopC (g : BCfg) (mm w c r : Nat) : Prop := c = w ∧ w ≠ mm ∧ g.known = true ∧ r + 1 = g.T
def TopV (g : BCfg) (s : ASt) (mm w c r : Nat) : Prop := TopC g mm w c r ∧ s.h w + 1 = g.T
def UC (g : BCfg) (s : ASt) (mm y f c r : Nat) : Prop :=
  c = f ∧ ((f ≠ mm ∧ UUc g (s.h f) r) ∨ (f = mm ∧ UmC (s.h f) y r))
def RC (g : BCfg) (s : ASt) (mm f c r : Nat) : Prop :=
  c = f ∧ f ≠ mm ∧ s.h f = g.R + 1 ∧ s.B f g.R = 1 ∧ r = g.R

def SafeP (g : BCfg) (s : ASt) (mm y : Nat) (P V E : Nat → Nat → Prop) : Prop :=
  FlatOK g.T P (C2 g s mm y) ∧ VertOK V ∧ (XX g mm y → UpOK g.R P E (C2 g s mm y))

/-- 先手交换：白每用掉一列的最后一格，黑翻另一列。 -/
def TempoOK (g : BCfg) (s : ASt) (mm y : Nat) :
    Nat → (Nat → Prop) → (Nat → Prop) → (Nat → Nat → Prop) → (Nat → Nat → Prop) → (Nat → Nat → Prop) → Prop
  | 0, both, _, _, _, _ => ∀ c, c < 7 → ¬ both c
  | n + 1, both, bo, P, V, E => ∀ w, w < 7 → both w →
      SafeP g s mm y (fun c r => P c r ∨ TopC g mm w c r) (fun c r => V c r ∨ TopV g s mm w c r) E ∧
      ∃ f, f < 7 ∧ f ≠ w ∧ (both f ∨ bo f) ∧
        SafeP g s mm y (fun c r => (P c r ∨ TopC g mm w c r) ∨ UC g s mm y f c r)
          (fun c r => V c r ∨ TopV g s mm w c r) (fun c r => E c r ∨ RC g s mm f c r) ∧
        TempoOK g s mm y n (fun c => both c ∧ c ≠ w ∧ c ≠ f) (fun c => bo c ∧ c ≠ f)
          (fun c r => (P c r ∨ TopC g mm w c r) ∨ UC g s mm y f c r)
          (fun c r => V c r ∨ TopV g s mm w c r) (fun c r => E c r ∨ RC g s mm f c r)

variable {both bo both' bo' : Nat → Prop} {P V E P' V' E' : Nat → Nat → Prop} {c : Nat} {col : List Player}

theorem ColI.mono (I : ColI g k H s pa pl mm y both bo P V E c col) (hP : ∀ r, P c r → P' c r) (hV : ∀ r, V c r → V' c r)
    (hE : ∀ r, E c r → E' c r) (h1 : both c → both' c) (h2 : both' c → both c) (h3 : bo' c → bo c) :
    ColI g k H s pa pl mm y both' bo' P' V' E' c col := by
  cases I with
  | live hc hf M a1 a2 a3 a4 a5 a6 a7 =>
    exact .live hc hf M (fun r h => hP r (a1 r h)) (fun r h => hV r (a2 r h)) (fun h h' => hV _ (a3 h h')) (fun h => hE _ (a4 h))
      (fun h h' => h1 (a5 h h')) (fun h => a6 (h.elim (fun h => Or.inl (h2 h)) fun h => Or.inr (h3 h))) (fun h => a7 (h3 h))
  | flipd hc M a1 a2 nb =>
    exact .flipd hc M (fun r h => hP r (a1 r h)) (fun h => hE _ (a2 h)) ⟨fun h => nb.1 (h2 h), fun h => nb.2 (h3 h)⟩
  | shut hc M hx a1 a2 a3 nb =>
    exact .shut hc M hx (fun r h => hP r (a1 r h)) (fun h r h' => hP r (a2 h r h')) (fun h => hE _ (a3 h))
      ⟨fun h => nb.1 (h2 h), fun h => nb.2 (h3 h)⟩
  | mlive hc M hn a1 a2 a3 a4 hb hbo =>
    exact .mlive hc M hn (fun r h => hP r (a1 r h)) (fun r h => hV r (a2 r h)) (hV _ a3) (fun h => hV _ (a4 h)) (h1 hb) (fun h => hbo (h3 h))
  | mflip hc M hq hqn hn hpar hold hnew a1 nb =>
    exact .mflip hc M hq hqn hn hpar hold hnew (fun r h => hP r (a1 r h)) ⟨fun h => nb.1 (h2 h), fun h => nb.2 (h3 h)⟩
  | marm hc M hx hn a1 a2 a3 a4 nb =>
    exact .marm hc M hx hn (fun r h => hP r (a1 r h)) (fun r h => hV r (a2 r h)) (hV _ a3) (fun h => hV _ (a4 h))
      ⟨fun h => nb.1 (h2 h), fun h => nb.2 (h3 h)⟩

/-- 白在这一列用掉最后一格（或模式二那列到了致胜格下两格）。 -/
def LastAt (g : BCfg) (k H mm y c n : Nat) : Prop := (c ≠ mm ∧ n + 1 = H) ∨ (c = mm ∧ n + 2 = Yr g k y)

theorem ColI.last (hg : g.Ok) (hH : HOk g k H) (I : ColI g k H s pa pl mm y both bo P V E c col)
    (hc7 : c < 7) (hPoi : PoiOK g s c (pa c) (pl c))
    (hPo : ∀ e fr G0, ColM g k H (s.B c) (s.h c) 3 (s.m c) col e fr G0 → PoiL g k (pa c) (pl c) (s.h c) 3 (s.m c) col.length)
    (hm : mm < 7 → PM g s mm y)
    (hL : LastAt g k H mm y c col.length) :
    (both c ∧ ¬ bo c) ∧ (∀ (both' bo' : Nat → Prop) (P' V' E' : Nat → Nat → Prop), (∀ r, P c r → P' c r) → (∀ r, V c r → V' c r) → (∀ r, E c r → E' c r) → (∀ r, TopC g mm c c r → P' c r) →
      (¬ both' c ∧ ¬ bo' c) → ColI g k H s pa pl mm y both' bo' P' V' E' c (col ++ [.white])) := by
  have H2 := hH.H2
  cases I with
  | live hc hf M a1 a2 a3 a4 a5 a6 a7 =>
    have hn : col.length + 1 = H := by rcases hL with h | h
                                       · exact h.2
                                       · exact absurd h.1 hc
    have hp := (last_par hH hg.R2 M.shape M.tail (Or.inr rfl) M.lo).2 hn
    have hPL := hPo _ _ _ M
    have hpa : pa c = 0 := by
      refine Classical.byContradiction fun h0 => ?_
      have h1 := hPL.any h0
      have h2 := hPL.gt h0
      rcases ok_num hg with ⟨a, b⟩ | ⟨a, b⟩
      · have := hH.kn a; omega
      · have := hH.un a; omega
    have hpl : pl c = 0 := Classical.byContradiction fun h0 => (hPoi.l h0).1 hpa
    refine ⟨⟨a5 hp hpa, fun h => a7 h hpa⟩, fun _ _ _ _ _ hP hV hE hT nb => .shut hc M (Or.inr ⟨rfl, rfl, hn⟩) ?_ ?_ (fun h => hE _ (a4 h)) nb⟩
    · rintro r h
      rw [hpa, hpl] at a1
      exact hP r (a1 r h)
    · intro _ r hr
      by_cases hk : g.known = true
      · exact hT r ⟨rfl, hc, hk, white_new_close hg hH hk hn hr⟩
      · exact hP r (a1 r (Or.inr (white_new_stay hg hH M hPL True (by omega) (Or.inl trivial) (fun h => absurd h hk) hr)))
  | flipd hc M =>
    exfalso
    have hn : col.length + 1 = H := by rcases hL with h | h
                                       · exact h.2
                                       · exact absurd h.1 hc
    have hG := G0_par hg.R2 M.shape
    rcases M.tail with ⟨h, _⟩ | ⟨_, h1, q, q1, q2, q3, q4, _⟩ | ⟨h, _⟩ <;> omega
  | @shut hc col' φ e fr G0 M hx =>
    exfalso
    have hn : col.length + 1 = H := by rcases hL with h | h
                                       · exact h.2
                                       · exact absurd h.1 hc
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hl'⟩
    · rcases M.tail with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
    · rw [len_app] at hn; omega
  | mlive hc M hn a1 a2 a3 a4 hb hbo =>
    refine ⟨⟨hb, hbo⟩, fun _ _ _ _ _ hP hV hE hT nb => .marm hc M rfl ?_ (fun r h => hP r (a1 r h)) (fun r h => hV r (a2 r h)) (hV _ a3) (fun h => hV _ (a4 h)) nb⟩
    rcases hL with h | h
    · exact absurd hc h.1
    · exact h.2
  | @mflip hc col' e fr G0 M hq hqn hn hpar =>
    exfalso
    subst hc
    have hpm := hm hc7
    have hp := last_par hH hg.R2 M.shape M.tail (Or.inr rfl) M.lo
    have he := hpm.he
    have hy := (yr_facts hg hH hpm).2.2.2
    rcases hL with h | h
    · exact h.1 rfl
    · omega
  | @marm hc col' e fr G0 M hx hn =>
    exfalso
    subst hx
    rw [len_app] at hL
    rcases hL with h | h
    · exact h.1 hc
    · omega

/-- 被翻。 -/
theorem ColI.flipB (hg : g.Ok) (hH : HOk g k H) (hc7 : c < 7) (hm : mm < 7 → PM g s mm y) (I : ColI g k H s pa pl mm y both bo P V E c col) (hb : both c ∨ bo c) :
    col.length < H ∧ (∀ (both' bo' : Nat → Prop) (P' V' E' : Nat → Nat → Prop), (∀ r, P c r → P' c r) → (∀ r, E c r → E' c r) → (∀ r, UC g s mm y c c r → P' c r) → (∀ r, RC g s mm c c r → E' c r) →
      (¬ both' c ∧ ¬ bo' c) → ColI g k H s pa pl mm y both' bo' P' V' E' c (col ++ [.black])) := by
  have H2 := hH.H2
  have hno : (¬ both c ∧ ¬ bo c) → False := fun h => hb.elim h.1 h.2
  cases I with
  | live hc hf M a1 a2 a3 a4 a5 a6 a7 =>
    have ho := a6 hb
    have hp := (last_par hH hg.R2 M.shape M.tail (Or.inr rfl) M.lo).1
    have hl : col.length < H := by have := M.hi; omega
    refine ⟨hl, fun _ _ _ _ _ hP hE hU hR nb => .flipd hc (M.flip (Or.inr rfl) ho hl) ?_ ?_ nb⟩
    · rintro r (h | h)
      · exact hP r (a1 r (Or.inl h))
      · exact hU r ⟨rfl, Or.inl ⟨hc, h⟩⟩
    · rintro (h | h)
      · exact hE _ (a4 h)
      · exact hR _ ⟨rfl, hc, h.1, h.2, rfl⟩
  | flipd hc M a1 a2 nb => exact (hno nb).elim
  | shut hc M hx a1 a2 a3 nb => exact (hno nb).elim
  | mlive hc M hn a1 a2 a3 a4 hb hbo =>
    subst hc
    have hl : col.length < H := by have := (yr_facts hg hH (hm hc7)).1; omega
    refine ⟨hl, fun _ _ _ _ _ hP hE hU hR nb => .mflip rfl M hn (by rw [len_app]; omega) (by rw [len_app]; omega) (by rw [len_app]; omega)
      (fun z hz => cl_app_lt hz) ?_ ?_ nb⟩
    · intro z h1 h2
      rw [len_app] at h2
      have : z = col.length := by omega
      subst this
      rw [cl_app_eq rfl]
      simp [pcode]
    · rintro r (h | h | h)
      · exact hP r (a1 r (Or.inl h))
      · exact hP r (a1 r (Or.inr h))
      · exact hU r ⟨rfl, Or.inr ⟨rfl, h⟩⟩
  | mflip hc M hq hqn hn hpar hold hnew a1 nb => exact (hno nb).elim
  | marm hc M hx hn a1 a2 a3 a4 nb => exact (hno nb).elim

/-- 黑应在正上方。 -/
theorem ColI.stay (hg : g.Ok) (hH : HOk g k H) (hc7 : c < 7) (hm : mm < 7 → PM g s mm y)
    (I : ColI g k H s pa pl mm y both bo P V E c col) (hl : col.length < H) (hL : ¬ LastAt g k H mm y c col.length)
    (hY : c = mm → col.length + 1 ≠ Yr g k y) :
    col.length + 1 < H ∧ ColI g k H s pa pl mm y both bo P V E c ((col ++ [.white]) ++ [.black]) := by
  have H2 := hH.H2
  unfold LastAt at hL
  cases I with
  | live hc hf M a1 a2 a3 a4 a5 a6 a7 =>
    have h1 : col.length + 1 < H := by omega
    exact ⟨h1, .live hc hf (M.stay hg (Or.inl (by omega)) h1 (fun h => by have := h.1; omega)) a1 a2 a3 a4 a5 a6 a7⟩
  | flipd hc M a1 a2 nb =>
    have h1 : col.length + 1 < H := by omega
    exact ⟨h1, .flipd hc (M.stay hg (Or.inl (by omega)) h1 (fun h => by have := h.1; omega)) a1 a2 nb⟩
  | @shut hc col' φ e fr G0 M hx =>
    exfalso
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hl'⟩
    · rcases M.tail with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
    · rw [len_app] at hl; omega
  | mlive hc M hn a1 a2 a3 a4 hb hbo =>
    subst hc
    have hpm := hm hc7
    have hyr := yr_facts hg hH hpm
    have hp := last_par hH hg.R2 M.shape M.tail (Or.inr rfl) M.lo
    have he := hpm.he
    have h1 : col.length + 1 < H := by omega
    refine ⟨h1, .mlive rfl (M.stay hg (Or.inl (by omega)) h1 (fun h => by have := h.1; omega)) ?_ a1 a2 a3 a4 hb hbo⟩
    rw [len_app, len_app]; omega
  | @mflip hc col' e fr G0 M hq hqn hn hpar hold hnew a1 nb =>
    subst hc
    have hpm := hm hc7
    have hyr := yr_facts hg hH hpm
    have hp := last_par hH hg.R2 M.shape M.tail (Or.inr rfl) M.lo
    have he := hpm.he
    have h0 := hY rfl
    have h1 : col.length + 1 < H := by omega
    refine ⟨h1, .mflip rfl M hq (by rw [len_app, len_app]; omega) (by rw [len_app, len_app]; omega)
      (by rw [len_app, len_app]; omega) ?_ ?_ a1 nb⟩
    · intro z hz
      rw [cl_app_lt (by rw [len_app]; omega), cl_app_lt (by omega)]; exact hold z hz
    · intro z h2 h3
      rw [len_app, len_app] at h3
      by_cases e1 : z = col.length + 1
      · rw [cl_app_eq (by rw [len_app]; exact e1)]; simp only [pcode, true_iff]; omega
      · by_cases e2 : z = col.length
        · rw [cl_app_lt (by rw [len_app]; omega), cl_app_eq e2]; simp only [pcode]; omega
        · rw [cl_app_lt (by rw [len_app]; omega), cl_app_lt (by omega)]; exact hnew z h2 (by omega)
  | @marm hc col' e fr G0 M hx hn =>
    exfalso
    subst hx
    have := hY hc
    rw [len_app] at this; omega

end C4W7.Block
