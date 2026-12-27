import C4W7.Block.Lines

/-!
# 白子落下后不成四；黑立即胜 (`C4W7.Block.Safe`)
-/

namespace C4W7.Block

open C4W7

/-- 不停在块里的列：模型高度 `h` 对应的实盘高度。 -/
def rh (g : BCfg) (k h : Nat) : Nat := if h ≤ g.R then h else h + 2 * k

theorem colN_play_ne {b : Board} {c0 : Fin 7} {p : Player} {c : Nat} (h : c ≠ c0.val) :
    colN (play b c0 p) c = colN b c := by
  unfold colN
  by_cases hc : c < 7
  · rw [dite_eq_left hc, dite_eq_left hc, play_ne]
    intro he; exact h (congrArg Fin.val he)
  · rw [dite_eq_right hc, dite_eq_right hc]

theorem colN_play_eq {b : Board} {c0 : Fin 7} {p : Player} :
    colN (play b c0 p) c0.val = colN b c0.val ++ [p] := by
  rw [colN_fin, colN_fin, play_eq]

theorem white_play {b : Board} {c0 : Fin 7} {c y : Nat}
    (h : cl (colN (play b c0 .white) c) y = 1) : WhN (c = c0.val) (colN b c) y := by
  by_cases hc : c = c0.val
  · subst hc
    rw [colN_play_eq, cl_append_white] at h
    by_cases hy : y = (colN b c0.val).length
    · exact Or.inr ⟨rfl, hy⟩
    · rw [ite_eq_right hy] at h; exact Or.inl h
  · rw [colN_play_ne hc] at h; exact Or.inl h

theorem extB_play {b : Board} {c0 : Fin 7} {p : Player} : ExtB b (play b c0 p) := by
  intro c r h
  by_cases hc : c = c0.val
  · subst hc
    rw [colN_play_eq, cl_append, ite_eq_right]; · exact h
    intro he; have := cl_cases (colN b c0.val) r; omega
  · rw [colN_play_ne hc]; exact h

theorem ExtB.trans {a b c : Board} (h1 : ExtB a b) (h2 : ExtB b c) : ExtB a c :=
  fun x r h => h2 x r (h1 x r h)

/-- 检查器的 `W ∪ X ∪ own`。`fin`：整盘已转入“只应不攻”。 -/
def WPs (g : BCfg) (s : ASt) (pa pl : Nat → Nat) (fin : Prop) (c r : Nat) : Prop :=
  WX (s.B c) (s.h c) r ∨
  ((fin ∨ Ans g (s.h c) (s.f c)) ∧ OwnC g (s.h c) (s.f c) (s.m c) (pa c) (pl c) fin r)

/-- 检查器的竖线集合 `W ∪ (own ∩ nextCell)`。 -/
def WVs (g : BCfg) (s : ASt) (pa pl : Nat → Nat) (fin : Prop) (c r : Nat) : Prop :=
  WW g (s.B c) (s.h c) (s.m c) r ∨
  ((fin ∨ Ans g (s.h c) (s.f c)) ∧ r = s.h c ∧ ¬ (s.m c ≠ 0 ∧ s.h c < g.R + 4) ∧
    OwnC g (s.h c) (s.f c) (s.m c) (pa c) (pl c) fin r)

def Cov (g : BCfg) (s : ASt) (c r : Nat) : Prop := CovC g (s.B c) (s.h c) (s.m c) r

/-- 一列（含可能刚下的一子）向折叠定理提供的信息。 -/
theorem csafe_col {g : BCfg} {k H : Nat} {Bc : Nat → Nat} {h f m : Nat} {col : List Player}
    {e fr G0 pa pl : Nat} {fin p X : Prop} {P E : Nat → Prop} (hg : g.Ok) (hH : HOk g k H)
    (M : ColM g k H Bc h f m col e fr G0) (hP : PoiL g k pa pl h f m col.length)
    (hp : p → col.length < H)
    (hPo : ∀ r, WX Bc h r ∨ (Ans g h f ∧ OwnC g h f m pa pl fin r) → P r)
    (hPn : p → ∀ r, Img g k col.length r → P r)
    (hX : X → 1 ≤ k → WhN p col (g.R + 2 * k) → P g.R ∨ E g.R) (hE : ∀ r, E r → r = g.R) :
    CSafe g k X P (CovC g Bc h m) E (WhN p col) (fun y => cl col y = 2) where
  img y r hw hr := by
    rcases hw with hw | ⟨h1, rfl⟩
    · exact hPo r (white_old hg hH M hP fin hw hr)
    · exact hPn h1 r hr
  lo y hw h1 hC := cov_lo hg M hp hw h1 hC
  bk y hw h1 h2 := Or.inl (cov_blk hg M hp hw h1 h2)
  hi y hw h1 hC := cov_hi hg M hp hw h1 hC
  topK y hw hk := in_top hH hk M.hi hp hw
  topU y hw hk h1 := cov_top hg hH hk M hp hw h1
  ex := hX
  exR := hE

/-- **白子落下后不成四**（标准情形：每一列都匹配抽象态）。 -/
theorem white_safe {g : BCfg} {k H : Nat} {s : ASt} {b : Board} {e fr G0 pa pl : Nat → Nat} {fin : Prop}
    (hg : g.Ok) (hH : HOk g k H) (D : MData g k H s b e fr G0)
    (hnb : ¬ HasFour H b .black) (hnw : ¬ HasFour H b .white)
    (hP : ∀ c, c < 7 → PoiL g k (pa c) (pl c) (s.h c) (s.f c) (s.m c) (colN b c).length)
    {c0 : Fin 7} (hl : Legal H b c0) {P V : Nat → Nat → Prop}
    (hPs : ∀ c r, c < 7 → WPs g s pa pl fin c r → P c r)
    (hPn : ∀ r, Img g k (colN b c0.val).length r → P c0.val r)
    (hVs : ∀ c r, c < 7 → WW g (s.B c) (s.h c) (s.m c) r → V c r)
    (hVn : (colN b c0.val).length = G0 c0.val → ¬ (s.m c0.val ≠ 0 ∧ s.h c0.val < g.R + 4) →
      V c0.val (s.h c0.val))
    (hF : FlatOK g.T P (Cov g s)) (hV : VertOK V) : ¬ HasFour H (play b c0 .white) .white := by
  have hl' : (colN b c0.val).length < H := by rw [colN_fin]; exact hl
  have hv' : Valid H (play b c0 .white) := valid_play D.valid hl
  have old4 : ∀ c r, c < 7 → (∀ i, i < 4 → cl (colN b c) (r + i) = 1) → False := fun c r hc h =>
    hnw (Four.real (A := fun c r => cl (colN b c) r = 1) D.valid 0 (fun _ _ _ h => h) (Or.inl ⟨c, r, hc, h⟩))
  intro hw
  rcases hasFour_cases hv' hw with ⟨c, r, hc, h1⟩ | ⟨d, c, r, hc, h1⟩
  · have h2 : ∀ i, i < 4 → WhN (c = c0.val) (colN b c) (r + i) := fun i hi => white_play (h1 i hi)
    have hle := whN_le (h2 3 (by omega))
    have h3 : ∀ i, i < 3 → cl (colN b c) (r + i) = 1 := by
      intro i hi
      rcases h2 i (by omega) with h | ⟨_, h⟩
      · exact h
      · omega
    rcases h2 3 (by omega) with h4 | ⟨rfl, h4⟩
    · refine old4 c r hc fun i hi => ?_
      by_cases hi3 : i < 3
      · exact h3 i hi3
      · have : i = 3 := by omega
        subst this; exact h4
    · have e1 : (colN b c0.val).length - 1 = r + 2 := by omega
      have e2 : (colN b c0.val).length - 2 = r + 1 := by omega
      have e3 : (colN b c0.val).length - 3 = r + 0 := by omega
      obtain ⟨v1, v2, v3, v4, v5, v6⟩ := vert_new hg (D.col _ hc) hl' (by omega)
        (by rw [e1]; exact h3 2 (by omega)) (by rw [e2]; exact h3 1 (by omega))
        (by rw [e3]; exact h3 0 (by omega))
      have w1 := hVs _ _ hc v3
      have w2 := hVs _ _ hc v4
      have w3 := hVs _ _ hc v5
      have w0 := hVn v1 v6
      refine hV c0.val (s.h c0.val - 3) hc w3 ?_ ?_ ?_
      · have : s.h c0.val - 3 + 1 = s.h c0.val - 2 := by omega
        rw [this]; exact w2
      · have : s.h c0.val - 3 + 2 = s.h c0.val - 1 := by omega
        rw [this]; exact w1
      · have : s.h c0.val - 3 + 3 = s.h c0.val := by omega
        rw [this]; exact w0
  · have h2 := flat_fold (k := k) (X := False) (P := P) (C := Cov g s) (E := fun _ _ => False)
      (w := fun c y => WhN (c = c0.val) (colN b c) y) (bl := fun c y => cl (colN b c) y = 2)
      hg hH.nb (fun c hc => csafe_col (fin := fin) hg hH (D.col c hc) (hP c hc) (fun h => by subst h; exact hl')
        (fun r h => hPs c r hc (by
          rcases h with h | ⟨h, h'⟩
          · exact Or.inl h
          · exact Or.inr ⟨Or.inr h, h'⟩))
        (fun h r hr => by subst h; exact hPn r hr) (fun h => h.elim) (fun _ h => h.elim))
      hF (fun h => h.elim) hc (fun i hi => white_play (h1 i hi))
    exact hnb (flat_mk D.valid (p := .black) h2.2)

/-! ## 黑立即胜 -/

/-- 检查器的 `now`：行号在实盘上已知的致胜格。 -/
def NowW (g : BCfg) (s : ASt) (c r : Nat) : Prop :=
  (r ≤ g.R ∧ LowW g s c r) ∨ (g.R + 4 ≤ r ∧ UpW g s c r) ∨ BadB g s

theorem valid_len {H : Nat} {b : Board} (hv : Valid H b) (c : Nat) : (colN b c).length ≤ H := by
  by_cases hc : c < 7
  · have := hv ⟨c, hc⟩; unfold colN; rw [dite_eq_left hc]; exact this
  · rw [colN_ge (by omega)]; exact Nat.zero_le _

/-- 黑把子下在致胜格上就成四。 -/
theorem now_win {g : BCfg} {k H : Nat} {s : ASt} {b : Board} {e fr G0 : Nat → Nat}
    (D : MData g k H s b e fr G0) {c0 : Fin 7} (hl : Legal H b c0)
    (hn : (colN b c0.val).length = rh g k (s.h c0.val)) (hw : NowW g s c0.val (s.h c0.val)) :
    HasFour H (play b c0 .black) .black := by
  have hv' : Valid H (play b c0 .black) := valid_play D.valid hl
  have hself : ∀ y, y = (colN b c0.val).length → cl (colN (play b c0 .black) c0.val) y = 2 := by
    intro y hy; rw [colN_play_eq, cl_append_black, ite_eq_left hy]
  rcases hw with ⟨h1, h⟩ | ⟨h1, h⟩ | h
  · refine lw_real D h _ hv' extB_play (hself _ ?_)
    rw [hn]; unfold rh; rw [ite_eq_left h1]
  · refine h.real hv' (2 * k) fun c r hc hb => ?_
    rcases hb with hb | ⟨rfl, rfl⟩
    · exact extB_play _ _ (bu_real (D.col c hc) hb)
    · refine hself _ ?_
      rw [hn]; unfold rh; rw [ite_eq_right (by omega)]
  · exact (four_of_real D.valid (badB_real D h)).real hv' 0 fun c r _ hb => extB_play _ _ hb

end C4W7.Block
