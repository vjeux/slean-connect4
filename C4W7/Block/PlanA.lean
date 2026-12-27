import C4W7.Block.Leaf

/-!
# 计划（一）：补充线、白子安全的一般形式、模式二的那一列 (`C4W7.Block.PlanA`)
-/

namespace C4W7.Block

open C4W7

/-- 白子落下后不成四：每一列只要提供 `CSafe`。 -/
theorem white_safe' {g : BCfg} {k H : Nat} {b : Board} {X : Prop} {P C E : Nat → Nat → Prop} (hg : g.Ok)
    (hnk : g.CAP + 2 ≤ g.R → k = 0) (hv : Valid H b)
    (hnb : ¬ HasFour H b .black) (hnw : ¬ HasFour H b .white) {c0 : Fin 7} (hl : Legal H b c0)
    (hS : ∀ c, c < 7 → CSafe g k X (P c) (C c) (E c) (WhN (c = c0.val) (colN b c)) (fun y => cl (colN b c) y = 2))
    (hF : FlatOK g.T P C) (hU : X → UpOK g.R P E C)
    (hvt : 3 ≤ (colN b c0.val).length → cl (colN b c0.val) ((colN b c0.val).length - 1) = 1 →
      cl (colN b c0.val) ((colN b c0.val).length - 2) = 1 → cl (colN b c0.val) ((colN b c0.val).length - 3) = 1 → False) :
    ¬ HasFour H (play b c0 .white) .white := by
  have hv' : Valid H (play b c0 .white) := valid_play hv hl
  have old4 : ∀ c r, c < 7 → (∀ i, i < 4 → cl (colN b c) (r + i) = 1) → False := fun c r hc h =>
    hnw (Four.real (A := fun c r => cl (colN b c) r = 1) hv 0 (fun _ _ _ h => h) (Or.inl ⟨c, r, hc, h⟩))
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
      exact hvt (by omega) (by rw [e1]; exact h3 2 (by omega)) (by rw [e2]; exact h3 1 (by omega))
        (by rw [e3]; exact h3 0 (by omega))
  · have h2 := flat_fold (k := k) (X := X) (P := P) (C := C) (E := E)
      (w := fun c y => WhN (c = c0.val) (colN b c) y) (bl := fun c y => cl (colN b c) y = 2)
      hg hnk hS hF hU hc (fun i hi => white_play (h1 i hi))
    exact hnb (flat_mk hv (p := .black) h2.2)

/-- `CSafe` 对集合单调。 -/
theorem CSafe.mono {g : BCfg} {k : Nat} {X : Prop} {P C E w bl P' C' E' w' bl' : Nat → Prop}
    (h : CSafe g k X P C E w bl) (hP : ∀ r, P r → P' r) (hC : ∀ r, C' r → C r) (hE : ∀ r, E r → E' r)
    (hE' : ∀ r, E' r → r = g.R) (hw : ∀ y, w' y → w y) (hb : ∀ y, bl y → bl' y) : CSafe g k X P' C' E' w' bl' where
  img y r a b := hP r (h.img y r (hw y a) b)
  lo y a b c := by have := h.lo y (hw y a) b (hC y c); exact ⟨this.1, hb _ this.2⟩
  bk y a b c := by
    rcases h.bk y (hw y a) b c with d | ⟨d1, d2, d3⟩
    · exact Or.inl (hb _ d)
    · exact Or.inr ⟨d1, d2, fun e => d3 (hC _ e)⟩
  hi y a b c := hb _ (h.hi y (hw y a) b (hC _ c))
  topK y a b := h.topK y (hw y a) b
  topU y a b c := hb _ (h.topU y (hw y a) b c)
  ex a b c := by
    rcases h.ex a b (hw _ c) with d | d
    · exact Or.inl (hP _ d)
    · exact Or.inr (hE _ d)
  exR := hE'

/-- `twoBlack` 列（check8）。 -/
def TbC (g : BCfg) (Bc : Nat → Nat) : Prop := g.free = true ∧ Bc g.R = 1 ∧ Bc (g.R + 1) = 1

/-- **补充线的最低格**：实盘第 `R + 2k` 行的白子，要么模型第 `R` 行已在 `P` 里，要么该列是补充格的来源。 -/
theorem ex_col {g : BCfg} {k H : Nat} {Bc : Nat → Nat} {h f m : Nat} {col : List Player} {e fr G0 pa pl : Nat} {p : Prop}
    (hg : g.Ok) (hH : HOk g k H) (M : ColM g k H Bc h f m col e fr G0) (hP : PoiL g k pa pl h f m col.length)
    (hk : 1 ≤ k) (hp : p → col.length < H) (hw : WhN p col (g.R + 2 * k)) :
    (WX Bc h g.R ∨ OwnC g h f m pa pl True g.R) ∨ (f = 2 ∧ h = g.R + 1 ∧ Bc g.R = 1) ∨ TbC g Bc := by
  have hbd := h_bd hg hH M
  have hnk := hH.nb
  have hmode : g.R + 6 ≤ g.CAP ∧ g.CAP ≤ g.T := by
    rcases hbd with a | a <;> omega
  have hle := whN_le hw
  have hs := shape_num M.shape
  have R2 := hg.R2
  have hTW : G0 ≤ g.R + 2 * k → TailW g H h f G0 col.length (g.R + 2 * k) := by
    intro hG
    rcases hw with hw | ⟨hp', hn⟩
    · rcases locate_white M hw with a | a | a | a
      · omega
      · omega
      · omega
      · exact a.2
    · rw [hn]; exact tailW_new M (hp hp')
  have hXR : m ≠ 0 → g.R < h → WX Bc h g.R := by
    intro hm hh; exact ⟨hh, by have := M.mx hm 0 (by omega); simpa using this⟩
  rcases hs with ⟨a, b, c⟩ | ⟨a, b, c, d, i, j, l⟩ | ⟨a, b, c, d, i, j, l, o⟩ | ⟨a, b⟩
  · -- 块口以下
    left; right
    refine ⟨by omega, by omega, ?_⟩
    rcases hTW (by omega) with ⟨t1, t2⟩ | ⟨t1, _⟩ | ⟨t1, t2, t3, _⟩
    · refine Or.inr (Or.inr ⟨t1, Or.inl ⟨by omega, Or.inl ?_, by omega⟩⟩)
      have q1 := hP.any; have q2 := hP.low; have q3 := hP.gt; have q4 := hP.gtl
      refine Nat.lt_min.mpr ⟨?_, by omega⟩
      have hR18 := hg.R18
      unfold lowV anyV
      by_cases h0 : pa = 0
      · rw [ite_eq_left h0, ite_eq_left (by omega)]; omega
      · have q1 := q1 h0; have q3 := q3 h0
        rw [ite_eq_right h0]
        by_cases h1 : g.R + 4 ≤ pa
        · rw [ite_eq_left h1]; omega
        · rw [ite_eq_right h1]
          by_cases h2 : pl = 0
          · rw [ite_eq_left h2]; omega
          · rw [ite_eq_right h2]
            have q2 := q2 h2 (by omega); omega
    · exact Or.inr (Or.inl ⟨t1, fun _ => by omega⟩)
    · omega
  · by_cases hm : m = 0
    · have hB : Bc g.R = 1 := by
        have := M.shape
        unfold Shape at this
        rcases this with a' | ⟨_, _, a' | a'⟩ | a' | a'
        · omega
        · exact a'.2.2.2
        · omega
        · omega
        · omega
      rcases hTW (by omega) with ⟨t1, t2⟩ | ⟨t1, _⟩ | ⟨t1, t2, t3, _⟩
      · omega
      · exact Or.inr (Or.inl ⟨t1, a, hB⟩)
      · omega
    · exact Or.inl (Or.inl (hXR hm (by omega)))
  · by_cases hm : m = 0
    · right; right
      have hB : Bc g.R = 1 ∧ Bc (g.R + 1) = 1 := by
        have := M.shape
        unfold Shape at this
        rcases this with a' | a' | ⟨_, _, a' | a'⟩ | a'
        · omega
        · omega
        · exact ⟨a'.2.2.2.1, a'.2.2.2.2⟩
        · omega
        · omega
      refine ⟨?_, hB⟩
      by_cases hfr : g.free = true
      · exact hfr
      · exact absurd a (M.nf (by simpa using hfr)).1
    · exact Or.inl (Or.inl (hXR hm (by omega)))
  · by_cases hm : m = 0
    · have hw1 : cl col (g.R + 2 * k) = 1 := by
        rcases hw with h | ⟨_, h⟩
        · exact h
        · have := M.lo; omega
      have hb := M.blk (by omega) (g.R + 2 * k) (by omega) (by omega) (by omega)
      have hnb : ¬ blkB e fr (g.R + 2 * k - g.R) := fun h => by rw [← hb] at h; omega
      have hsh := M.shape
      unfold Shape at hsh
      rcases hsh with a' | a' | a' | ⟨_, _, ⟨_, a1, a2⟩ | a'⟩
      · omega
      · omega
      · omega
      · have b0 := a2 0 (by omega)
        have b1 := a2 1 (by omega)
        simp only [Nat.add_zero] at b0
        rcases a1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
        · left; left
          refine ⟨by omega, fun h => ?_⟩
          have := b0.mp h; unfold blkB at this; omega
        · exfalso; apply hnb; unfold blkB; omega
        · right; right
          refine ⟨?_, b0.mpr (by unfold blkB; omega), b1.mpr (by unfold blkB; omega)⟩
          by_cases hfr : g.free = true
          · exact hfr
          · have := (M.nf (by simpa using hfr)).2 (by omega); omega
      · unfold MixPar at a'; omega
    · exact Or.inl (Or.inl (hXR hm (by omega)))

end C4W7.Block
