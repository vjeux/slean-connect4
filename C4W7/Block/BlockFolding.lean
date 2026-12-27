import C4W7.Block.MixCol

/-!
# 四行块折叠 (`C4W7.Block.BlockFolding`)

实盘 `7 × H`（块 `R..R+L-1`，`L = 4 + 2k`）上的白斜/横四连，要么四格都被盖住（正下方四格全是黑子，
也成一条线，黑早已四连），要么整条落到模型盘 `7 × T` 上，成为检查器 `can(P, V, C)` 查过的一条线。

* `rowOf d r i`：平线第 `i` 格的行号（`d = 0` 横，`1` 上斜，其余下斜），`r` 是最低一行。
* `CSafe`：一列对折叠定理提供的全部信息。
* `flat_fold`：四列各给 `CSafe`，检查器的两条线检查（`FlatOK`、`UpOK`）通过 ⇒ 白平线正下方全是黑子。
-/

namespace C4W7.Block

open C4W7

/-! ## 平线 -/

def rowOf (d r i : Nat) : Nat := if d = 0 then r else if d = 1 then r + i else r + 3 - i

theorem rowOf_ge {d r i : Nat} (hi : i < 4) : r ≤ rowOf d r i := by
  unfold rowOf; split
  · omega
  · split <;> omega

theorem rowOf_le {d r i : Nat} (hi : i < 4) : rowOf d r i ≤ r + 3 := by
  unfold rowOf; split
  · omega
  · split <;> omega

theorem rowOf_add {d r i : Nat} (a : Nat) (hi : i < 4) : rowOf d (r + a) i = rowOf d r i + a := by
  unfold rowOf; split
  · omega
  · split <;> omega

theorem rowOf_min (d r : Nat) : ∃ i, i < 4 ∧ rowOf d r i = r := by
  unfold rowOf
  by_cases h0 : d = 0
  · exact ⟨0, by omega, by rw [ite_eq_left h0]⟩
  · by_cases h1 : d = 1
    · exact ⟨0, by omega, by rw [ite_eq_right h0, ite_eq_left h1]; rfl⟩
    · exact ⟨3, by omega, by rw [ite_eq_right h0, ite_eq_right h1]; omega⟩

/-! ## 实盘四连的 `Nat` 描述 -/

theorem colN_ge {b : Board} {c : Nat} (hc : 7 ≤ c) : colN b c = [] := by
  unfold colN; rw [dite_eq_right (by omega)]

theorem pcode_some_iff {o : Option Player} {p : Player} : pcode o = pcode (some p) ↔ o = some p := by
  cases o with
  | none => cases p <;> simp [pcode]
  | some q => cases p <;> cases q <;> simp [pcode]

theorem cell_iff {H : Nat} {b : Board} {p : Player} (hv : Valid H b) {c r : Nat} :
    cellAtInt H b (c : Int) (r : Int) = some p ↔ cl (colN b c) r = pcode (some p) := by
  unfold cl
  rw [pcode_some_iff]
  constructor
  · intro h
    obtain ⟨d, h1, _, _, h4⟩ := cellAtInt_some h
    have hd : c = d.val := by omega
    subst hd
    rw [colN_fin]; simpa using h4
  · intro h
    by_cases hc : c < 7
    · have h1 : colN b c = b ⟨c, hc⟩ := by unfold colN; rw [dite_eq_left hc]
      rw [h1] at h
      have hr := stone_bound _ _ _ h
      have h2 := hv ⟨c, hc⟩
      have h3 := cellAtInt_of_fin (H := H) b ⟨c, hc⟩ r (by omega)
      rw [← h]; exact h3
    · rw [colN_ge (by omega)] at h; cases h

theorem flat_mk {H : Nat} {b : Board} {p : Player} (hv : Valid H b) {d c r : Nat}
    (h : ∀ i, i < 4 → cl (colN b (c + i)) (rowOf d r i) = pcode (some p)) : HasFour H b p := by
  have key : ∀ i : Fin 4, cellAtInt H b ((c + i.val : Nat) : Int) ((rowOf d r i.val : Nat) : Int) = some p :=
    fun i => (cell_iff hv).mpr (h i.val i.isLt)
  by_cases h0 : d = 0
  · refine Or.inr (Or.inl ⟨c, r, fun i => ?_⟩)
    have := key i
    have e1 : ((c + i.val : Nat) : Int) = (c : Int) + (i : Int) * 1 := by omega
    have e2 : ((rowOf d r i.val : Nat) : Int) = (r : Int) + (i : Int) * 0 := by
      unfold rowOf; rw [ite_eq_left h0]; omega
    rw [← e1, ← e2]; exact this
  · by_cases h1 : d = 1
    · refine Or.inr (Or.inr (Or.inl ⟨c, r, fun i => ?_⟩))
      have := key i
      have e1 : ((c + i.val : Nat) : Int) = (c : Int) + (i : Int) * 1 := by omega
      have e2 : ((rowOf d r i.val : Nat) : Int) = (r : Int) + (i : Int) * 1 := by
        unfold rowOf; rw [ite_eq_right h0, ite_eq_left h1]; omega
      rw [← e1, ← e2]; exact this
    · refine Or.inr (Or.inr (Or.inr ⟨c, (r + 3 : Nat), fun i => ?_⟩))
      have := key i
      have hi := i.isLt
      have e1 : ((c + i.val : Nat) : Int) = (c : Int) + (i : Int) * 1 := by omega
      have e2 : ((rowOf d r i.val : Nat) : Int) = ((r + 3 : Nat) : Int) + (i : Int) * (-1) := by
        unfold rowOf; rw [ite_eq_right h0, ite_eq_right h1]; omega
      rw [← e1, ← e2]; exact this

theorem hasFour_cases {H : Nat} {b : Board} {p : Player} (hv : Valid H b) (h : HasFour H b p) :
    (∃ c r, c < 7 ∧ ∀ i, i < 4 → cl (colN b c) (r + i) = pcode (some p)) ∨
    (∃ d c r, c < 4 ∧ ∀ i, i < 4 → cl (colN b (c + i)) (rowOf d r i) = pcode (some p)) := by
  have nn : ∀ {x y dx dy : Int}, HasFourDir H b p x y dx dy → ∀ i : Fin 4,
      0 ≤ x + (i : Int) * dx ∧ x + (i : Int) * dx < 7 ∧ 0 ≤ y + (i : Int) * dy := by
    intro x y dx dy h i
    obtain ⟨c, h1, h2, _, _⟩ := cellAtInt_some (h i)
    have := c.isLt
    refine ⟨?_, ?_, h2⟩ <;> omega
  rcases h with ⟨x, y, h⟩ | ⟨x, y, h⟩ | ⟨x, y, h⟩ | ⟨x, y, h⟩
  · have h0 := nn h 0
    simp at h0
    refine Or.inl ⟨x.toNat, y.toNat, by omega, fun i hi => ?_⟩
    rw [← cell_iff hv]
    have := h ⟨i, hi⟩
    have e1 : ((x.toNat : Nat) : Int) = x + ((⟨i, hi⟩ : Fin 4) : Int) * 0 := by simp; omega
    have e2 : ((y.toNat + i : Nat) : Int) = y + ((⟨i, hi⟩ : Fin 4) : Int) * 1 := by simp; omega
    rw [e1, e2]; exact this
  all_goals
    have h0 := nn h 0
    have h3 := nn h 3
    simp at h0 h3
  · refine Or.inr ⟨0, x.toNat, y.toNat, by omega, fun i hi => ?_⟩
    rw [← cell_iff hv]
    have := h ⟨i, hi⟩
    have e1 : ((x.toNat + i : Nat) : Int) = x + ((⟨i, hi⟩ : Fin 4) : Int) * 1 := by simp; omega
    have e2 : ((rowOf 0 y.toNat i : Nat) : Int) = y + ((⟨i, hi⟩ : Fin 4) : Int) * 0 := by
      simp [rowOf]; omega
    rw [e1, e2]; exact this
  · refine Or.inr ⟨1, x.toNat, y.toNat, by omega, fun i hi => ?_⟩
    rw [← cell_iff hv]
    have := h ⟨i, hi⟩
    have e1 : ((x.toNat + i : Nat) : Int) = x + ((⟨i, hi⟩ : Fin 4) : Int) * 1 := by simp; omega
    have e2 : ((rowOf 1 y.toNat i : Nat) : Int) = y + ((⟨i, hi⟩ : Fin 4) : Int) * 1 := by
      simp [rowOf]; omega
    rw [e1, e2]; exact this
  · refine Or.inr ⟨2, x.toNat, y.toNat - 3, by omega, fun i hi => ?_⟩
    rw [← cell_iff hv]
    have := h ⟨i, hi⟩
    have e1 : ((x.toNat + i : Nat) : Int) = x + ((⟨i, hi⟩ : Fin 4) : Int) * 1 := by simp; omega
    have e2 : ((rowOf 2 (y.toNat - 3) i : Nat) : Int) = y + ((⟨i, hi⟩ : Fin 4) : Int) * (-1) := by
      simp [rowOf]; omega
    rw [e1, e2]; exact this

/-! ## 检查器的线检查 -/

/-- `can(P, _, C)` 的平线部分为假：四格全在 `P` 里的平线四格全被盖住。 -/
def FlatOK (T : Nat) (P C : Nat → Nat → Prop) : Prop :=
  ∀ d c r, c < 4 → (∀ i, i < 4 → rowOf d r i < T) → (∀ i, i < 4 → P (c + i) (rowOf d r i)) →
    ∀ i, i < 4 → C (c + i) (rowOf d r i)

/-- 竖线部分为假。 -/
def VertOK (V : Nat → Nat → Prop) : Prop :=
  ∀ c r, c < 7 → V c r → V c (r + 1) → V c (r + 2) → V c (r + 3) → False

/-- 模式二、致胜格在块上第一格时的补充检查：以第 `R` 行为最低行的平线，把 `E` 也算进来。 -/
def UpOK (R : Nat) (P E C : Nat → Nat → Prop) : Prop :=
  ∀ d c, c < 4 → (∀ i, i < 4 → P (c + i) (rowOf d R i) ∨ E (c + i) (rowOf d R i)) →
    ∀ i, i < 4 → C (c + i) (rowOf d R i) ∨ E (c + i) (rowOf d R i)

/-- 一列提供给折叠定理的信息：`w y` 实盘第 `y` 格（可能）是白子，`bl y` 是黑子；`P`、`C`、`E` 是检查器的
    可占格、被盖格、补充格。`X`：模式二且致胜格在块上第一格。 -/
structure CSafe (g : BCfg) (k : Nat) (X : Prop) (P C E w bl : Nat → Prop) : Prop where
  img : ∀ y r, w y → Img g k y r → P r
  lo : ∀ y, w y → y ≤ g.R → C y → 1 ≤ y ∧ bl (y - 1)
  bk : ∀ y, w y → g.R < y → y < g.R + 4 + 2 * k → bl (y - 1) ∨ (X ∧ y = g.R + 3 + 2 * k ∧ ¬ C (g.R + 3))
  hi : ∀ y, w y → g.R + 4 + 2 * k ≤ y → C (y - 2 * k) → bl (y - 1)
  topK : ∀ y, w y → g.known = true → y < g.T + 2 * k
  topU : ∀ y, w y → g.known = false → g.CAP + 2 * k < y → bl (y - 1)
  ex : X → 1 ≤ k → w (g.R + 2 * k) → P g.R ∨ E g.R
  exR : ∀ r, E r → r = g.R

/-- **块折叠主引理**：白平线正下方四格全是黑子。 -/
theorem flat_fold {g : BCfg} {k : Nat} {X : Prop} {P C E w bl : Nat → Nat → Prop} (hg : g.Ok)
    (hnb : g.CAP + 2 ≤ g.R → k = 0)
    (hS : ∀ c, c < 7 → CSafe g k X (P c) (C c) (E c) (w c) (bl c))
    (hF : FlatOK g.T P C) (hU : X → UpOK g.R P E C)
    {d c r : Nat} (hc : c < 4) (hw : ∀ i, i < 4 → w (c + i) (rowOf d r i)) :
    1 ≤ r ∧ ∀ i, i < 4 → bl (c + i) (rowOf d (r - 1) i) := by
  have hm := ok_num hg
  have R2 := hg.Rpos
  obtain ⟨i0, hi0, hr0⟩ := rowOf_min d r
  -- 只要每格正下方都是黑子就够
  suffices hb : 1 ≤ r ∧ ∀ i, i < 4 → bl (c + i) (rowOf d r i - 1) by
    refine ⟨hb.1, fun i hi => ?_⟩
    have h1 := hb.2 i hi
    have h2 := rowOf_add (d := d) (r := r - 1) 1 hi
    have h3 : r - 1 + 1 = r := by have := hb.1; omega
    rw [h3] at h2
    have h4 : rowOf d (r - 1) i = rowOf d r i - 1 := by omega
    rw [h4]; exact h1
  by_cases hU1 : g.known = false ∧ g.CAP + 2 * k < r
  · refine ⟨by omega, fun i hi => (hS (c + i) (by omega)).topU _ (hw i hi) hU1.1 ?_⟩
    have := rowOf_ge (d := d) (r := r) hi; omega
  · by_cases ha : r ≤ g.R
    · have hT : ∀ i, i < 4 → rowOf d r i < g.T := by
        intro i hi; have := rowOf_le (d := d) (r := r) hi
        rcases hm with h | ⟨h1, h2, h3, h4⟩
        · omega
        · have : ¬ g.CAP + 2 * k < r := fun h => hU1 ⟨h1, h⟩
          rcases h4 with h4 | h4
          · omega
          · have := hnb h4; omega
      have hC := hF d c r hc hT (fun i hi => (hS (c + i) (by omega)).img _ _ (hw i hi)
        ⟨hT i hi, Or.inl ⟨by have := rowOf_le (d := d) (r := r) hi; omega, rfl⟩⟩)
      have hlo := (hS (c + i0) (by omega)).lo _ (hw i0 hi0) (by omega) (hC i0 hi0)
      refine ⟨by omega, fun i hi => ?_⟩
      have h1 := rowOf_ge (d := d) (r := r) hi
      have h2 := rowOf_le (d := d) (r := r) hi
      by_cases h3 : rowOf d r i ≤ g.R
      · exact ((hS (c + i) (by omega)).lo _ (hw i hi) h3 (hC i hi)).2
      · rcases (hS (c + i) (by omega)).bk _ (hw i hi) (by omega) (by omega) with h4 | ⟨_, h5, h6⟩
        · exact h4
        · refine absurd (hC i hi) ?_
          have : rowOf d r i = g.R + 3 := by omega
          rw [this]; exact h6
    · by_cases hb : r ≤ g.R + 2 * k
      · refine ⟨by omega, ?_⟩
        refine Classical.byContradiction fun hno => ?_
        have : ∃ i, i < 4 ∧ ¬ bl (c + i) (rowOf d r i - 1) := by
          refine Classical.byContradiction fun h => hno fun i hi => ?_
          exact Classical.byContradiction fun h2 => h ⟨i, hi, h2⟩
        obtain ⟨j, hj, hnj⟩ := this
        have h1 := rowOf_ge (d := d) (r := r) hj
        have h2 := rowOf_le (d := d) (r := r) hj
        rcases (hS (c + j) (by omega)).bk _ (hw j hj) (by omega) (by omega) with h4 | ⟨hX, h5, h6⟩
        · exact hnj h4
        · have hr : r = g.R + 2 * k := by omega
          have hrow : ∀ i, i < 4 → rowOf d r i = rowOf d g.R i + 2 * k := by
            intro i hi; rw [hr]; exact rowOf_add _ hi
          have hPE : ∀ i, i < 4 → P (c + i) (rowOf d g.R i) ∨ E (c + i) (rowOf d g.R i) := by
            intro i hi
            have q1 := rowOf_ge (d := d) (r := g.R) hi
            have q2 := rowOf_le (d := d) (r := g.R) hi
            have q3 := hrow i hi
            have q4 := hw i hi
            by_cases h7 : rowOf d g.R i = g.R
            · rw [h7]; rw [q3, h7] at q4
              exact (hS (c + i) (by omega)).ex hX (by omega) q4
            · refine Or.inl ((hS (c + i) (by omega)).img _ _ q4 ⟨?_, Or.inr ⟨by omega, by omega⟩⟩)
              have : g.R + 3 < g.T := by
                rcases hm with h | ⟨h1, h2, h3, h4 | h4⟩
                · omega
                · omega
                · have := hnb h4; omega
              omega
          have := hU hX d c hc hPE j hj
          have q3 := hrow j hj
          have e : rowOf d g.R j = g.R + 3 := by omega
          rw [e] at this
          rcases this with h | h
          · exact h6 h
          · have := (hS (c + j) (by omega)).exR _ h; omega
      · have hrow : ∀ i, i < 4 → rowOf d r i = rowOf d (r - 2 * k) i + 2 * k := by
          intro i hi
          have := rowOf_add (d := d) (r := r - 2 * k) (2 * k) hi
          have e : r - 2 * k + 2 * k = r := by omega
          rw [e] at this; exact this
        have hT : ∀ i, i < 4 → rowOf d (r - 2 * k) i < g.T := by
          intro i hi
          have q := hrow i hi
          have q2 := rowOf_le (d := d) (r := r) hi
          rcases hm with ⟨h, _⟩ | ⟨h1, h2, h3, _⟩
          · have := (hS (c + i) (by omega)).topK _ (hw i hi) h; omega
          · have : ¬ g.CAP + 2 * k < r := fun h => hU1 ⟨h1, h⟩
            omega
        have hC := hF d c (r - 2 * k) hc hT (fun i hi => (hS (c + i) (by omega)).img _ _ (hw i hi)
          ⟨hT i hi, Or.inr ⟨by have := rowOf_ge (d := d) (r := r) hi; omega, by have := hrow i hi; omega⟩⟩)
        refine ⟨by omega, fun i hi => ?_⟩
        have q := hrow i hi
        have q1 := rowOf_ge (d := d) (r := r) hi
        have hCi := hC i hi
        have e : rowOf d (r - 2 * k) i = rowOf d r i - 2 * k := by omega
        rw [e] at hCi
        by_cases h3 : g.R + 4 + 2 * k ≤ rowOf d r i
        · exact (hS (c + i) (by omega)).hi _ (hw i hi) h3 hCi
        · rcases (hS (c + i) (by omega)).bk _ (hw i hi) (by omega) (by omega) with h4 | ⟨_, h5, h6⟩
          · exact h4
          · refine absurd hCi ?_
            have : rowOf d r i - 2 * k = g.R + 3 := by omega
            rw [this]; exact h6

end C4W7.Block
