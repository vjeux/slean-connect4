import C4W7.Block.Safe

/-!
# 逐列转移 (`C4W7.Block.Trans`)

实盘一列落子之后仍然匹配更新过的抽象列。每条引理对应检查器里的一种更新：
`drop`（开放列落子）、`stay`（白落黑应，状态不变）、`leave`（白走出块）、`close`（白用掉奇列最后一格）、
`flip`（黑翻列）、`seal`（封列）、`late`（黑晚进块）、`free`（黑在块内自由着）。
-/

namespace C4W7.Block

open C4W7

theorem cl_app_lt {col : List Player} {p : Player} {y : Nat} (h : y < col.length) :
    cl (col ++ [p]) y = cl col y := by
  rw [cl_append, ite_eq_right (by omega)]

theorem cl_app_eq {col : List Player} {p : Player} {y : Nat} (h : y = col.length) :
    cl (col ++ [p]) y = pcode (some p) := by
  rw [cl_append, ite_eq_left h]

theorem len_app {col : List Player} {p : Player} : (col ++ [p]).length = col.length + 1 := by simp

variable {g : BCfg} {k H : Nat} {Bc Bc' : Nat → Nat} {h f m : Nat} {col : List Player} {e fr G0 : Nat}

/-- 开放且不停在块里（或刚到）的列：实盘高度就是 `rh`。 -/
theorem open_len (M : ColM g k H Bc h f m col e fr G0) (hf : f = 0) (hb : ¬ InB g.R h) (hC : h < g.CAP) :
    col.length = G0 ∧ G0 = rh g k h ∧ (h < g.R ∨ g.R + 5 ≤ h) := by
  have hs := shape_num M.shape
  rcases tail_flag M.tail with a | a | a | a | a | a
  · exact absurd a.2.1 hb
  · unfold InB at hb; unfold rh
    refine ⟨a.2.2.2, ?_, ?_⟩
    · split <;> omega
    · omega
  all_goals omega

theorem rh_shape (hs : Shape g.R k Bc h m e fr G0) (h1 : h ≤ g.R ∨ g.R + 5 ≤ h) : G0 = rh g k h := by
  have := shape_num hs
  unfold rh; split <;> omega

/-- **开放列落一子**（白：`h ≠ R`；黑：任意，含刚到块口）。 -/
theorem ColM.drop (hg : g.Ok) (M : ColM g k H Bc h 0 m col e fr G0) {q : Player}
    (hn : col.length = G0) (h1 : h ≤ g.R ∨ g.R + 5 ≤ h) (hR : h = g.R → q = .black)
    (hC : if g.known then h < g.T else h < g.CAP ∨ (h = g.CAP ∧ q = .black)) (hl : col.length < H)
    (hB : ∀ r, r ≠ h → (Bc' r = 1 ↔ Bc r = 1)) (hBh : Bc' h = 1 ↔ q = .black) :
    ∃ e' fr' G0', ColM g k H Bc' (h + 1) 0 m (col ++ [q]) e' fr' G0' ∧ (col ++ [q]).length = G0' := by
  have hs := shape_num M.shape
  have hm := ok_num hg
  have hocc := M.occ h (Nat.le_refl h)
  have hq : pcode (some q) = 2 ↔ q = .black := by cases q <;> simp [pcode]
  have hL : (col ++ [q]).length = col.length + 1 := len_app
  have hT0 := M.hT
  by_cases hh : h ≤ g.R
  · have hm0 : m = 0 := by omega
    have hG : G0 = h := by omega
    refine ⟨0, 5 + 2 * k, h + 1, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
    · unfold Shape
      by_cases h2 : h = g.R
      · refine Or.inr (Or.inl ⟨by omega, by omega, Or.inl ⟨hm0, rfl, rfl, ?_⟩⟩)
        rw [← h2]; exact hBh.mpr (hR h2)
      · exact Or.inl ⟨by omega, hm0, rfl⟩
    · intro r hr h9; exact M.occ r (by omega) ((hB r (by omega)).mp h9)
    · intro h; exact absurd hm0 h
    · rcases hm with ⟨a, _⟩ | ⟨a, b, c, d⟩
      · rw [a] at hC ⊢; simp only [ite_true] at hC ⊢; omega
      · rw [a] at hC ⊢; simp only [Bool.false_eq_true, ite_false] at hC ⊢
        refine ⟨by omega, fun h3 => ?_⟩
        have : h = g.CAP := by omega
        rw [← this]; exact hBh.mpr (by rcases hC with h4 | h4; omega; exact h4.2)
    · intro h2; omega
    · omega
    · omega
    · intro y hy hyR
      by_cases h2 : y = h
      · rw [cl_app_eq (by omega), hq, h2]; exact hBh.symm
      · rw [cl_app_lt (by omega), hB y h2]; exact M.base y (by omega) hyR
    · intro h2 y h3 h4 h5
      have h6 : h = g.R ∧ y = g.R := by omega
      rw [cl_app_eq (by omega), hq]
      constructor
      · intro _; unfold blkB; omega
      · intro _; exact hR h6.1
    · intro h2; omega
    · refine Or.inl ⟨Or.inl rfl, by omega, fun y h2 h3 => by omega, fun _ => ⟨fun _ => ?_, fun _ _ => by omega⟩⟩
      split <;> omega
    · intro _; exact ⟨by omega, fun _ => rfl⟩
  · have h5 : g.R + 5 ≤ h := by omega
    have hG : G0 = h + 2 * k := by omega
    refine ⟨e, fr, G0 + 1, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
    · have hs' := M.shape
      unfold Shape at hs' ⊢
      refine Or.inr (Or.inr (Or.inr ⟨by omega, by omega, ?_⟩))
      rcases hs' with a | a | a | ⟨_, _, a⟩
      · omega
      · omega
      · omega
      · rcases a with ⟨a1, a2, a3⟩ | a
        · refine Or.inl ⟨a1, a2, fun j hj => ?_⟩
          rw [hB _ (by omega)]; exact a3 j hj
        · exact Or.inr a
    · intro r hr h9; exact M.occ r (by omega) ((hB r (by omega)).mp h9)
    · intro h2 j hj h9; exact M.mx h2 j hj ((hB _ (by omega)).mp h9)
    · rcases hm with ⟨a, _⟩ | ⟨a, b, c, d⟩
      · rw [a] at hC ⊢; simp only [ite_true] at hC ⊢; omega
      · rw [a] at hC ⊢; simp only [Bool.false_eq_true, ite_false] at hC ⊢
        refine ⟨by omega, fun h3 => ?_⟩
        have : h = g.CAP := by omega
        rw [← this]; exact hBh.mpr (by rcases hC with h4 | h4; omega; exact h4.2)
    · intro h2 _ h4; rw [hB _ (by omega)]; exact M.up1 h2 h5 h4
    · omega
    · omega
    · intro y hy hyR; rw [cl_app_lt (by omega), hB y (by omega)]; exact M.base y (by omega) hyR
    · intro h2 y h3 h4 h6; rw [cl_app_lt (by omega)]; exact M.blk (by omega) y h3 (by omega) h6
    · intro _ y h3 h4
      by_cases h6 : y = col.length
      · have h7 : y - 2 * k = h := by omega
        rw [cl_app_eq h6, hq, h7]; exact hBh.symm
      · rw [cl_app_lt (by omega), hB _ (by omega)]; exact M.up h5 y h3 (by omega)
    · refine Or.inl ⟨Or.inl rfl, by omega, fun y h2 h3 => by omega, fun _ => ⟨fun h2 => ?_, fun _ _ => by omega⟩⟩
      unfold InB at h2; omega
    · intro h2; exact ⟨by omega, fun _ => (M.nf h2).2 (by omega)⟩

/-- **状态不变**：白落在只应列，黑应在正上方。 -/
theorem ColM.stay (hg : g.Ok) (M : ColM g k H Bc h f m col e fr G0)
    (hA : Ans g h f) (hl : col.length + 1 < H) (hb : InBlk g.R h f → col.length < g.R + 4 + 2 * k) :
    ColM g k H Bc h f m ((col ++ [Player.white]) ++ [Player.black]) e fr G0 := by
  have hs := shape_num M.shape
  have hp := G0_par hg.R2 M.shape
  have R2 := hg.R2
  have hlo := M.lo
  have hL : ((col ++ [Player.white]) ++ [Player.black]).length = col.length + 2 := by simp
  have hlt : ∀ y, y < col.length → cl ((col ++ [Player.white]) ++ [Player.black]) y = cl col y := by
    intro y hy; rw [cl_app_lt (by rw [len_app]; omega), cl_app_lt hy]
  have hw : ∀ y, y = col.length → cl ((col ++ [Player.white]) ++ [Player.black]) y = 1 := by
    intro y hy; rw [cl_app_lt (by rw [len_app]; omega), cl_app_eq hy]; rfl
  have hbk : ∀ y, y = col.length + 1 → cl ((col ++ [Player.white]) ++ [Player.black]) y = 2 := by
    intro y hy; rw [cl_app_eq (by rw [len_app]; exact hy)]; rfl
  refine ⟨M.shape, M.occ, M.mx, M.hT, M.up1, by omega, by omega, ?_, ?_, ?_, ?_, M.nf⟩
  · intro y h1 h2; rw [hlt y (by omega)]; exact M.base y h1 h2
  · intro h0 y h1 h2 h3; rw [hlt y (by omega)]; exact M.blk h0 y h1 h2 h3
  · intro h0 y h1 h2; rw [hlt y (by omega)]; exact M.up h0 y h1 h2
  · rw [hL]
    rcases M.tail with ⟨hf, h1, h2, h3⟩ | ⟨hf, h1, q, q1, q2, q3, q4, h2⟩ | ⟨hf, h1, h2, h3⟩
    · refine Or.inl ⟨hf, by omega, fun y y1 y2 => ?_, fun hf0 => ⟨fun hib => ?_, fun hnb hC => ?_⟩⟩
      · by_cases c1 : y < col.length
        · rw [hlt y c1]; exact h2 y y1 c1
        · by_cases c2 : y = col.length
          · rw [hw y c2]; omega
          · rw [hbk y (by omega)]; omega
      · have h4 := hb ⟨hf0, hib⟩
        have h5 := (h3 hf0).1 hib
        unfold InB at hib
        split <;> omega
      · unfold Ans at hA
        exfalso
        rcases hA with a | a | a
        · exact a hf0
        · omega
        · exact hnb a
    · refine Or.inr (Or.inl ⟨hf, h1, q, q1, by omega, q3, by omega, fun y y1 y2 => ?_⟩)
      by_cases c1 : y < col.length
      · rw [hlt y c1]; exact h2 y y1 c1
      · by_cases c2 : y = col.length
        · rw [hw y c2]; omega
        · rw [hbk y (by omega)]; omega
    · omega

/-- **封列**。 -/
theorem ColM.seal (M : ColM g k H Bc h 0 m col e fr G0) : ColM g k H Bc h 3 m col e fr G0 := by
  refine ⟨M.shape, M.occ, M.mx, M.hT, fun h1 h2 _ => M.up1 h1 h2 (by omega), M.lo, M.hi, M.base, M.blk, M.up, ?_, M.nf⟩
  rcases M.tail with ⟨_, h1, h2, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact Or.inl ⟨Or.inr rfl, h1, h2, fun h => by omega⟩
  · omega
  · omega

/-- **翻列**：黑在奇列多下一子。 -/
theorem ColM.flip (M : ColM g k H Bc h f m col e fr G0) (hf : f = 0 ∨ f = 3) (ho : h % 2 = 1)
    (hl : col.length < H) : ColM g k H Bc h 2 m (col ++ [Player.black]) e fr G0 := by
  have hs := shape_num M.shape
  have hlo := M.lo
  have hL : (col ++ [Player.black]).length = col.length + 1 := len_app
  refine ⟨M.shape, M.occ, M.mx, M.hT, fun h1 h2 _ => M.up1 h1 h2 (by omega), by omega, by omega, ?_, ?_, ?_, ?_, M.nf⟩
  · intro y h1 h2; rw [cl_app_lt (by omega)]; exact M.base y h1 h2
  · intro h0 y h1 h2 h3; rw [cl_app_lt (by omega)]; exact M.blk h0 y h1 h2 h3
  · intro h0 y h1 h2; rw [cl_app_lt (by omega)]; exact M.up h0 y h1 h2
  · rw [hL]
    rcases M.tail with ⟨_, h1, h2, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · refine Or.inr (Or.inl ⟨rfl, ho, col.length, by omega, by omega, h1, by omega, fun y y1 y2 => ?_⟩)
      by_cases c1 : y < col.length
      · rw [cl_app_lt c1, h2 y y1 c1]; omega
      · rw [cl_app_eq (by omega)]; simp [pcode]; omega
    · omega
    · omega

end C4W7.Block
