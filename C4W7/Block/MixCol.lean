import C4W7.Block.Col

/-!
# 逐列引理 (`C4W7.Block.MixCol`)

一列 `col` 匹配抽象列 `(h, f, m, B)` 时：
* `white_old` / `white_new_*`：实盘白子（含刚下的一子）在模型盘上的像落在检查器的 `W ∪ X ∪ own ∪ 额外格` 里；
* `cov_*`：检查器说“被盖住”的格，实盘正下方确实是黑子；块内第一行以上的白子一律被盖住；
* `vert_new`：刚下的白子若与下面三子成竖四，像也在检查器的竖线集合里。
全部对 `mix = 0, 1, 2, 3` 与顶已知/未知两种模式一起证。
-/

namespace C4W7.Block

open C4W7

/-- 块内白子（非 `blkB`）的像：已过块的列落在 `W ∪ X`，未过块的混合列落在 `X` 或 `own` 的混合段。 -/
theorem white_blk {g : BCfg} {k H : Nat} {Bc : Nat → Nat} {h f m : Nat} {col : List Player}
    {e fr G0 y r : Nat} (M : ColM g k H Bc h f m col e fr G0) (l1 : g.R < h) (l2 : g.R ≤ y)
    (l3 : y < G0) (l4 : y < g.R + 4 + 2 * k) (l5 : ¬ blkB e fr (y - g.R)) (hr : Img g k y r) :
    WX Bc h r ∨ (m ≠ 0 ∧ h ≤ r ∧ r < g.R + 4 ∧ h ≤ g.R + 2) := by
  have hsn := shape_num M.shape
  obtain ⟨hrT, hr⟩ := hr
  unfold WX
  by_cases h5 : g.R + 5 ≤ h
  · left
    refine ⟨by omega, ?_⟩
    by_cases hm : m = 0
    · have hpb := passed_blk M.shape h5 hm (j := r - g.R) (by omega)
      have e1 : g.R + (r - g.R) = r := by omega
      rw [e1] at hpb
      intro hB
      have hb := hpb.1.mp hB
      rcases hr with ⟨_, rfl⟩ | ⟨h1, rfl⟩
      · exact l5 hb
      · have := (hpb.2 (by omega)).mp hb
        have e2 : y - 2 * k - g.R + 2 * k = y - g.R := by omega
        rw [e2] at this; exact l5 this
    · have := M.mx hm (r - g.R) (by omega)
      have e1 : g.R + (r - g.R) = r := by omega
      rwa [e1] at this
  · have hm : m ≠ 0 := by
      intro hm
      have : blkB e fr (y - g.R) := by unfold blkB; omega
      exact l5 this
    by_cases hrh : r < h
    · left
      have := M.mx hm (r - g.R) (by omega)
      have e1 : g.R + (r - g.R) = r := by omega
      rw [e1] at this; exact ⟨hrh, this⟩
    · right; omega

/-- 尾段里（含刚下在 `y = n` 的）白子的像落在 `own` 里。 -/
theorem tail_own {g : BCfg} {k H : Nat} {Bc : Nat → Nat} {h f m : Nat} {col : List Player}
    {e fr G0 pa pl y r : Nat} (hg : g.Ok) (hH : HOk g k H)
    (M : ColM g k H Bc h f m col e fr G0) (hP : PoiL g k pa pl h f m col.length) (fin : Prop)
    (l1 : G0 ≤ y) (hyn : y ≤ col.length) (hyH : y < H) (l2 : TailW g H h f G0 col.length y)
    (hb : fin ∨ ¬ InBlk g.R h f ∨ y < g.R + 4 + 2 * k)
    (hcl : g.known = true → (f = 0 ∨ f = 3) → h % 2 = 1 → y + 1 < H)
    (hr : Img g k y r) : OwnC g h f m pa pl fin r := by
  have hTb := h_bd hg hH M
  have hrT := hr.1
  have him := img_tail hg.R2 M.shape l1 hr
  unfold TailW at l2
  unfold OwnC
  rcases l2 with ⟨hf, hp⟩ | ⟨hf, ho, q, q1, q2, q3, q4, hq⟩ | ⟨hf, hn, hC, ho⟩
  · have hrh : (r - h) % 2 = 0 ∧ h ≤ r := by clear hTb hr hb hcl; omega
    refine ⟨hrT, hrh.2, Or.inr (Or.inr ⟨hf, Or.inl ⟨hrh.1, ?_, ?_⟩⟩)⟩
    · exact own_even hP hyn hr (by have := hg.T18; omega) (by have := hg.R18; omega) hrh.1 hrh.2 hg.R2 fin hb
    · rintro ⟨h1, h2, h3⟩
      have h5 := hcl h1 hf h2
      have hHT : H = g.T + 2 * k := hH.kn h1
      have hy1 : y = r + 2 * k := by
        have h4 : g.R + 6 ≤ g.T := (hg.kn h1).2.2
        have := hr.2; clear him hTb hb hcl; omega
      clear him hr hTb hP hb hcl; omega
  · have h1 : (r - h) % 2 = (y - G0) % 2 ∧ h ≤ r := by
      rcases him with h1 | h1
      · exact h1
      · have := hg.R2; clear hb hcl hTb; omega
    refine ⟨hrT, h1.2, Or.inr (Or.inl ⟨hf, fun hk => ?_⟩)⟩
    have hsn := G0_par hg.R2 M.shape
    have hHT : H = g.T + 2 * k := hH.kn hk
    have h4 : g.R + 6 ≤ g.T := (hg.kn hk).2.2
    have hH2 := hH.H2
    have := hr.2
    have hHn := M.hi
    clear hTb him hb hcl; omega
  · have hsn := G0_par hg.R2 M.shape
    have hCb : g.known = false := by
      rcases hTb with hT | hT
      · exfalso
        have hs := shape_num M.shape
        have h6 : H = g.T + 2 * k := hT.2.2.2.2.2
        have h7 : g.CAP = g.T := hT.2.1
        have := hT.2.2.2.1; clear him hb hcl; omega
      · exact hT.1
    have h1 : (r - h) % 2 = (y - G0) % 2 ∧ h ≤ r := by
      rcases him with h1 | h1
      · exact h1
      · exfalso
        have h2 := (hg.un hCb).2.2
        have h3 := M.hT
        rw [hCb] at h3
        have h4 : h ≤ g.CAP + 1 := h3.1
        clear hb hcl; omega
    refine ⟨hrT, h1.2, Or.inl ⟨hf, hCb, ?_⟩⟩
    clear him hb hcl; omega

/-- 停在块里的开放列：尾段旧白子都在块内。 -/
theorem inblk_len {g : BCfg} {k H : Nat} {Bc : Nat → Nat} {h f m : Nat} {col : List Player}
    {e fr G0 : Nat} (M : ColM g k H Bc h f m col e fr G0) (hib : InBlk g.R h f) :
    f = 0 ∧ (h = g.R ∨ h = g.R + 1 ∨ h = g.R + 2) ∧ (col.length - G0) % 2 = 0 ∧
      ((h = g.R + 1 ∧ col.length ≤ g.R + 5 + 2 * k) ∨ (h ≠ g.R + 1 ∧ col.length ≤ g.R + 4 + 2 * k)) := by
  obtain ⟨hf0, hb⟩ := hib
  refine ⟨hf0, hb, ?_⟩
  rcases tail_flag M.tail with h | h | h | h | h | h
  · refine ⟨h.2.2.1, ?_⟩
    have := h.2.2.2
    split at this
    · left; omega
    · right; omega
  · exact absurd hb h.2.1
  · exact absurd hb h.2.1
  all_goals omega

theorem white_old {g : BCfg} {k H : Nat} {Bc : Nat → Nat} {h f m : Nat} {col : List Player}
    {e fr G0 pa pl y r : Nat} (hg : g.Ok) (hH : HOk g k H)
    (M : ColM g k H Bc h f m col e fr G0) (hP : PoiL g k pa pl h f m col.length) (fin : Prop)
    (hy : cl col y = 1) (hr : Img g k y r) :
    WX Bc h r ∨ (Ans g h f ∧ OwnC g h f m pa pl fin r) := by
  have hc := cl_cases col y
  have hyn : y < col.length := by omega
  have hTb := h_bd hg hH M
  have hfl := tail_flag M.tail
  rcases locate_white M hy with ⟨l1, l2, l3⟩ | ⟨l1, l2, l3, l4, l5⟩ | ⟨l1, l2, l3, l4⟩ | ⟨l1, l2⟩
  · left
    obtain ⟨hrT, hr⟩ := hr
    rcases hr with ⟨_, rfl⟩ | ⟨h1, rfl⟩
    · exact ⟨l1, l3⟩
    · omega
  · rcases white_blk M l1 l2 l3 l4 l5 hr with h1 | ⟨h1, h2, h3, h4⟩
    · exact Or.inl h1
    · right
      have hrT := hr.1
      have hnf : f ≠ 1 := by omega
      have hbn : InB g.R h := by unfold InB; omega
      refine ⟨Or.inr (Or.inr hbn), hrT, h2, ?_⟩
      by_cases h2 : f = 2
      · exact Or.inr (Or.inl ⟨h2, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, Or.inr ⟨h1, h3⟩⟩)
  · left
    obtain ⟨hrT, hr⟩ := hr
    rcases hr with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · omega
    · exact ⟨by omega, l4⟩
  · right
    have hTb := h_bd hg hH M
    have hHn := M.hi
    have hA : Ans g h f := by
      unfold Ans InB at *; omega
    refine ⟨hA, tail_own hg hH M hP fin l1 (by omega) (by omega) l2 ?_ ?_ hr⟩
    · by_cases hib : InBlk g.R h f
      · right; right
        have hsn := shape_num M.shape
        have hn := inblk_len M hib
        have R2 := hg.R2
        have l3 : (y - G0) % 2 = 0 := by
          unfold TailW at l2
          rcases l2 with l2 | l2 | l2
          · exact l2.2
          · have := l2.1; omega
          · have := l2.1; omega
        clear hfl hTb hr hc l2; omega
      · exact Or.inr (Or.inl hib)
    · intro h1 h2 h3
      have hsn := G0_par hg.R2 M.shape
      have hH2 := hH.H2
      have hpn : (col.length - G0) % 2 = 0 := by clear hr hTb; omega
      clear hfl hr hTb hP l2; omega

/-- 刚下在 `y = n` 处的白子满足尾段白子的描述。 -/
theorem tailW_new {g : BCfg} {k H : Nat} {Bc : Nat → Nat} {h f m : Nat} {col : List Player}
    {e fr G0 : Nat} (M : ColM g k H Bc h f m col e fr G0) (hnH : col.length < H) :
    TailW g H h f G0 col.length col.length := by
  unfold TailW
  rcases M.tail with ⟨hf, hp, _, _⟩ | ⟨hf, ho, q, q1, q2, q3, q4, _⟩ | ⟨hf, hn, hC, _⟩
  · exact Or.inl ⟨hf, hp⟩
  · exact Or.inr (Or.inl ⟨hf, ho, q, q1, q2, q3, q4, Or.inr ⟨q2, q4⟩⟩)
  · omega

/-- 刚下的白子：黑能在本列正上方应的情形（或整盘已转入“只应不攻”，`fin`）。 -/
theorem white_new_stay {g : BCfg} {k H : Nat} {Bc : Nat → Nat} {h f m : Nat} {col : List Player}
    {e fr G0 pa pl r : Nat} (hg : g.Ok) (hH : HOk g k H)
    (M : ColM g k H Bc h f m col e fr G0) (hP : PoiL g k pa pl h f m col.length) (fin : Prop)
    (hnH : col.length < H) 
    (hb : fin ∨ ¬ InBlk g.R h f ∨ col.length < g.R + 4 + 2 * k)
    (hcl : g.known = true → (f = 0 ∨ f = 3) → h % 2 = 1 → col.length + 1 < H)
    (hr : Img g k col.length r) : OwnC g h f m pa pl fin r := by
  exact tail_own hg hH M hP fin M.lo (Nat.le_refl _) hnH (tailW_new M hnH) hb hcl hr

/-- 刚下的白子：开放列，像就是第 `h` 行。 -/
theorem white_new_open {g : BCfg} {k H : Nat} {Bc : Nat → Nat} {h f m : Nat} {col : List Player}
    {e fr G0 r : Nat} (M : ColM g k H Bc h f m col e fr G0) (hA : ¬ Ans g h f)
    (hr : Img g k col.length r) : r = h ∧ col.length = G0 := by
  have h1 : f = 0 ∧ h < g.CAP ∧ ¬ InB g.R h := by
    unfold Ans at hA
    refine ⟨by omega, by omega, fun h => hA (Or.inr (Or.inr h))⟩
  have hn : col.length = G0 := by
    rcases tail_flag M.tail with h | h | h | h | h | h
    · exact absurd h.2.1 h1.2.2
    · exact h.2.2.2
    all_goals omega
  have h2 := h1.2.2
  unfold InB at h2
  have hsn := shape_num M.shape
  have := hr.2
  refine ⟨?_, hn⟩
  rcases hsn with a | a | a | a <;> omega

/-- 刚下的白子：从块里走出来，像是块上第一格或第二格。 -/
theorem white_new_leave {g : BCfg} {k H : Nat} {Bc : Nat → Nat} {h f m : Nat} {col : List Player}
    {e fr G0 r : Nat} (hg : g.Ok) (M : ColM g k H Bc h f m col e fr G0) (hib : InBlk g.R h f)
    (hge : g.R + 4 + 2 * k ≤ col.length) (hr : Img g k col.length r) :
    r = (if h = g.R + 1 then g.R + 5 else g.R + 4) := by
  have hn := inblk_len M hib
  have hs := G0_par hg.R2 M.shape
  have R2 := hg.R2
  have hlo := M.lo
  have := hr.2
  split <;> omega

/-- 刚下的白子：顶已知时用掉奇列最后一格。 -/
theorem white_new_close {g : BCfg} {k r n H : Nat} (hg : g.Ok) (hH : HOk g k H) (hk : g.known = true)
    (hn : n + 1 = H) (hr : Img g k n r) : r + 1 = g.T := by
  have h1 := hH.kn hk
  have h2 := (hg.kn hk).2.2
  have := hr.2
  omega

/-! ## 盖住 -/

/-- 白子：旧白子，或 `p` 成立时刚下在列顶的一子。 -/
def WhN (p : Prop) (col : List Player) (y : Nat) : Prop := cl col y = 1 ∨ (p ∧ y = col.length)

/-- 尾段里除第一格外，白子正下方都是黑子。 -/
theorem cov_tail {g : BCfg} {k H : Nat} {Bc : Nat → Nat} {h f m : Nat} {col : List Player}
    {e fr G0 y : Nat} {p : Prop} (hg : g.Ok) (M : ColM g k H Bc h f m col e fr G0)
    (hp : p → col.length < H) (h1 : G0 < y) (hw : WhN p col y) : cl col (y - 1) = 2 := by
  have hsn := (G0_par hg.R2 M.shape).1
  have hc := cl_cases col y
  rcases M.tail with ⟨hf, hpr, ht, _⟩ | ⟨hf, ho, q, q1, q2, q3, q4, ht⟩ | ⟨hf, hn, hC, ht⟩
  · rcases hw with hw | ⟨h2, rfl⟩
    · have h3 := ht y (by omega) (by omega)
      rw [ht (y - 1) (by omega) (by omega)]; omega
    · rw [ht (col.length - 1) (by omega) (by omega)]; omega
  · rcases hw with hw | ⟨h2, rfl⟩
    · have h3 := ht y (by omega) (by omega)
      rw [ht (y - 1) (by omega) (by omega)]; omega
    · rw [ht (col.length - 1) (by omega) (by omega)]; omega
  · rcases hw with hw | ⟨h2, rfl⟩
    · have h3 := ht y (by omega) (by omega)
      rw [ht (y - 1) (by omega) (by omega)]; omega
    · have := hp h2; omega

theorem whN_le {p : Prop} {col : List Player} {y : Nat} (hw : WhN p col y) : y ≤ col.length := by
  rcases hw with hw | ⟨_, rfl⟩
  · have := cl_cases col y; omega
  · exact Nat.le_refl _

/-- 过了块（或停在块里）的列，尾段起点正下方在块内时是黑子。 -/
theorem cov_start {g : BCfg} {k H : Nat} {Bc : Nat → Nat} {h f m : Nat} {col : List Player}
    {e fr G0 : Nat} (M : ColM g k H Bc h f m col e fr G0) (h1 : g.R < h) (h2 : h < g.R + 5) :
    cl col (G0 - 1) = 2 ∧ g.R < G0 ∧ G0 ≤ g.R + 4 + 2 * k := by
  rcases shape_num M.shape with ⟨a, b, c⟩ | ⟨a, b, c, d, i, j, l⟩ | ⟨a, b, c, d, i, j, l, _⟩ | ⟨a, b⟩
  · omega
  · refine ⟨?_, by omega, by omega⟩
    rw [M.blk h1 (G0 - 1) (by omega) (by omega) (by omega)]
    unfold blkB; omega
  · refine ⟨?_, by omega, by omega⟩
    rw [M.blk h1 (G0 - 1) (by omega) (by omega) (by omega)]
    unfold blkB; omega
  · omega

/-- **块内**：第一行以上的白子一律被盖住。 -/
theorem cov_blk {g : BCfg} {k H : Nat} {Bc : Nat → Nat} {h f m : Nat} {col : List Player}
    {e fr G0 y : Nat} {p : Prop} (hg : g.Ok) (M : ColM g k H Bc h f m col e fr G0)
    (hp : p → col.length < H) (hw : WhN p col y) (h1 : g.R < y) (h2 : y < g.R + 4 + 2 * k) :
    cl col (y - 1) = 2 := by
  have hc := cl_cases col y
  by_cases hG : G0 < y
  · exact cov_tail hg M hp hG hw
  · by_cases hG2 : G0 = y
    · subst hG2
      have hsn := shape_num M.shape
      exact (cov_start M (by omega) (by omega)).1
    · have hwl := whN_le hw
      have hlo := M.lo
      have hw1 : cl col y = 1 := by
        rcases hw with hw | ⟨_, hw⟩
        · exact hw
        · omega
      have hsn := shape_num M.shape
      have hRh : g.R < h := by clear hc hw; omega
      have e1 := M.blk hRh y (by omega) (by omega) h2
      have hnb : ¬ blkB e fr (y - g.R) := fun h => by rw [← e1] at h; omega
      rw [M.blk hRh (y - 1) (by omega) (by omega) (by omega)]
      have hef : e % 2 = 0 ∧ fr % 2 = 1 ∧ e < fr := by
        have hs := M.shape
        unfold Shape MixPar at hs
        clear hc hw hsn e1 hnb
        rcases hs with a | ⟨_, _, a | a⟩ | ⟨_, _, a | a⟩ | ⟨_, _, ⟨_, a, _⟩ | a⟩ <;> omega
      unfold blkB at hnb ⊢
      clear hc hsn e1 hw; omega

/-- **块下（含块第一行）**：检查器说盖住就真的盖住。 -/
theorem cov_lo {g : BCfg} {k H : Nat} {Bc : Nat → Nat} {h f m : Nat} {col : List Player}
    {e fr G0 y : Nat} {p : Prop} (hg : g.Ok) (M : ColM g k H Bc h f m col e fr G0)
    (hp : p → col.length < H) (hw : WhN p col y) (h1 : y ≤ g.R) (hC : CovC g Bc h m y) :
    1 ≤ y ∧ cl col (y - 1) = 2 := by
  have hsn := shape_num M.shape
  rcases hC with hC | ⟨h2, h3⟩ | ⟨_, h2, _⟩
  · refine ⟨by omega, cov_tail hg M hp ?_ hw⟩
    omega
  · have h4 : y - 1 < h := Nat.lt_of_not_le fun h => M.occ _ h h3
    exact ⟨h2, (M.base (y - 1) h4 (by omega)).mpr h3⟩
  · omega

/-- **块上**：检查器说盖住就真的盖住。 -/
theorem cov_hi {g : BCfg} {k H : Nat} {Bc : Nat → Nat} {h f m : Nat} {col : List Player}
    {e fr G0 y : Nat} {p : Prop} (hg : g.Ok) (M : ColM g k H Bc h f m col e fr G0)
    (hp : p → col.length < H) (hw : WhN p col y) (h1 : g.R + 4 + 2 * k ≤ y)
    (hC : CovC g Bc h m (y - 2 * k)) : cl col (y - 1) = 2 := by
  have hsn := shape_num M.shape
  rcases hC with hC | ⟨h2, h3⟩ | ⟨_, h2, _⟩
  · by_cases hG : G0 < y
    · exact cov_tail hg M hp hG hw
    · have hG2 : G0 = y := by omega
      subst hG2
      exact (cov_start M (by omega) (by omega)).1
  · have h4 : y - 2 * k - 1 < h := Nat.lt_of_not_le fun h => M.occ _ h h3
    by_cases h5 : y = g.R + 4 + 2 * k
    · have h6 : g.R + 5 ≤ h := by omega
      have hm : m = 0 := by
        refine Classical.byContradiction fun hm => M.mx hm 3 (by omega) ?_
        rw [← h3]; congr 1; omega
      have hpb := passed_blk M.shape h6 hm (j := 3) (by omega)
      have h7 : Bc (g.R + 3) = 1 := by rw [← h3]; congr 1; omega
      have h8 := (hpb.2 (by omega)).mp (hpb.1.mp h7)
      rw [M.blk (by omega) (y - 1) (by omega) (by omega) (by omega)]
      have e2 : y - 1 - g.R = 3 + 2 * k := by omega
      rw [e2]; exact h8
    · rw [M.up (by omega) (y - 1) (by omega) (by omega)]
      rw [← h3]; congr 1; omega
  · omega

/-- **顶未知时模型盘之外**：`CAP` 以上的白子一律被盖住。 -/
theorem cov_top {g : BCfg} {k H : Nat} {Bc : Nat → Nat} {h f m : Nat} {col : List Player}
    {e fr G0 y : Nat} {p : Prop} (hg : g.Ok) (hH : HOk g k H) (hk : g.known = false)
    (M : ColM g k H Bc h f m col e fr G0)
    (hp : p → col.length < H) (hw : WhN p col y) (h1 : g.CAP + 2 * k < y) : cl col (y - 1) = 2 := by
  have hsn := shape_num M.shape
  have hT := M.hT
  rw [hk] at hT
  have hT1 : h ≤ g.CAP + 1 := hT.1
  have hu := (hg.un hk).2.2
  have hnb := hH.nb
  by_cases hG : G0 < y
  · exact cov_tail hg M hp hG hw
  · have h2 : h = g.CAP + 1 ∧ G0 = y ∧ y = g.CAP + 1 + 2 * k := by omega
    have h3 := hT.2 h2.1
    by_cases h5 : g.R + 5 ≤ h
    · rw [M.up h5 (y - 1) (by omega) (by omega), ← h3]; congr 1; omega
    · have hk0 : k = 0 := by omega
      rw [M.base (y - 1) (by omega) (by omega), ← h3]; congr 1; omega

/-- 顶已知时：白子的像在模型盘内。 -/
theorem in_top {g : BCfg} {k H : Nat} {col : List Player} {y : Nat} {p : Prop}
    (hH : HOk g k H) (hk : g.known = true) (hi : col.length ≤ H)
    (hp : p → col.length < H) (hw : WhN p col y) : y < g.T + 2 * k := by
  have := hH.kn hk
  rcases hw with hw | ⟨h1, rfl⟩
  · have := cl_cases col y; omega
  · have := hp h1; omega

/-- **竖线**：刚下的白子与正下方三子成竖四，则它是尾段第一格，下面三子都是模型盘里的已知白子。 -/
theorem vert_new {g : BCfg} {k H : Nat} {Bc : Nat → Nat} {h f m : Nat} {col : List Player}
    {e fr G0 : Nat} (hg : g.Ok) (M : ColM g k H Bc h f m col e fr G0) (hnH : col.length < H)
    (h3 : 3 ≤ col.length)
    (w1 : cl col (col.length - 1) = 1) (w2 : cl col (col.length - 2) = 1) (w3 : cl col (col.length - 3) = 1) :
    col.length = G0 ∧ 3 ≤ h ∧ WW g Bc h m (h - 1) ∧ WW g Bc h m (h - 2) ∧ WW g Bc h m (h - 3) ∧
      ¬ (m ≠ 0 ∧ h < g.R + 4) := by
  have hlo := M.lo
  have hw : WhN True col col.length := Or.inr ⟨trivial, rfl⟩
  have hG : col.length = G0 := by
    refine Classical.byContradiction fun hne => ?_
    have := cov_tail hg M (fun _ => hnH) (by omega : G0 < col.length) hw
    omega
  have hsn := shape_num M.shape
  rcases hsn with ⟨a, b, c⟩ | ⟨a, _⟩ | ⟨a, _⟩ | ⟨a, b⟩
  · have e1 := M.base (h - 1) (by omega) (by omega)
    have e2 := M.base (h - 2) (by omega) (by omega)
    have e3 := M.base (h - 3) (by omega) (by omega)
    have t1 : col.length = h := by omega
    rw [t1] at w1 w2 w3
    unfold WW
    refine ⟨hG, by omega, ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, by omega⟩
  · have := (cov_start M (by omega) (by omega)).1
    rw [← hG] at this; omega
  · have := (cov_start M (by omega) (by omega)).1
    rw [← hG] at this; omega
  · have hup : ∀ i, 1 ≤ i → g.R + 4 ≤ h - i → i ≤ 3 → cl col (col.length - i) = 1 → WW g Bc h m (h - i) := by
      intro i i1 i2 i3 hi
      have e1 := M.up a (col.length - i) (by omega) (by omega)
      have e2 : col.length - i - 2 * k = h - i := by omega
      rw [e2] at e1
      unfold WW
      refine ⟨by omega, ?_, by omega⟩
      intro h; rw [← e1] at h; omega
    by_cases h5 : h = g.R + 5
    · exfalso
      have := cov_blk (p := True) (y := col.length - 2) hg M (fun _ => hnH) (Or.inl w2) (by omega) (by omega)
      have e3 : col.length - 2 - 1 = col.length - 3 := by omega
      rw [e3] at this; omega
    · refine ⟨hG, by omega, hup 1 (by omega) (by omega) (by omega) w1, hup 2 (by omega) (by omega) (by omega) w2, ?_, by omega⟩
      by_cases h6 : h = g.R + 6
      · have e1 := M.blk (by omega) (col.length - 3) (by omega) (by omega) (by omega)
        have e2 : col.length - 3 - g.R = 3 + 2 * k := by omega
        rw [e2] at e1
        have hnb : ¬ blkB e fr (3 + 2 * k) := fun h => by rw [← e1] at h; omega
        have hm : m = 0 := by
          refine Classical.byContradiction fun hm => ?_
          have hs := M.shape
          unfold Shape MixPar at hs
          rcases hs with a | ⟨a, _⟩ | ⟨a, _⟩ | ⟨_, _, a | a | a | a⟩
          · omega
          · omega
          · omega
          · exact hm a.1
          · have hf1 : f ≠ 1 := by
              intro hf
              rcases M.tail with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
            have h7 := M.up1 a.1 (by omega) hf1
            have h8 := M.up (by omega) (col.length - 2) (by omega) (by omega)
            have h9 : col.length - 2 - 2 * k = g.R + 4 := by omega
            rw [h9] at h8
            have := h8.mpr h7; omega
          · exact hnb (by unfold blkB; omega)
          · exact hnb (by unfold blkB; omega)
        have hpb := passed_blk M.shape (by omega) hm (j := 3) (by omega)
        have e4 : h - 3 = g.R + 3 := by omega
        rw [e4]
        unfold WW
        refine ⟨by omega, ?_, by omega⟩
        intro h
        exact hnb ((hpb.2 (by omega)).mp (hpb.1.mp h))
      · exact hup 3 (by omega) (by omega) (by omega) w3

end C4W7.Block
