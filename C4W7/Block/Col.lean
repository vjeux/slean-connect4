import C4W7.Block.Matches78

/-!
# 逐列引理的底层 (`C4W7.Block.Col`)

一列 `col` 匹配抽象列 `(h, f, m, B)` 时：
* `white_old` / `white_new_*`：实盘白子（含刚下的一子）在模型盘上的像落在检查器的 `W ∪ X ∪ own ∪ 额外格` 里；
* `cov_*`：检查器说“被盖住”的格，实盘正下方确实是黑子；块内第一行以上的白子一律被盖住；
* `vert_new`：刚下的白子若与下面三子成竖四，像也在检查器的竖线集合里。
全部对 `mix = 0, 1, 2, 3` 与顶已知/未知两种模式一起证。
-/

namespace C4W7.Block

open C4W7

def InBlk (R h f : Nat) : Prop := f = 0 ∧ InB R h

/-- 检查器里“只应不攻”的列。 -/
def Ans (g : BCfg) (h f : Nat) : Prop := f ≠ 0 ∨ g.CAP ≤ h ∨ InB g.R h

/-- 毒格的有效值：`0` 表示没有。 -/
def anyV (pa : Nat) : Nat := if pa = 0 then 99 else pa
def lowV (R pa pl : Nat) : Nat := if R + 4 ≤ anyV pa then anyV pa else if pl = 0 then 99 else pl

/-- 检查器的 `own`：黑只应白时，白在已知部分以上可能占到的行。 -/
def OwnC (g : BCfg) (h f m pa pl : Nat) (fin : Prop) (r : Nat) : Prop :=
  r < g.T ∧ h ≤ r ∧
  ((f = 1 ∧ g.known = false ∧ r % 2 = 1) ∨
   (f = 2 ∧ (g.known = true → r + 1 < g.T)) ∨
   ((f = 0 ∨ f = 3) ∧
     (((r - h) % 2 = 0 ∧
        (r < min (lowV g.R pa pl) (g.R + 4) ∨
          (g.R + 4 ≤ anyV pa ∧ (fin ∨ ¬ InBlk g.R h f) ∧ r < anyV pa)) ∧
        ¬ (g.known = true ∧ h % 2 = 1 ∧ r + 1 = g.T)) ∨
      (m ≠ 0 ∧ r < g.R + 4))))

/-- 检查器的 `coveredCells`。 -/
def CovC (g : BCfg) (Bc : Nat → Nat) (h m r : Nat) : Prop :=
  h < r ∨ (1 ≤ r ∧ Bc (r - 1) = 1) ∨ (m ≠ 0 ∧ g.R < r ∧ r < g.R + 4)

/-- 已知白子或未知格（`W ∪ X`）。 -/
def WX (Bc : Nat → Nat) (h r : Nat) : Prop := r < h ∧ Bc r ≠ 1

/-- 已知白子（`W`，竖线只用它）。 -/
def WW (g : BCfg) (Bc : Nat → Nat) (h m r : Nat) : Prop :=
  r < h ∧ Bc r ≠ 1 ∧ ¬ (m ≠ 0 ∧ g.R ≤ r ∧ r < g.R + 4)

/-- 毒格对实盘列高的限制（由“黑还没有四连”推出，见 `BlockFolding`）。 -/
structure PoiL (g : BCfg) (k pa pl h f m n : Nat) : Prop where
  any : pa ≠ 0 → n ≤ pa + 2 * k
  low : pl ≠ 0 → pa < g.R + 4 → n ≤ pl
  gt : pa ≠ 0 → h < pa ∧ pa % 2 ≠ h % 2 ∧ pa < g.LOW ∧ (f = 0 ∨ f = 3) ∧
        ¬ (m ≠ 0 ∧ g.R ≤ pa ∧ pa < g.R + 4)
  gtl : pl ≠ 0 → h < pl ∧ pl % 2 ≠ h % 2 ∧ ¬ (m ≠ 0 ∧ g.R ≤ pl ∧ pl < g.R + 4)

/-- 实盘行 `y` 的两个像：块下端按原行，块上端减 `2k`。 -/
def Img (g : BCfg) (k y r : Nat) : Prop :=
  r < g.T ∧ ((y ≤ g.R + 3 ∧ r = y) ∨ (g.R + 1 + 2 * k ≤ y ∧ r = y - 2 * k))

/-- 列形的数值推论（给 `omega` 用的轻量版）。 -/
theorem shape_num {R k : Nat} {Bc : Nat → Nat} {h m e fr G0 : Nat} (hs : Shape R k Bc h m e fr G0) :
    (h ≤ R ∧ m = 0 ∧ G0 = h) ∨
    (h = R + 1 ∧ G0 = R + e + 1 ∧ m ≤ 1 ∧ e % 2 = 0 ∧ e + 2 ≤ 4 + 2 * k ∧ fr = 5 + 2 * k ∧
      (m = 0 ↔ e = 0)) ∨
    (h = R + 2 ∧ G0 = R + fr + 1 ∧ m ≠ 1 ∧ e % 2 = 0 ∧ e < fr ∧ fr % 2 = 1 ∧ fr + 1 ≤ 4 + 2 * k ∧
      (m = 0 → e = 0 ∧ fr = 1) ∧ (m = 2 → e = 0)) ∨
    (R + 5 ≤ h ∧ G0 = h + 2 * k) := by
  unfold Shape at hs
  rcases hs with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, _⟩
  · exact Or.inl ⟨a, b, c⟩
  · refine Or.inr (Or.inl ?_)
    rcases c with ⟨c1, c2, c3, _⟩ | ⟨c1, ⟨_, d1, d2, d3, d4⟩ | ⟨d0, _⟩ | ⟨d0, _⟩⟩
    · refine ⟨a, b, ?_, ?_, ?_, c3, ?_⟩ <;> omega
    · refine ⟨a, b, ?_, d2, d3, d4, ?_⟩ <;> omega
    · omega
    · omega
  · refine Or.inr (Or.inr (Or.inl ?_))
    rcases c with ⟨c1, c2, c3, _⟩ | ⟨c1, ⟨d0, _⟩ | ⟨d0, d1, d2, d3, d4⟩ | ⟨d0, d1, d2, d3, d4, d5⟩⟩
    · refine ⟨a, b, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · omega
    · refine ⟨a, b, ?_, ?_, ?_, d3, d4, ?_, ?_⟩ <;> omega
    · refine ⟨a, b, ?_, d2, d3, d4, d5, ?_, ?_⟩ <;> omega
  · exact Or.inr (Or.inr (Or.inr ⟨a, b⟩))

/-- 一列里某格的位置与颜色的四种来源。 -/
theorem locate {g : BCfg} {k H : Nat} {Bc : Nat → Nat} {h f m : Nat} {col : List Player}
    {e fr G0 y : Nat} (M : ColM g k H Bc h f m col e fr G0) (hy : y < col.length) :
    (y < h ∧ y < g.R ∧ (cl col y = 2 ↔ Bc y = 1)) ∨
    (g.R < h ∧ g.R ≤ y ∧ y < G0 ∧ y < g.R + 4 + 2 * k ∧ (cl col y = 2 ↔ blkB e fr (y - g.R))) ∨
    (g.R + 5 ≤ h ∧ g.R + 4 + 2 * k ≤ y ∧ y < h + 2 * k ∧ (cl col y = 2 ↔ Bc (y - 2 * k) = 1)) ∨
    (G0 ≤ y ∧ (((f = 0 ∨ f = 3) ∧ (cl col y = 2 ↔ (y - G0) % 2 = 1)) ∨
      (f = 2 ∧ h % 2 = 1 ∧ ∃ q, G0 ≤ q ∧ q < col.length ∧ (q - G0) % 2 = 0 ∧ (col.length - q) % 2 = 1 ∧
        (cl col y = 2 ↔ ((y < q ∧ (y - G0) % 2 = 1) ∨ (q ≤ y ∧ (y - q) % 2 = 0)))) ∨
      (f = 1 ∧ col.length = H ∧ g.CAP ≤ h ∧ (cl col y = 2 ↔ y % 2 = 0)))) := by
  obtain ⟨shape, occ, mx, hT, up1, lo, hi, base, blk, up, tail, nf⟩ := M
  by_cases hG : G0 ≤ y
  · right; right; right
    refine ⟨hG, ?_⟩
    rcases tail with ⟨hf, hp, ht, _⟩ | ⟨hf, ho, q, q1, q2, q3, q4, ht⟩ | ⟨hf, hn, hc, ht⟩
    · exact Or.inl ⟨hf, ht y hG hy⟩
    · exact Or.inr (Or.inl ⟨hf, ho, q, q1, q2, q3, q4, ht y hG hy⟩)
    · exact Or.inr (Or.inr ⟨hf, hn, hc, ht y hG hy⟩)
  · have hs := shape_num shape
    clear shape occ mx hT up1 lo hi tail nf
    by_cases hR : y < g.R
    · have hyh : y < h := by clear base blk up; omega
      left; exact ⟨hyh, hR, base y hyh hR⟩
    · by_cases hU : y < g.R + 4 + 2 * k
      · right; left
        have h1 : g.R < h := by clear base blk up; omega
        exact ⟨h1, by omega, by omega, hU, blk h1 y (by omega) (by omega) hU⟩
      · right; right; left
        have h1 : g.R + 5 ≤ h := by clear base blk up; omega
        have h2 : y < h + 2 * k := by clear base blk up; omega
        exact ⟨h1, by omega, h2, up h1 y (by omega) h2⟩

/-- 模式参数的数值推论。 -/
theorem ok_num {g : BCfg} (hg : g.Ok) :
    (g.known = true ∧ g.CAP = g.T ∧ g.LOW = g.T ∧ g.R + 6 ≤ g.T) ∨
    (g.known = false ∧ g.LOW = g.CAP + 2 ∧ g.CAP + 4 ≤ g.T ∧ (g.R + 6 ≤ g.CAP ∨ g.CAP + 2 ≤ g.R)) := by
  cases hk : g.known
  · exact Or.inr ⟨rfl, hg.un hk⟩
  · exact Or.inl ⟨rfl, hg.kn hk⟩

/-- 尾段里白子的数值描述。 -/
def TailW (g : BCfg) (H h f G0 n y : Nat) : Prop :=
  ((f = 0 ∨ f = 3) ∧ (y - G0) % 2 = 0) ∨
  (f = 2 ∧ h % 2 = 1 ∧ ∃ q, G0 ≤ q ∧ q < n ∧ (q - G0) % 2 = 0 ∧ (n - q) % 2 = 1 ∧
    ((y < q ∧ (y - G0) % 2 = 0) ∨ (q < y ∧ (y - q) % 2 = 1))) ∨
  (f = 1 ∧ n = H ∧ g.CAP ≤ h ∧ y % 2 = 1)

/-- 白子的位置：已知行、块内（非黑）、块上已知行、尾段。 -/
theorem locate_white {g : BCfg} {k H : Nat} {Bc : Nat → Nat} {h f m : Nat} {col : List Player}
    {e fr G0 y : Nat} (M : ColM g k H Bc h f m col e fr G0) (hy : cl col y = 1) :
    (y < h ∧ y < g.R ∧ Bc y ≠ 1) ∨
    (g.R < h ∧ g.R ≤ y ∧ y < G0 ∧ y < g.R + 4 + 2 * k ∧ ¬ blkB e fr (y - g.R)) ∨
    (g.R + 5 ≤ h ∧ g.R + 4 + 2 * k ≤ y ∧ y < h + 2 * k ∧ Bc (y - 2 * k) ≠ 1) ∨
    (G0 ≤ y ∧ TailW g H h f G0 col.length y) := by
  have hc := cl_cases col y
  have hyn : y < col.length := by omega
  unfold TailW
  rcases locate M hyn with ⟨l1, l2, l3⟩ | ⟨l1, l2, l3, l4, l5⟩ | ⟨l1, l2, l3, l4⟩ | ⟨l1, l2⟩
  · left; exact ⟨l1, l2, fun h => by rw [← l3] at h; omega⟩
  · right; left; exact ⟨l1, l2, l3, l4, fun h => by rw [← l5] at h; omega⟩
  · right; right; left; exact ⟨l1, l2, l3, fun h => by rw [← l4] at h; omega⟩
  · right; right; right
    refine ⟨l1, ?_⟩
    rcases l2 with ⟨hf, ht⟩ | ⟨hf, ho, q, q1, q2, q3, q4, ht⟩ | ⟨hf, hn, hC, ht⟩
    · left; omega
    · right; left; exact ⟨hf, ho, q, q1, q2, q3, q4, by omega⟩
    · right; right; omega

/-- `tail` 的标志信息：开放而未停在块里的列没有尾段；停在块里的列长度有限。 -/
theorem tail_flag {g : BCfg} {k H h f G0 n : Nat} {col : Nat → Nat} (ht : Tail g k H h f G0 n col) :
    (f = 0 ∧ InB g.R h ∧ (n - G0) % 2 = 0 ∧ n ≤ g.R + 4 + 2 * k + (if h = g.R + 1 then 1 else 0)) ∨
    (f = 0 ∧ ¬ InB g.R h ∧ h < g.CAP ∧ n = G0) ∨
    (f = 0 ∧ ¬ InB g.R h ∧ g.CAP ≤ h ∧ (n - G0) % 2 = 0) ∨
    (f = 3 ∧ (n - G0) % 2 = 0) ∨ (f = 2 ∧ h % 2 = 1) ∨ (f = 1 ∧ g.CAP ≤ h ∧ n = H) := by
  rcases ht with ⟨hf, hp, _, h0⟩ | ⟨hf, ho, _⟩ | ⟨hf, hn, hC, _⟩
  · rcases hf with hf | hf
    · have h1 := h0 hf
      by_cases hb : InB g.R h
      · exact Or.inl ⟨hf, hb, hp, h1.1 hb⟩
      · by_cases hC : h < g.CAP
        · exact Or.inr (Or.inl ⟨hf, hb, hC, h1.2 hb hC⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hf, hb, by omega, hp⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hf, hp⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf, ho⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hf, hC, hn⟩))))

/-- 过了块的 `mix = 0` 列：模型块内的颜色与实盘块两端一致。 -/
theorem passed_blk {R k : Nat} {Bc : Nat → Nat} {h m e fr G0 : Nat}
    (hs : Shape R k Bc h m e fr G0) (h5 : R + 5 ≤ h) (hm : m = 0) {j : Nat} (hj : j < 4) :
    (Bc (R + j) = 1 ↔ blkB e fr j) ∧ (1 ≤ j → (blkB e fr j ↔ blkB e fr (j + 2 * k))) := by
  unfold Shape at hs
  rcases hs with ⟨a, _⟩ | ⟨a, _⟩ | ⟨a, _⟩ | ⟨_, _, c⟩
  · omega
  · omega
  · omega
  · rcases c with ⟨_, c1, c2⟩ | c
    · refine ⟨c2 j hj, fun h1 => ?_⟩
      clear c2
      unfold blkB
      rcases c1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · unfold MixPar at c; omega

/-- 模式、参数与列高上界的全部数值事实。 -/
theorem h_bd {g : BCfg} {k H : Nat} {Bc : Nat → Nat} {h f m : Nat} {col : List Player}
    {e fr G0 : Nat} (hg : g.Ok) (hH : HOk g k H) (M : ColM g k H Bc h f m col e fr G0) :
    (g.known = true ∧ g.CAP = g.T ∧ g.LOW = g.T ∧ g.R + 6 ≤ g.T ∧ h ≤ g.T ∧ H = g.T + 2 * k) ∨
    (g.known = false ∧ g.LOW = g.CAP + 2 ∧ g.CAP + 4 ≤ g.T ∧ h ≤ g.CAP + 1 ∧ g.LOW + 2 * k ≤ H ∧
      (h = g.CAP + 1 → Bc g.CAP = 1) ∧ (g.R + 6 ≤ g.CAP ∨ (g.CAP + 2 ≤ g.R ∧ k = 0))) := by
  have := M.hT
  rcases ok_num hg with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · rw [a] at this; exact Or.inl ⟨a, b, c, d, this, hH.kn a⟩
  · rw [a] at this
    refine Or.inr ⟨a, b, c, this.1, hH.un a, this.2, ?_⟩
    rcases d with d | d
    · exact Or.inl d
    · exact Or.inr ⟨d, hH.nb d⟩

/-- 起点行与 `h` 同奇偶，且不低于 `h`。 -/
theorem G0_par {R k : Nat} {Bc : Nat → Nat} {h m e fr G0 : Nat} (R2 : R % 2 = 0)
    (hs : Shape R k Bc h m e fr G0) : G0 % 2 = h % 2 ∧ h ≤ G0 := by
  rcases shape_num hs with ⟨a, b, c⟩ | ⟨a, b, c, d, i, j, l⟩ | ⟨a, b, c, d, i, j, l, _⟩ | ⟨a, b⟩ <;> omega

/-- 尾段格的像仍在 `h` 之上，且与 `h` 的奇偶差不变。 -/
theorem img_tail {g : BCfg} {k : Nat} {Bc : Nat → Nat} {h m e fr G0 y r : Nat} (R2 : g.R % 2 = 0)
    (hs : Shape g.R k Bc h m e fr G0) (hG : G0 ≤ y) (hr : Img g k y r) :
    (r - h) % 2 = (y - G0) % 2 ∧ h ≤ r ∨ (h = g.R + 2 ∧ r = g.R + 1 ∧ (y - G0) % 2 = 1) := by
  have hs := shape_num hs
  obtain ⟨-, hr⟩ := hr
  rcases hs with ⟨a, b, c⟩ | ⟨a, b, c, d, i, j, l⟩ | ⟨a, b, c, d, i, j, l, _⟩ | ⟨a, b⟩ <;>
    rcases hr with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> omega

/-- 毒格限制：尾段白子（含刚下的）的像落在 `own` 的偶步段内。 -/
theorem own_even {g : BCfg} {k : Nat} {h f m pa pl n y r : Nat} (hP : PoiL g k pa pl h f m n)
    (hyn : y ≤ n) (hr : Img g k y r) (hLT : g.T < 99) (hR : g.R + 4 < 99) (hpar : (r - h) % 2 = 0) (hle : h ≤ r)
    (R2 : g.R % 2 = 0)
    (fin : Prop) (hb : fin ∨ ¬ InBlk g.R h f ∨ y < g.R + 4 + 2 * k) :
    r < min (lowV g.R pa pl) (g.R + 4) ∨
          (g.R + 4 ≤ anyV pa ∧ (fin ∨ ¬ InBlk g.R h f) ∧ r < anyV pa) := by
  obtain ⟨p1, p2, p3, p4⟩ := hP
  obtain ⟨hrT, hr⟩ := hr
  have hra : pa ≠ 0 → (g.R + 4 ≤ pa ∨ g.R + 4 ≤ r) → r < pa := by
    intro h0 h1
    have q1 := p1 h0; have q2 := (p3 h0).2.1
    clear p1 p2 p3 p4 hb
    rcases hr with ⟨r1, r2⟩ | ⟨r1, r2⟩
    · omega
    · omega
  have hrl : pl ≠ 0 → pa < g.R + 4 → r < g.R + 4 → r < pl := by
    intro h0 h1 h2; have q1 := p2 h0 h1; have q2 := (p4 h0).2.1
    clear p1 p2 p3 p4 hb hra
    rcases hr with ⟨r1, r2⟩ | ⟨r1, r2⟩
    · omega
    · omega
  clear p1 p2 p3 p4
  by_cases hr4 : r < g.R + 4
  · left
    clear hb hr
    refine Nat.lt_min.mpr ⟨?_, hr4⟩
    unfold lowV anyV
    by_cases h0 : pa = 0
    · simp only [h0, ite_true]; rw [ite_eq_left (by omega)]; omega
    · simp only [h0, ite_false]
      by_cases h1 : g.R + 4 ≤ pa
      · rw [ite_eq_left h1]; exact hra h0 (Or.inl h1)
      · rw [ite_eq_right h1]
        by_cases h2 : pl = 0
        · rw [ite_eq_left h2]; omega
        · rw [ite_eq_right h2]; exact hrl h2 (by omega) hr4
  · right
    have hy4 : g.R + 4 + 2 * k ≤ y := by clear hb hra hrl; omega
    refine ⟨?_, ?_, ?_⟩
    · unfold anyV; by_cases h0 : pa = 0
      · rw [ite_eq_left h0]; omega
      · rw [ite_eq_right h0]; have := hra h0 (Or.inr (by omega)); omega
    · rcases hb with hb | hb | hb
      · exact Or.inl hb
      · exact Or.inr hb
      · omega
    · unfold anyV; by_cases h0 : pa = 0
      · rw [ite_eq_left h0]; omega
      · rw [ite_eq_right h0]; exact hra h0 (Or.inr (by omega))

end C4W7.Block
