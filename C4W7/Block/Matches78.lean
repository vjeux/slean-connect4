import C4W7.ShiftRule

/-!
# 实盘与抽象态的对应 (`C4W7.Block.Matches78`)

抽象态 `ASt`：模型盘 `7 × T`，块 `R..R+3`；实盘 `7 × H`，块 `R..R+L-1`，`L = 4 + 2k`。
一列用 `(h, f, m, B)` 描述；实盘该列由 `ColMatch` 对应。

块内颜色统一成“黑方有两次自由着”的图样：`e` = 晚进落点（偶），`fr` = 块内自由着落点（奇），
`blkB e fr j` 说第 `j` 格是黑。`e = L` 表示没有晚进（白先列），`fr = L + 1` 表示没有自由着。
-/

namespace C4W7.Block

open C4W7

/-! ## 颜色编码：0 空，1 白，2 黑 -/

def pcode : Option Player → Nat
  | none => 0
  | some .white => 1
  | some .black => 2

/-- 一列第 `y` 格的颜色码。 -/
def cl (col : List Player) (y : Nat) : Nat := pcode (stone col y)

theorem cl_eq_one {col : List Player} {y : Nat} : cl col y = 1 ↔ stone col y = some .white := by
  unfold cl pcode; split <;> simp_all

theorem cl_eq_two {col : List Player} {y : Nat} : cl col y = 2 ↔ stone col y = some .black := by
  unfold cl pcode; split <;> simp_all

theorem stone_some_of_lt : ∀ (col : List Player) (r : Nat), r < col.length → ∃ p, stone col r = some p
  | [], _, h => by simp at h
  | x :: _, 0, _ => ⟨x, rfl⟩
  | _ :: xs, r + 1, h => stone_some_of_lt xs r (Nat.lt_of_succ_lt_succ h)

theorem cl_zero_iff {col : List Player} {y : Nat} : cl col y = 0 ↔ col.length ≤ y := by
  constructor
  · intro h
    refine Classical.byContradiction fun hlt => ?_
    obtain ⟨p, hp⟩ := stone_some_of_lt col y (by omega)
    unfold cl at h; rw [hp] at h; cases p <;> simp [pcode] at h
  · intro h; unfold cl; rw [stone_none_of_ge col y h]; rfl

theorem cl_le_two (col : List Player) (y : Nat) : cl col y ≤ 2 := by
  unfold cl pcode; split <;> omega

/-- 三分：空 / 白 / 黑。 -/
theorem cl_cases (col : List Player) (y : Nat) :
    (cl col y = 0 ∧ col.length ≤ y) ∨ (cl col y = 1 ∧ y < col.length) ∨ (cl col y = 2 ∧ y < col.length) := by
  have h2 := cl_le_two col y
  have h0 := @cl_zero_iff col y
  omega

theorem cl_append (col : List Player) (q : Player) (y : Nat) :
    cl (col ++ [q]) y = if y = col.length then pcode (some q) else cl col y := by
  unfold cl
  rw [stone_append]
  by_cases h1 : y < col.length
  · rw [ite_eq_left h1, ite_eq_right (by omega)]
  · rw [ite_eq_right h1]
    by_cases h2 : y = col.length
    · rw [ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right h2, stone_none_of_ge col y (by omega)]

theorem cl_append_white (col : List Player) (y : Nat) :
    cl (col ++ [.white]) y = if y = col.length then 1 else cl col y := cl_append col .white y

theorem cl_append_black (col : List Player) (y : Nat) :
    cl (col ++ [.black]) y = if y = col.length then 2 else cl col y := cl_append col .black y

/-! ## 参数与抽象态 -/

/-- `known = true`：顶已知（check7/check8，`CAP = LOW = T`，`H = T + 2k`）。
    `known = false`：顶未知（check12/check13，`LOW = CAP + 2`，`H ≥ LOW + 2k`）。 -/
structure BCfg where
  T : Nat
  R : Nat
  CAP : Nat
  LOW : Nat
  known : Bool
  /-- 证书是否用到块内自由着（check8 的 C4E7 格式）。 -/
  free : Bool

structure BCfg.Ok (g : BCfg) : Prop where
  R2 : g.R % 2 = 0
  C2 : g.CAP % 2 = 0
  Rpos : 2 ≤ g.R
  T18 : g.T ≤ 18
  R18 : g.R ≤ 18
  kn : g.known = true → g.CAP = g.T ∧ g.LOW = g.T ∧ g.R + 6 ≤ g.T
  un : g.known = false → g.LOW = g.CAP + 2 ∧ g.CAP + 4 ≤ g.T ∧ (g.R + 6 ≤ g.CAP ∨ g.CAP + 2 ≤ g.R)

/-- 实盘高度 `H`、块加长 `2k` 行时，证书管得到的范围。 -/
structure HOk (g : BCfg) (k H : Nat) : Prop where
  H2 : H % 2 = 0
  kn : g.known = true → H = g.T + 2 * k
  un : g.known = false → g.LOW + 2 * k ≤ H
  nb : g.CAP + 2 ≤ g.R → k = 0

/-- 抽象态。`B c r = 1` 表示模型盘该格是（已知的）黑子；`f`：0 开放，1 用尽，2 已翻，3 封列；`m`：混合。 -/
structure ASt where
  B : Nat → Nat → Nat
  h : Nat → Nat
  f : Nat → Nat
  m : Nat → Nat

/-- 块内第 `j` 格是黑：两次自由着 `e`（偶）、`fr`（奇）。 -/
def blkB (e fr j : Nat) : Prop :=
  (j < e ∧ j % 2 = 1) ∨ (e ≤ j ∧ j < fr ∧ j % 2 = 0) ∨ (fr ≤ j ∧ j % 2 = 1)

/-- `mix` 与两次自由着位置的关系（`L = 4 + 2k`）。 -/
def MixPar (k m e fr : Nat) : Prop :=
  (m = 1 ∧ 0 < e ∧ e % 2 = 0 ∧ e + 2 ≤ 4 + 2 * k ∧ fr = 5 + 2 * k) ∨
  (m = 2 ∧ e = 0 ∧ 3 ≤ fr ∧ fr % 2 = 1 ∧ fr + 1 ≤ 4 + 2 * k) ∨
  (m = 3 ∧ 0 < e ∧ e % 2 = 0 ∧ e < fr ∧ fr % 2 = 1 ∧ fr + 1 ≤ 4 + 2 * k)

/-- 列形：`G0` 是实盘里“之后只有黑应白”的起点行。 -/
def Shape (R k : Nat) (Bc : Nat → Nat) (h m e fr G0 : Nat) : Prop :=
  (h ≤ R ∧ m = 0 ∧ G0 = h) ∨
  (h = R + 1 ∧ G0 = R + e + 1 ∧
    ((m = 0 ∧ e = 0 ∧ fr = 5 + 2 * k ∧ Bc R = 1) ∨ (m = 1 ∧ MixPar k m e fr))) ∨
  (h = R + 2 ∧ G0 = R + fr + 1 ∧
    ((m = 0 ∧ e = 0 ∧ fr = 1 ∧ Bc R = 1 ∧ Bc (R + 1) = 1) ∨ (2 ≤ m ∧ MixPar k m e fr))) ∨
  (R + 5 ≤ h ∧ G0 = h + 2 * k ∧
    ((m = 0 ∧ ((e = 4 + 2 * k ∧ fr = 5 + 2 * k) ∨ (e = 0 ∧ fr = 5 + 2 * k) ∨ (e = 0 ∧ fr = 1)) ∧
        (∀ j, j < 4 → (Bc (R + j) = 1 ↔ blkB e fr j))) ∨
     MixPar k m e fr))

/-- 开放列停在块里（黑只在白子正上方应）。 -/
def InB (R h : Nat) : Prop := h = R ∨ h = R + 1 ∨ h = R + 2

/-- 尾段：从 `G0` 起，未翻列白黑交替；已翻列在 `q` 处黑多下一子；用尽列到顶。 -/
def Tail (g : BCfg) (k H h f : Nat) (G0 n : Nat) (col : Nat → Nat) : Prop :=
  ((f = 0 ∨ f = 3) ∧ (n - G0) % 2 = 0 ∧ (∀ y, G0 ≤ y → y < n → (col y = 2 ↔ (y - G0) % 2 = 1)) ∧
     (f = 0 → (InB g.R h → n ≤ g.R + 4 + 2 * k + (if h = g.R + 1 then 1 else 0)) ∧
              (¬ InB g.R h → h < g.CAP → n = G0))) ∨
  (f = 2 ∧ h % 2 = 1 ∧ ∃ q, G0 ≤ q ∧ q < n ∧ (q - G0) % 2 = 0 ∧ (n - q) % 2 = 1 ∧
     (∀ y, G0 ≤ y → y < n → (col y = 2 ↔ ((y < q ∧ (y - G0) % 2 = 1) ∨ (q ≤ y ∧ (y - q) % 2 = 0))))) ∨
  (f = 1 ∧ n = H ∧ g.CAP ≤ h ∧ (∀ y, G0 ≤ y → y < n → (col y = 2 ↔ y % 2 = 0)))

/-- 一列的对应关系，块形参数 `(e, fr, G0)` 明写。 -/
structure ColM (g : BCfg) (k H : Nat) (Bc : Nat → Nat) (h f m : Nat) (col : List Player)
    (e fr G0 : Nat) : Prop where
  shape : Shape g.R k Bc h m e fr G0
  occ : ∀ r, h ≤ r → Bc r ≠ 1
  mx : m ≠ 0 → ∀ j, j < 4 → Bc (g.R + j) ≠ 1
  hT : if g.known then h ≤ g.T else h ≤ g.CAP + 1 ∧ (h = g.CAP + 1 → Bc g.CAP = 1)
  up1 : m = 1 → g.R + 5 ≤ h → f ≠ 1 → Bc (g.R + 4) = 1
  lo : G0 ≤ col.length
  hi : col.length ≤ H
  base : ∀ y, y < h → y < g.R → (cl col y = 2 ↔ Bc y = 1)
  blk : g.R < h → ∀ y, g.R ≤ y → y < G0 → y < g.R + 4 + 2 * k → (cl col y = 2 ↔ blkB e fr (y - g.R))
  up : g.R + 5 ≤ h → ∀ y, g.R + 4 + 2 * k ≤ y → y < h + 2 * k → (cl col y = 2 ↔ Bc (y - 2 * k) = 1)
  tail : Tail g k H h f G0 col.length (cl col)
  nf : g.free = false → h ≠ g.R + 2 ∧ (g.R < h → fr = 5 + 2 * k)

/-- 一列的对应关系。 -/
def ColMatch (g : BCfg) (k H : Nat) (Bc : Nat → Nat) (h f m : Nat) (col : List Player) : Prop :=
  ∃ e fr G0, ColM g k H Bc h f m col e fr G0

/-- 按 `Nat` 列号取实盘一列（越界给空列）。 -/
def colN (b : Board) (c : Nat) : List Player := if h : c < 7 then b ⟨c, h⟩ else []

theorem colN_fin (b : Board) (c : Fin 7) : colN b c.val = b c := by
  unfold colN; rw [dite_eq_left c.isLt]

/-- **匹配关系**：实盘 `b`（高 `H`，块加长 `2k`）属于抽象态 `s`。 -/
def Matches (g : BCfg) (k H : Nat) (s : ASt) (b : Board) : Prop :=
  ∀ c, c < 7 → ColMatch g k H (s.B c) (s.h c) (s.f c) (s.m c) (colN b c)

end C4W7.Block
