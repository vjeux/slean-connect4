import C4W7.Block.PlanA

/-!
# 计划（二）：计划阶段每一列的状态 (`C4W7.Block.PlanB`)

计划 = 黑从此只在白子正上方应；白每用掉一个奇列的最后一格，黑翻另一个奇列补一手。
模式二另留一个开放偶列 `mm`，黑的致胜格在 `y` 行：白下到 `y - 2` 时当作“用掉一列”，白再下 `y - 1` 黑就下 `y` 取胜。
-/

namespace C4W7.Block

open C4W7

/-- 模式二那一列的条件。 -/
structure PM (g : BCfg) (s : ASt) (mm y : Nat) : Prop where
  f0 : s.f mm = 0
  nc : s.h mm < g.CAP
  nb : ¬ InB g.R (s.h mm)
  he : s.h mm % 2 = 0
  ye : y % 2 = 0
  hy : s.h mm + 2 ≤ y
  yr : y < g.R ∨ g.R + 4 ≤ y
  yl : y < g.LOW
  nw : NowW g s mm y

/-- 致胜格的实盘行。 -/
def Yr (g : BCfg) (k y : Nat) : Nat := if y < g.R then y else y + 2 * k

theorem yr_cases (g : BCfg) (k y : Nat) : (y < g.R ∧ Yr g k y = y) ∨ (g.R ≤ y ∧ Yr g k y = y + 2 * k) := by
  unfold Yr; split
  · exact Or.inl ⟨by assumption, rfl⟩
  · exact Or.inr ⟨by omega, rfl⟩

def MineC (h y r : Nat) : Prop := (h ≤ r ∧ r + 2 ≤ y ∧ r % 2 = 0) ∨ r + 1 = y
def UmC (h y r : Nat) : Prop := h ≤ r ∧ r < y
def UUc (g : BCfg) (h r : Nat) : Prop := r < g.T ∧ h ≤ r ∧ (g.known = true → r + 1 < g.T)

/-- 模式二里致胜格正下方那一格不算被盖住。 -/
def C2 (g : BCfg) (s : ASt) (mm y c r : Nat) : Prop := Cov g s c r ∧ ¬ (c = mm ∧ r + 1 = y)

/-- 要不要补充检查：致胜格在块上第一格。 -/
def XX (g : BCfg) (mm y : Nat) : Prop := mm < 7 ∧ y = g.R + 4

variable {g : BCfg} {k H : Nat} {s : ASt} {pa pl : Nat → Nat} {mm y : Nat}

/-- 计划阶段一列的状态。 -/
inductive ColI (g : BCfg) (k H : Nat) (s : ASt) (pa pl : Nat → Nat) (mm y : Nat) (both bo : Nat → Prop)
    (P V E : Nat → Nat → Prop) (c : Nat) (col : List Player) : Prop
  | live (hc : c ≠ mm) (hf : s.f c = 0 ∨ s.f c = 3) {e fr G0 : Nat}
      (M : ColM g k H (s.B c) (s.h c) 3 (s.m c) col e fr G0)
      (hP : ∀ r, WX (s.B c) (s.h c) r ∨ OwnC g (s.h c) 3 (s.m c) (pa c) (pl c) True r → P c r)
      (hV : ∀ r, WW g (s.B c) (s.h c) (s.m c) r → V c r)
      (hV2 : ¬ (s.m c ≠ 0 ∧ s.h c < g.R + 4) → OwnC g (s.h c) 3 (s.m c) (pa c) (pl c) True (s.h c) → V c (s.h c))
      (hE : TbC g (s.B c) → E c g.R)
      (hb : s.h c % 2 = 1 → pa c = 0 → both c) (ho : both c ∨ bo c → s.h c % 2 = 1) (hbo : bo c → pa c ≠ 0)
  | flipd (hc : c ≠ mm) {e fr G0 : Nat} (M : ColM g k H (s.B c) (s.h c) 2 (s.m c) col e fr G0)
      (hP : ∀ r, WX (s.B c) (s.h c) r ∨ UUc g (s.h c) r → P c r)
      (hE : TbC g (s.B c) ∨ (s.h c = g.R + 1 ∧ s.B c g.R = 1) → E c g.R)
      (nb : ¬ both c ∧ ¬ bo c)
  | shut (hc : c ≠ mm) {col' : List Player} {φ e fr G0 : Nat} (M : ColM g k H (s.B c) (s.h c) φ (s.m c) col' e fr G0)
      (hx : (φ = 1 ∧ col = col') ∨ (φ = 3 ∧ col = col' ++ [.white] ∧ col'.length + 1 = H))
      (hP : ∀ r, WX (s.B c) (s.h c) r ∨ OwnC g (s.h c) φ (s.m c) 0 0 True r → P c r)
      (hPt : φ = 3 → ∀ r, Img g k col'.length r → P c r)
      (hE : TbC g (s.B c) → E c g.R)
      (nb : ¬ both c ∧ ¬ bo c)
  | mlive (hc : c = mm) {e fr G0 : Nat} (M : ColM g k H (s.B c) (s.h c) 3 (s.m c) col e fr G0)
      (hn : col.length + 2 ≤ Yr g k y)
      (hP : ∀ r, WX (s.B c) (s.h c) r ∨ MineC (s.h c) y r → P c r)
      (hV : ∀ r, WW g (s.B c) (s.h c) (s.m c) r → V c r) (hV2 : V c (s.h c)) (hV3 : s.h c + 2 = y → V c (s.h c + 1))
      (hb : both c) (hbo : ¬ bo c)
  | mflip (hc : c = mm) {col' : List Player} {e fr G0 : Nat} (M : ColM g k H (s.B c) (s.h c) 3 (s.m c) col' e fr G0)
      (hq : col'.length + 2 ≤ Yr g k y) (hqn : col'.length < col.length) (hn : col.length + 1 ≤ Yr g k y)
      (hpar : (col.length - col'.length) % 2 = 1)
      (hold : ∀ z, z < col'.length → cl col z = cl col' z)
      (hnew : ∀ z, col'.length ≤ z → z < col.length → (cl col z = 2 ↔ (z - col'.length) % 2 = 0))
      (hP : ∀ r, WX (s.B c) (s.h c) r ∨ MineC (s.h c) y r ∨ UmC (s.h c) y r → P c r)
      (nb : ¬ both c ∧ ¬ bo c)
  | marm (hc : c = mm) {col' : List Player} {e fr G0 : Nat} (M : ColM g k H (s.B c) (s.h c) 3 (s.m c) col' e fr G0)
      (hx : col = col' ++ [.white]) (hn : col'.length + 2 = Yr g k y)
      (hP : ∀ r, WX (s.B c) (s.h c) r ∨ MineC (s.h c) y r → P c r)
      (hV : ∀ r, WW g (s.B c) (s.h c) (s.m c) r → V c r) (hV2 : V c (s.h c)) (hV3 : s.h c + 2 = y → V c (s.h c + 1))
      (nb : ¬ both c ∧ ¬ bo c)

theorem poiL_zero (g : BCfg) (k h f m n : Nat) : PoiL g k 0 0 h f m n :=
  ⟨fun h => absurd rfl h, fun h => absurd rfl h, fun h => absurd rfl h, fun h => absurd rfl h⟩

variable {both bo : Nat → Prop} {P V E : Nat → Nat → Prop} {c : Nat} {col : List Player}

/-- 每一列都有一段前缀匹配抽象列，前缀里的黑子还在。 -/
theorem ColI.base (I : ColI g k H s pa pl mm y both bo P V E c col) :
    ∃ φ bc e fr G0, ColM g k H (s.B c) (s.h c) φ (s.m c) bc e fr G0 ∧ (∀ r, cl bc r = 2 → cl col r = 2) := by
  have hap : ∀ (l : List Player) r, cl l r = 2 → cl (l ++ [Player.white]) r = 2 := by
    intro l r h; have := cl_cases l r; rw [cl_app_lt (by omega)]; exact h
  cases I with
  | live hc hf M => exact ⟨_, _, _, _, _, M, fun _ h => h⟩
  | flipd hc M => exact ⟨_, _, _, _, _, M, fun _ h => h⟩
  | shut hc M hx =>
    refine ⟨_, _, _, _, _, M, fun r h => ?_⟩
    rcases hx with ⟨_, rfl⟩ | ⟨_, rfl, _⟩
    · exact h
    · exact hap _ r h
  | mlive hc M => exact ⟨_, _, _, _, _, M, fun _ h => h⟩
  | mflip hc M hq hqn hn hpar hold hnew =>
    refine ⟨_, _, _, _, _, M, fun r h => ?_⟩
    have hr : r < _ := Nat.lt_of_not_le fun hh => by rw [cl_zero_iff.mpr hh] at h; omega
    rw [hold r (by omega)]; exact h
  | marm hc M hx =>
    subst hx
    exact ⟨_, _, _, _, _, M, fun r h => hap _ r h⟩

/-- 抽象态换旗标。 -/
def setF (s : ASt) (φ : Nat → Nat) : ASt := { s with f := φ }

/-- 全部列的前缀组成的盘。 -/
theorem baseBoard {b : Board} (I : ∀ c, c < 7 → ColI g k H s pa pl mm y both bo P V E c (colN b c)) :
    ∃ (φ : Nat → Nat) (b0 : Board) (e fr G0 : Nat → Nat), MData g k H (setF s φ) b0 e fr G0 ∧ ExtB b0 b := by
  have h : ∀ c, ∃ φ bc e fr G0, c < 7 → ColM g k H (s.B c) (s.h c) φ (s.m c) bc e fr G0 ∧
      (∀ r, cl bc r = 2 → cl (colN b c) r = 2) := by
    intro c
    by_cases hc : c < 7
    · obtain ⟨φ, bc, e, fr, G0, h⟩ := (I c hc).base
      exact ⟨φ, bc, e, fr, G0, fun _ => h⟩
    · exact ⟨0, [], 0, 0, 0, fun h => absurd h hc⟩
  let φ := fun c => Classical.choose (h c)
  let bc := fun c => Classical.choose (Classical.choose_spec (h c))
  let e := fun c => Classical.choose (Classical.choose_spec (Classical.choose_spec (h c)))
  let fr := fun c => Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h c))))
  let G0 := fun c => Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h c)))))
  have key : ∀ c, c < 7 → ColM g k H (s.B c) (s.h c) (φ c) (s.m c) (bc c) (e c) (fr c) (G0 c) ∧
      (∀ r, cl (bc c) r = 2 → cl (colN b c) r = 2) := fun c hc =>
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h c))))) hc
  have hcol : ∀ c, c < 7 → colN (fun c : Fin 7 => bc c.val) c = bc c := by
    intro c hc; unfold colN; rw [dite_eq_left hc]
  refine ⟨φ, fun c => bc c.val, e, fr, G0, ⟨fun c hc => ?_⟩, fun c r hr => ?_⟩
  · rw [hcol c hc]; exact (key c hc).1
  · by_cases hc : c < 7
    · rw [hcol c hc] at hr; exact (key c hc).2 r hr
    · rw [colN_ge (by omega)] at hr; simp [cl, stone, pcode] at hr

/-- 计划阶段：还在走的列满足毒格限制。 -/
theorem planPoi {b : Board} (hg : g.Ok) (hv : Valid H b) (hnb : ¬ HasFour H b .black)
    (I : ∀ c, c < 7 → ColI g k H s pa pl mm y both bo P V E c (colN b c)) (hP : PoiOK g s c (pa c) (pl c))
    {e fr G0 : Nat} (M : ColM g k H (s.B c) (s.h c) 3 (s.m c) (colN b c) e fr G0) :
    PoiL g k (pa c) (pl c) (s.h c) 3 (s.m c) (colN b c).length := by
  obtain ⟨φ, b0, e', fr', G0', D, hE⟩ := baseBoard I
  have hnb0 : ¬ HasFour H b0 .black := fun h =>
    hnb ((four_of_real D.valid h).real hv 0 fun c r _ hr => hE c r hr)
  refine ⟨fun h0 => ?_, fun h0 h1 => ?_, fun h0 => ?_, fun h0 => ?_⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hP.a h0
    obtain ⟨z, hz, hw⟩ := bw_real D (s := setF s φ) (c := c) (r := pa c) a6 hnb0
    refine Classical.byContradiction fun hlt => hnb (hw b hv hE ?_)
    refine tail_black hg M (Or.inr rfl) a1 a2 a5 hz ?_
    rcases hz with ⟨_, rfl⟩ | rfl | ⟨_, _, σ, _, _, rfl⟩ <;> omega
  · obtain ⟨hpa, l1, l2, l3, l4⟩ := hP.l h0
    obtain ⟨l4, l5⟩ := l4 h1
    rcases l5 with l5 | l5
    · refine Classical.byContradiction fun hlt => hnb (lw_real D (s := setF s φ) l5 b hv hE ?_)
      exact tail_black hg M (Or.inr rfl) l1 l2 l3 (Or.inl ⟨l4, rfl⟩) (by omega)
    · exact absurd (badB_real D (s := setF s φ) l5) hnb0
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hP.a h0
    exact ⟨a1, a2, a3, Or.inr rfl, a5⟩
  · obtain ⟨_, l1, l2, l3, _⟩ := hP.l h0
    exact ⟨l1, l2, l3⟩

/-! ## 每一列的 `CSafe` -/

theorem CSafe.reimg {X : Prop} {P0 P C E w bl : Nat → Prop} (S : CSafe g k X P0 C E w bl)
    (img' : ∀ y r, w y → Img g k y r → P r) (ex' : X → 1 ≤ k → w (g.R + 2 * k) → P g.R ∨ E g.R) :
    CSafe g k X P C E w bl :=
  { img := img', lo := S.lo, bk := S.bk, hi := S.hi, topK := S.topK, topU := S.topU, ex := ex', exR := S.exR }

/-- 模式二那一列：偶步白子的像在 `MineC` 里。 -/
theorem mine_img (hg : g.Ok) (hm : PM g s mm y) {e fr G0 n z r : Nat} {col : List Player}
    (M : ColM g k H (s.B mm) (s.h mm) 3 (s.m mm) col e fr G0) (hn : n + 2 ≤ Yr g k y) (hz : z ≤ n)
    (hr : Img g k z r) (ho : OwnC g (s.h mm) 3 (s.m mm) 0 0 True r) : MineC (s.h mm) y r := by
  have hs := shape_num M.shape
  have hb := hm.nb
  have he := hm.he
  have hy := hm.yr
  have ye := hm.ye
  have R2 := hg.R2
  unfold InB at hb
  have yc := yr_cases g k y
  obtain ⟨_, h1, h2⟩ := ho
  obtain ⟨_, hr⟩ := hr
  have h3 : (r - s.h mm) % 2 = 0 := by
    rcases h2 with h2 | h2 | ⟨_, h2 | h2⟩
    · omega
    · omega
    · exact h2.1
    · omega
  left
  refine ⟨h1, ?_, by omega⟩
  omega

/-- 模式二那一列（前缀 `col'`，白子不超过列顶再下一子）。 -/
theorem mm_csafe (hg : g.Ok) (hH : HOk g k H) (hm : PM g s mm y) {e fr G0 : Nat} {col' : List Player}
    (M : ColM g k H (s.B mm) (s.h mm) 3 (s.m mm) col' e fr G0) (hn : col'.length + 2 ≤ Yr g k y) (hl : col'.length < H)
    {P E : Nat → Prop} {p : Prop} (hP : ∀ r, WX (s.B mm) (s.h mm) r ∨ MineC (s.h mm) y r → P r) (hE : ∀ r, E r → r = g.R) :
    CSafe g k (XX g mm y) P (C2 g s mm y mm) E (WhN p col') (fun z => cl col' z = 2) := by
  have hz0 := poiL_zero g k (s.h mm) 3 (s.m mm) col'.length
  have S : CSafe g k False (fun _ => True) (CovC g (s.B mm) (s.h mm) (s.m mm)) (fun _ => False) (WhN p col') (fun z => cl col' z = 2) :=
    csafe_col (fin := True) (pa := 0) (pl := 0) hg hH M hz0 (fun _ => hl) (fun _ _ => trivial) (fun _ _ _ => trivial)
      (fun h => h.elim) (fun _ h => h.elim)
  have S' : CSafe g k (XX g mm y) (fun _ => True) (C2 g s mm y mm) E (WhN p col') (fun z => cl col' z = 2) :=
    { img := fun _ _ _ _ => trivial
      lo := fun z a b c => S.lo z a b c.1
      bk := fun z a b c => by
        rcases S.bk z a b c with d | ⟨d, _⟩
        · exact Or.inl d
        · exact d.elim
      hi := fun z a b c => S.hi z a b c.1
      topK := S.topK, topU := S.topU, ex := fun _ _ _ => Or.inl trivial, exR := hE }
  refine S'.reimg (fun z r hw hr => ?_) (fun hX hk hw => Or.inl ?_)
  · have hle := whN_le hw
    rcases hw with hw | ⟨_, rfl⟩
    · rcases white_old hg hH M hz0 True hw hr with h | ⟨_, h⟩
      · exact hP r (Or.inl h)
      · exact hP r (Or.inr (mine_img hg hm M hn hle hr h))
    · have h : OwnC g (s.h mm) 3 (s.m mm) 0 0 True r := by
        refine white_new_stay hg hH M hz0 True hl (Or.inl trivial) ?_ hr
        intro _ _ h; have := hm.he; omega
      exact hP r (Or.inr (mine_img hg hm M hn (Nat.le_refl _) hr h))
  · have hb := hm.nb
    have hy := hm.hy
    have hX2 := hX.2
    have R2 := hg.R2
    have hs := shape_num M.shape
    unfold InB at hb
    rcases ex_col hg hH M hz0 hk (fun _ => hl) hw with (h | h) | h | h
    · exact hP _ (Or.inl h)
    · refine hP _ (Or.inr (Or.inl ⟨h.2.1, by omega, R2⟩))
    · omega
    · exact absurd h.2.1 (M.occ _ (by omega))

/-- 致胜格正下方的实盘格 `Yr - 1`。 -/
theorem yr_facts (hg : g.Ok) (hH : HOk g k H) (hm : PM g s mm y) :
    Yr g k y < H ∧ (∀ r, Img g k (Yr g k y - 1) r → r + 1 = y) ∧ 2 ≤ Yr g k y ∧ Yr g k y % 2 = 0 := by
  have hy := hm.yr
  have ye := hm.ye
  have yl := hm.yl
  have hy2 := hm.hy
  have hnb := hH.nb
  have hR := hg.Rpos
  have yc := yr_cases g k y
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases ok_num hg with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · have := hH.kn a; omega
    · have := hH.un a; omega
  · rintro r ⟨_, hr⟩
    omega
  · omega
  · omega

/-- 模式二那一列，白最后一子下在 `Yr - 1`：这一格自己的信息。 -/
theorem yr1_csafe (hg : g.Ok) (hm : PM g s mm y) (hmm : mm < 7) {P : Nat → Prop}
    (hP : ∀ r, MineC (s.h mm) y r → P r) :
    (∀ r, Img g k (Yr g k y - 1) r → P r) ∧
    (Yr g k y - 1 ≤ g.R → ¬ C2 g s mm y mm (Yr g k y - 1)) ∧
    (g.R < Yr g k y - 1 → Yr g k y - 1 < g.R + 4 + 2 * k → XX g mm y ∧ Yr g k y - 1 = g.R + 3 + 2 * k ∧ ¬ C2 g s mm y mm (g.R + 3)) ∧
    (g.R + 4 + 2 * k ≤ Yr g k y - 1 → ¬ C2 g s mm y mm (Yr g k y - 1 - 2 * k)) ∧
    (g.known = true → Yr g k y - 1 < g.T + 2 * k) ∧ (g.known = false → ¬ g.CAP + 2 * k < Yr g k y - 1) ∧
    (1 ≤ k → Yr g k y - 1 = g.R + 2 * k → False) := by
  have hy := hm.yr
  have ye := hm.ye
  have yl := hm.yl
  have hy2 := hm.hy
  have R2 := hg.R2
  have C2' := hg.C2
  have hR := hg.Rpos
  have yc := yr_cases g k y
  have hx : ∀ r, r + 1 = y → ¬ C2 g s mm y mm r := fun r h h2 => h2.2 ⟨rfl, h⟩
  refine ⟨fun r hr => hP r (Or.inr ?_), fun h => hx _ ?_, fun h1 h2 => ⟨⟨hmm, ?_⟩, ?_, hx _ ?_⟩, fun h => hx _ ?_, fun hk => ?_, fun hk => ?_, fun hk => ?_⟩
  · obtain ⟨_, hr⟩ := hr; omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · have := hg.kn hk; omega
  · have := hg.un hk; omega
  · omega

end C4W7.Block
