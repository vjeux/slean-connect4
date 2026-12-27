import C4W7.Block.BlockFolding

/-!
# 黑线、毒格、立即胜，以及白子落下后不成四 (`C4W7.Block.Lines`)

黑的致胜格有三种来源：
* `low`：四格都在第 `R+3` 行以下（含），实盘原行；
* `up`：实盘整条上移 `2k`；
* `mid`：四格都在块内，经过一列“混合”列，实盘整条上移一个偶数 `σ ≤ 2k`。
-/

namespace C4W7.Block

open C4W7

/-! ## 四连 -/

def Four (A : Nat → Nat → Prop) : Prop :=
  (∃ c r, c < 7 ∧ ∀ i, i < 4 → A c (r + i)) ∨
  (∃ d c r, c < 4 ∧ ∀ i, i < 4 → A (c + i) (rowOf d r i))

theorem Four.mono {A A' : Nat → Nat → Prop} (h : ∀ c r, c < 7 → A c r → A' c r) (hf : Four A) : Four A' := by
  rcases hf with ⟨c, r, hc, h1⟩ | ⟨d, c, r, hc, h1⟩
  · exact Or.inl ⟨c, r, hc, fun i hi => h _ _ hc (h1 i hi)⟩
  · exact Or.inr ⟨d, c, r, hc, fun i hi => h _ _ (by omega) (h1 i hi)⟩

/-- 整条上移 `a` 行后都是 `p` 的子 ⇒ 实盘四连。 -/
theorem Four.real {H : Nat} {b : Board} {p : Player} (hv : Valid H b) {A : Nat → Nat → Prop} (a : Nat)
    (h : ∀ c r, c < 7 → A c r → cl (colN b c) (r + a) = pcode (some p)) (hf : Four A) : HasFour H b p := by
  rcases hf with ⟨c, r, hc, h1⟩ | ⟨d, c, r, hc, h1⟩
  · refine Or.inl ⟨(c : Int), ((r + a : Nat) : Int), fun i => ?_⟩
    have h2 := (cell_iff hv).mpr (h _ _ hc (h1 i.val i.isLt))
    have e1 : (c : Int) = (c : Int) + (i : Int) * 0 := by omega
    have e2 : ((r + i.val + a : Nat) : Int) = ((r + a : Nat) : Int) + (i : Int) * 1 := by omega
    rw [← e1, ← e2]; exact h2
  · refine flat_mk hv (d := d) (c := c) (r := r + a) fun i hi => ?_
    rw [rowOf_add a hi]
    exact h _ _ (by omega) (h1 i hi)

theorem four_of_real {H : Nat} {b : Board} {p : Player} (hv : Valid H b) (h : HasFour H b p) :
    Four (fun c r => cl (colN b c) r = pcode (some p)) := by
  rcases hasFour_cases hv h with ⟨c, r, hc, h1⟩ | ⟨d, c, r, hc, h1⟩
  · exact Or.inl ⟨c, r, hc, h1⟩
  · exact Or.inr ⟨d, c, r, hc, h1⟩

/-! ## 黑子集合的三种来源（逐列） -/

def Early (g : BCfg) (Bc : Nat → Nat) (h r : Nat) : Prop :=
  g.free = true ∧ h = g.R + 2 ∧ Bc g.R = 1 ∧ Bc (g.R + 1) = 1 ∧ r = g.R + 1

def BLc (g : BCfg) (Bc : Nat → Nat) (m r : Nat) : Prop :=
  (Bc r = 1 ∧ r ≤ g.R + 3) ∨ ((m = 1 ∨ m = 3) ∧ r = g.R + 1) ∨ (m = 2 ∧ (r = g.R ∨ r = g.R + 2))

def BUc (g : BCfg) (Bc : Nat → Nat) (h m r : Nat) : Prop :=
  (Bc r = 1 ∧ g.R + 1 ≤ r ∧ ¬ Early g Bc h r) ∨
  (g.R + 5 ≤ h ∧ ((m = 1 ∧ r = g.R + 2) ∨ (2 ≤ m ∧ r = g.R + 3)))

/-- 块内线：已过块的 `mix = 0` 列（`twoBlack` 列去掉第一格）。 -/
def BPc (g : BCfg) (Bc : Nat → Nat) (h r : Nat) : Prop :=
  g.R + 5 ≤ h ∧ Bc r = 1 ∧ g.R ≤ r ∧ r < g.R + 4 ∧
    ¬ (g.free = true ∧ Bc g.R = 1 ∧ Bc (g.R + 1) = 1 ∧ r = g.R)

/-- 块内线：混合列自己贡献的格。 -/
def BXc (g : BCfg) (m r : Nat) : Prop :=
  (m = 1 ∧ r = g.R + 2) ∨ (m = 2 ∧ (r = g.R + 2 ∨ r = g.R + 3))

section ColReal
variable {g : BCfg} {k H : Nat} {Bc : Nat → Nat} {h f m : Nat} {col : List Player} {e fr G0 : Nat}

theorem bl_real (M : ColM g k H Bc h f m col e fr G0) {r : Nat} (hb : BLc g Bc m r) : cl col r = 2 := by
  have hs := M.shape
  rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 : r < h := Nat.lt_of_not_le fun h => M.occ _ h h1
    by_cases h4 : r < g.R
    · exact (M.base r h3 h4).mpr h1
    · have hm : m = 0 := by
        refine Classical.byContradiction fun hm => M.mx hm (r - g.R) (by omega) ?_
        have e : g.R + (r - g.R) = r := by omega
        rw [e]; exact h1
      have hb : g.R < h ∧ r < G0 ∧ blkB e fr (r - g.R) := by
        unfold Shape at hs
        rcases hs with a | ⟨a, b, c | c⟩ | ⟨a, b, c | c⟩ | ⟨a, b, ⟨_, _, c⟩ | c⟩
        · omega
        · unfold blkB; omega
        · omega
        · unfold blkB; omega
        · omega
        · refine ⟨by omega, by omega, (c (r - g.R) (by omega)).mp ?_⟩
          have e : g.R + (r - g.R) = r := by omega
          rw [e]; exact h1
        · unfold MixPar at c; omega
      exact (M.blk hb.1 r (by omega) hb.2.1 (by omega)).mpr hb.2.2
  · subst h2
    have hb : g.R < h ∧ g.R + 1 < G0 ∧ blkB e fr 1 := by
      unfold Shape MixPar at hs; unfold blkB
      clear M; omega
    refine (M.blk hb.1 _ (by omega) hb.2.1 (by omega)).mpr ?_
    have e : g.R + 1 - g.R = 1 := by omega
    rw [e]; exact hb.2.2
  · have hb : g.R < h ∧ r < G0 ∧ blkB e fr (r - g.R) := by
      unfold Shape MixPar at hs; unfold blkB
      clear M; omega
    exact (M.blk hb.1 r (by omega) hb.2.1 (by omega)).mpr hb.2.2

theorem bu_real (M : ColM g k H Bc h f m col e fr G0) {r : Nat} (hb : BUc g Bc h m r) :
    cl col (r + 2 * k) = 2 := by
  have hs := M.shape
  rcases hb with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · have h4 : r < h := Nat.lt_of_not_le fun h => M.occ _ h h1
    by_cases h5 : g.R + 5 ≤ h
    · by_cases h6 : g.R + 4 ≤ r
      · rw [M.up h5 _ (by omega) (by omega)]
        have e : r + 2 * k - 2 * k = r := by omega
        rw [e]; exact h1
      · have hm : m = 0 := by
          refine Classical.byContradiction fun hm => M.mx hm (r - g.R) (by omega) ?_
          have e : g.R + (r - g.R) = r := by omega
          rw [e]; exact h1
        have hp := passed_blk hs h5 hm (j := r - g.R) (by omega)
        have e : g.R + (r - g.R) = r := by omega
        rw [e] at hp
        have h7 := (hp.2 (by omega)).mp (hp.1.mp h1)
        have hG : G0 = h + 2 * k := by rcases shape_num hs with a | a | a | a <;> omega
        refine (M.blk (by omega) _ (by omega) (by omega) (by omega)).mpr ?_
        have e2 : r + 2 * k - g.R = r - g.R + 2 * k := by omega
        rw [e2]; exact h7
    · exfalso
      have h6 : h = g.R + 2 ∧ r = g.R + 1 := by
        rcases shape_num hs with a | a | a | a <;> omega
      obtain ⟨h6, rfl⟩ := h6
      by_cases hf : g.free = true
      · have hm : m = 0 := Classical.byContradiction fun hm => M.mx hm 1 (by omega) h1
        refine h3 ⟨hf, h6, ?_, h1, rfl⟩
        unfold Shape at hs
        rcases hs with a | a | ⟨_, _, a | a⟩ | a
        · omega
        · omega
        · exact a.2.2.2.1
        · omega
        · omega
      · have := (M.nf (by simpa using hf)).1; omega
  · have hG : G0 = h + 2 * k := by rcases shape_num hs with a | a | a | a <;> omega
    have hb : blkB e fr (r + 2 * k - g.R) ∧ g.R ≤ r ∧ r < g.R + 4 := by
      unfold Shape MixPar at hs; unfold blkB
      clear M; omega
    exact (M.blk (by omega) _ (by omega) (by omega) (by omega)).mpr hb.1

theorem bp_real (M : ColM g k H Bc h f m col e fr G0) {r s : Nat} (hs2 : s % 2 = 0) (hsk : s ≤ 2 * k)
    (hb : BPc g Bc h r) : cl col (r + s) = 2 := by
  have hs := M.shape
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  have hm : m = 0 := by
    refine Classical.byContradiction fun hm => M.mx hm (r - g.R) (by omega) ?_
    have e : g.R + (r - g.R) = r := by omega
    rw [e]; exact h2
  have hG : G0 = h + 2 * k := by rcases shape_num hs with a | a | a | a <;> omega
  have hnf := M.nf
  have hr0 : r = g.R → Bc (g.R + 1) = 1 → g.free = false := by
    intro e1 e2
    refine Bool.eq_false_iff.mpr fun e3 => h5 ⟨e3, e1 ▸ h2, e2, e1⟩
  have hb : blkB e fr (r + s - g.R) := by
    unfold Shape at hs
    rcases hs with a | a | a | ⟨_, _, ⟨_, c1, c2⟩ | c⟩
    · omega
    · omega
    · omega
    · have c3 := (c2 (r - g.R) (by omega)).mp (by
        have e : g.R + (r - g.R) = r := by omega
        rw [e]; exact h2)
      rcases c1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · unfold blkB at c3 ⊢; omega
      · unfold blkB at c3 ⊢; omega
      · by_cases e1 : r = g.R
        · have := (hnf (hr0 e1 ((c2 1 (by omega)).mpr (by unfold blkB; omega)))).2 (by omega)
          omega
        · unfold blkB at c3 ⊢; omega
    · unfold MixPar at c; omega
  exact (M.blk (by omega) _ (by omega) (by omega) (by omega)).mpr hb

/-- 混合列的块内位移。 -/
theorem bx_real (M : ColM g k H Bc h f m col e fr G0) (hm : m = 1 ∨ m = 2) :
    ∃ s, s % 2 = 0 ∧ s ≤ 2 * k ∧ ∀ r, BXc g m r → cl col (r + s) = 2 := by
  have hs := M.shape
  have hn : MixPar k m e fr ∧ g.R < h ∧ g.R + 1 ≤ G0 ∧ (m = 1 → g.R + e + 1 ≤ G0) ∧ (m = 2 → g.R + fr + 1 ≤ G0) := by
    unfold Shape at hs
    rcases hs with a | ⟨a, b, c | ⟨c, d⟩⟩ | ⟨a, b, c | ⟨c, d⟩⟩ | ⟨a, b, c | d⟩
    · omega
    · omega
    · refine ⟨d, ?_⟩; omega
    · omega
    · refine ⟨d, ?_⟩; omega
    · omega
    · refine ⟨d, ?_⟩; unfold MixPar at d; omega
  obtain ⟨hp, h1, h2, h3, h4⟩ := hn
  refine ⟨if m = 1 then e - 2 else fr - 3, ?_, ?_, ?_⟩
  · unfold MixPar at hp; split <;> omega
  · unfold MixPar at hp; split <;> omega
  · intro r hr
    have hb : g.R ≤ r + (if m = 1 then e - 2 else fr - 3) ∧ r + (if m = 1 then e - 2 else fr - 3) < G0 ∧
        r + (if m = 1 then e - 2 else fr - 3) < g.R + 4 + 2 * k ∧
        blkB e fr (r + (if m = 1 then e - 2 else fr - 3) - g.R) := by
      unfold MixPar at hp; unfold BXc at hr; unfold blkB
      clear M hs
      split <;> omega
    exact (M.blk h1 _ hb.1 hb.2.1 hb.2.2.1).mpr hb.2.2.2

end ColReal

/-! ## 整盘 -/

/-- 逐列展开的匹配数据。 -/
structure MData (g : BCfg) (k H : Nat) (s : ASt) (b : Board) (e fr G0 : Nat → Nat) : Prop where
  col : ∀ c, c < 7 → ColM g k H (s.B c) (s.h c) (s.f c) (s.m c) (colN b c) (e c) (fr c) (G0 c)

theorem Matches.data {g : BCfg} {k H : Nat} {s : ASt} {b : Board} (hM : Matches g k H s b) :
    ∃ e fr G0, MData g k H s b e fr G0 := by
  have : ∀ c, ∃ e fr G0, c < 7 → ColM g k H (s.B c) (s.h c) (s.f c) (s.m c) (colN b c) e fr G0 := by
    intro c
    by_cases hc : c < 7
    · obtain ⟨e, fr, G0, h⟩ := hM c hc; exact ⟨e, fr, G0, fun _ => h⟩
    · exact ⟨0, 0, 0, fun h => absurd h hc⟩
  refine ⟨fun c => Classical.choose (this c), fun c => Classical.choose (Classical.choose_spec (this c)),
    fun c => Classical.choose (Classical.choose_spec (Classical.choose_spec (this c))), ⟨fun c hc => ?_⟩⟩
  exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (this c))) hc

theorem MData.valid {g : BCfg} {k H : Nat} {s : ASt} {b : Board} {e fr G0 : Nat → Nat}
    (D : MData g k H s b e fr G0) : Valid H b := by
  intro c
  have := (D.col c.val c.isLt).hi
  rw [colN_fin] at this; exact this

/-- 模型盘上的黑四连（按来源 `low` / `up`）。 -/
def BadB (g : BCfg) (s : ASt) : Prop :=
  Four (fun c r => BLc g (s.B c) (s.m c) r) ∨ Four (fun c r => BUc g (s.B c) (s.h c) (s.m c) r)

theorem badB_real {g : BCfg} {k H : Nat} {s : ASt} {b : Board} {e fr G0 : Nat → Nat}
    (D : MData g k H s b e fr G0) (h : BadB g s) : HasFour H b .black := by
  rcases h with h | h
  · exact h.real D.valid 0 fun c r hc hb => bl_real (D.col c hc) hb
  · exact h.real D.valid (2 * k) fun c r hc hb => bu_real (D.col c hc) hb

def Cell (c r c' r' : Nat) : Prop := c' = c ∧ r' = r

def LowW (g : BCfg) (s : ASt) (c r : Nat) : Prop :=
  Four fun c' r' => BLc g (s.B c') (s.m c') r' ∨ Cell c r c' r'
def UpW (g : BCfg) (s : ASt) (c r : Nat) : Prop :=
  Four fun c' r' => BUc g (s.B c') (s.h c') (s.m c') r' ∨ Cell c r c' r'
def MidW (g : BCfg) (s : ASt) (c r : Nat) : Prop :=
  ∃ mc, mc < 7 ∧ (s.m mc = 1 ∨ s.m mc = 2) ∧
    Four fun c' r' => BPc g (s.B c') (s.h c') r' ∨ (c' = mc ∧ BXc g (s.m mc) r') ∨ Cell c r c' r'

/-- 黑的致胜格。 -/
def BW (g : BCfg) (s : ASt) (c r : Nat) : Prop :=
  (r ≤ g.R + 3 ∧ LowW g s c r) ∨ UpW g s c r ∨ (g.R ≤ r ∧ r < g.R + 4 ∧ MidW g s c r) ∨ BadB g s

/-- 实盘列 `b'` 在 `b` 上加了黑子。 -/
def ExtB (b b' : Board) : Prop := ∀ c r, cl (colN b c) r = 2 → cl (colN b' c) r = 2

/-- 致胜格在实盘上的行，以及占到它就成四。 -/
theorem bw_real {g : BCfg} {k H : Nat} {s : ASt} {b : Board} {e fr G0 : Nat → Nat}
    (D : MData g k H s b e fr G0) {c r : Nat} (h : BW g s c r) (hnb : ¬ HasFour H b .black) :
    ∃ y, ((r ≤ g.R + 3 ∧ y = r) ∨ y = r + 2 * k ∨
          (g.R ≤ r ∧ r < g.R + 4 ∧ ∃ σ, σ % 2 = 0 ∧ σ ≤ 2 * k ∧ y = r + σ)) ∧
      ∀ b', Valid H b' → ExtB b b' → cl (colN b' c) y = 2 → HasFour H b' .black := by
  rcases h with ⟨h1, h⟩ | h | ⟨h1, h2, mc, h3, h4, h⟩ | h
  · refine ⟨r, Or.inl ⟨h1, rfl⟩, fun b' hv hE hy => h.real hv 0 fun c' r' hc' hb => ?_⟩
    rcases hb with hb | ⟨rfl, rfl⟩
    · exact hE _ _ (bl_real (D.col c' hc') hb)
    · exact hy
  · refine ⟨r + 2 * k, Or.inr (Or.inl rfl), fun b' hv hE hy => h.real hv (2 * k) fun c' r' hc' hb => ?_⟩
    rcases hb with hb | ⟨rfl, rfl⟩
    · exact hE _ _ (bu_real (D.col c' hc') hb)
    · exact hy
  · obtain ⟨σ, s1, s2, s3⟩ := bx_real (D.col mc h3) h4
    refine ⟨r + σ, Or.inr (Or.inr ⟨h1, h2, σ, s1, s2, rfl⟩), fun b' hv hE hy =>
      h.real hv σ fun c' r' hc' hb => ?_⟩
    rcases hb with hb | ⟨rfl, hb⟩ | ⟨rfl, rfl⟩
    · exact hE _ _ (bp_real (D.col c' hc') s1 s2 hb)
    · exact hE _ _ (s3 _ hb)
    · exact hy
  · exact absurd (badB_real D h) hnb

theorem lw_real {g : BCfg} {k H : Nat} {s : ASt} {b : Board} {e fr G0 : Nat → Nat}
    (D : MData g k H s b e fr G0) {c r : Nat} (h : LowW g s c r) :
    ∀ b', Valid H b' → ExtB b b' → cl (colN b' c) r = 2 → HasFour H b' .black := by
  intro b' hv hE hy
  refine h.real hv 0 fun c' r' hc' hb => ?_
  rcases hb with hb | ⟨rfl, rfl⟩
  · exact hE _ _ (bl_real (D.col c' hc') hb)
  · exact hy

/-- 毒格应满足的条件（检查器对见证的核查）。`pa` 总值，`pl` 块下端的值，`0` 表示没有。 -/
structure PoiOK (g : BCfg) (s : ASt) (c pa pl : Nat) : Prop where
  a : pa ≠ 0 → s.h c < pa ∧ pa % 2 ≠ s.h c % 2 ∧ pa < g.LOW ∧ (s.f c = 0 ∨ s.f c = 3) ∧
        ¬ (s.m c ≠ 0 ∧ g.R ≤ pa ∧ pa < g.R + 4) ∧ BW g s c pa
  l : pl ≠ 0 → pa ≠ 0 ∧ s.h c < pl ∧ pl % 2 ≠ s.h c % 2 ∧ ¬ (s.m c ≠ 0 ∧ g.R ≤ pl ∧ pl < g.R + 4) ∧
        (pa < g.R + 4 → pl ≤ g.R + 3 ∧ (LowW g s c pl ∨ BadB g s))

/-- 尾段里与 `h` 异奇偶的格，只要在列内就是黑子。 -/
theorem tail_black {g : BCfg} {k H : Nat} {Bc : Nat → Nat} {h f m : Nat} {col : List Player} {e fr G0 : Nat}
    (hg : g.Ok) (M : ColM g k H Bc h f m col e fr G0) {pa y : Nat} (hf : f = 0 ∨ f = 3)
    (h1 : h < pa) (h2 : pa % 2 ≠ h % 2) (h3 : ¬ (m ≠ 0 ∧ g.R ≤ pa ∧ pa < g.R + 4))
    (hy : (pa ≤ g.R + 3 ∧ y = pa) ∨ y = pa + 2 * k ∨
          (g.R ≤ pa ∧ pa < g.R + 4 ∧ ∃ σ, σ % 2 = 0 ∧ σ ≤ 2 * k ∧ y = pa + σ))
    (hyn : y < col.length) : cl col y = 2 := by
  have hp := G0_par hg.R2 M.shape
  have hG : G0 ≤ y ∧ y % 2 = pa % 2 := by
    have R2 := hg.R2
    rcases shape_num M.shape with a | a | a | a
    all_goals
      rcases hy with ⟨_, rfl⟩ | rfl | ⟨_, _, σ, _, _, rfl⟩ <;> refine ⟨?_, ?_⟩ <;> omega
  clear hy h3
  rcases M.tail with ⟨_, _, ht, _⟩ | ⟨hf', _⟩ | ⟨hf', _⟩
  · exact (ht y hG.1 hyn).mpr (by omega)
  · omega
  · omega

theorem poiL_of {g : BCfg} {k H : Nat} {s : ASt} {b : Board} {e fr G0 : Nat → Nat} (hg : g.Ok)
    (D : MData g k H s b e fr G0) (hnb : ¬ HasFour H b .black) {c pa pl : Nat} (hc : c < 7)
    (hP : PoiOK g s c pa pl) : PoiL g k pa pl (s.h c) (s.f c) (s.m c) (colN b c).length := by
  have M := D.col c hc
  have hE : ExtB b b := fun _ _ h => h
  refine ⟨fun h0 => ?_, fun h0 h1 => ?_, fun h0 => ?_, fun h0 => ?_⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hP.a h0
    obtain ⟨y, hy, hw⟩ := bw_real D a6 hnb
    refine Classical.byContradiction fun hlt => hnb (hw b D.valid hE ?_)
    refine tail_black hg M a4 a1 a2 a5 hy ?_
    rcases hy with ⟨_, rfl⟩ | rfl | ⟨_, _, σ, _, _, rfl⟩ <;> omega
  · obtain ⟨hpa, l1, l2, l3, l4⟩ := hP.l h0
    obtain ⟨l4, l5⟩ := l4 h1
    rcases l5 with l5 | l5
    · refine Classical.byContradiction fun hlt => hnb (lw_real D l5 b D.valid hE ?_)
      exact tail_black hg M (hP.a hpa).2.2.2.1 l1 l2 l3 (Or.inl ⟨l4, rfl⟩) (by omega)
    · exact absurd (badB_real D l5) hnb
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hP.a h0
    exact ⟨a1, a2, a3, a4, a5⟩
  · obtain ⟨_, l1, l2, l3, _⟩ := hP.l h0
    exact ⟨l1, l2, l3⟩

end C4W7.Block
