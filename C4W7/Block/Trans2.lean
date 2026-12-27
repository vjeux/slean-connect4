import C4W7.Block.Trans

/-!
# 逐列转移（二）：走出块、用尽、晚进、块内自由着 (`C4W7.Block.Trans2`)
-/

namespace C4W7.Block

open C4W7

variable {g : BCfg} {k H : Nat} {Bc Bc' : Nat → Nat} {h f m : Nat} {col : List Player} {e fr G0 : Nat}

/-- 白从第 `h` 行往上爬（黑每次应在正上方），第 `last` 行是 `q` 的子：模型列里新添的黑格。 -/
def ClimbB (g : BCfg) (Bc Bc' : Nat → Nat) (h m last : Nat) (q : Player) : Prop :=
  ∀ r, Bc' r = 1 ↔ (Bc r = 1 ∨ (h < r ∧ r < last ∧ (r - h) % 2 = 1 ∧ ¬ (m ≠ 0 ∧ g.R ≤ r ∧ r < g.R + 4)) ∨
    (h ≤ r ∧ r = last ∧ q = .black))

/-- 奇偶尾段（`f = 0/3`）的颜色。 -/
theorem tail_col (M : ColM g k H Bc h f m col e fr G0) (hf : f = 0 ∨ f = 3) :
    (col.length - G0) % 2 = 0 ∧ ∀ y, G0 ≤ y → y < col.length → (cl col y = 2 ↔ (y - G0) % 2 = 1) := by
  rcases M.tail with ⟨_, h1, h2, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact ⟨h1, h2⟩
  · omega
  · omega

/-- 块形参数在“爬过整块”之后的取值。 -/
def topE (g : BCfg) (k h e : Nat) : Nat := if h = g.R then 4 + 2 * k else if h < g.R then 0 else e
def topF (g : BCfg) (k h fr : Nat) : Nat := if h ≤ g.R then 5 + 2 * k else fr

/-- 爬过整块后：块内各格颜色符合新的块形参数。 -/
theorem climb_blk (hg : g.Ok) (M : ColM g k H Bc h f m col e fr G0) (hf : f = 0 ∨ f = 3)
    (hpar : h < g.R → h % 2 = 1)
    {y : Nat} (h1 : g.R ≤ y) (h2 : y < g.R + 4 + 2 * k) (h3 : y < col.length) :
    cl col y = 2 ↔ blkB (topE g k h e) (topF g k h fr) (y - g.R) := by
  obtain ⟨t1, t2⟩ := tail_col M hf
  have R2 := hg.R2
  have hs := shape_num M.shape
  by_cases hG : G0 ≤ y
  · rw [t2 y hG h3]
    unfold topE topF blkB
    clear t2 M
    split
    · rw [ite_eq_left (by omega)]; omega
    · split
      · rw [ite_eq_left (by omega)]; omega
      · rw [ite_eq_right (by omega)]; omega
  · rw [M.blk (by omega) y h1 (by omega) h2]
    unfold topE topF
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- 爬过整块后的列形。 -/
theorem climb_shape (hg : g.Ok) (M : ColM g k H Bc h f m col e fr G0) (hpar : h < g.R → h % 2 = 1)
    {last : Nat} {q : Player} (hB : ClimbB g Bc Bc' h m last q) (h1 : g.R + 4 ≤ last ∨ g.R + 5 ≤ h) (h2 : h ≤ last + 1) :
    Shape g.R k Bc' (last + 1) m (topE g k h e) (topF g k h fr) (last + 1 + 2 * k) := by
  have R2 := hg.R2
  have hs := M.shape
  have hocc := M.occ
  have hB0 : ∀ j, j < 4 → (Bc' (g.R + j) = 1 ↔ (Bc (g.R + j) = 1 ∨ (h < g.R + j ∧ g.R + j ≤ last ∧ (g.R + j - h) % 2 = 1 ∧ ¬ (m ≠ 0)))) := by
    intro j hj; rw [hB (g.R + j)]
    constructor
    · rintro (a | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, _⟩)
      · exact Or.inl a
      · exact Or.inr ⟨a1, by omega, a3, fun h => a4 ⟨h, by omega, by omega⟩⟩
      · omega
    · rintro (a | ⟨a1, a2, a3, a4⟩)
      · exact Or.inl a
      · exact Or.inr (Or.inl ⟨a1, by omega, a3, fun h => a4 h.1⟩)
  unfold Shape at hs ⊢
  refine Or.inr (Or.inr (Or.inr ⟨by omega, rfl, ?_⟩))
  unfold topE topF
  rcases hs with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · left
    by_cases h3 : h = g.R
    · refine ⟨b, Or.inl ⟨by rw [ite_eq_left h3], by rw [ite_eq_left a]⟩, fun j hj => ?_⟩
      rw [hB0 j hj, ite_eq_left h3, ite_eq_left a]
      have := hocc (g.R + j) (by omega)
      unfold blkB; omega
    · refine ⟨b, Or.inr (Or.inl ⟨by rw [ite_eq_right h3, ite_eq_left (by omega)], by rw [ite_eq_left a]⟩), fun j hj => ?_⟩
      rw [hB0 j hj, ite_eq_right h3, ite_eq_left (by omega), ite_eq_left a]
      have := hocc (g.R + j) (by omega)
      have := hpar (by omega)
      unfold blkB; omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rcases c with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2⟩
    · refine Or.inl ⟨c1, Or.inr (Or.inl ⟨c2, c3⟩), fun j hj => ?_⟩
      rw [hB0 j hj]
      by_cases hj0 : j = 0
      · subst hj0; unfold blkB
        constructor
        · intro _; omega
        · intro _; exact Or.inl c4
      · have := hocc (g.R + j) (by omega)
        unfold blkB; omega
    · exact Or.inr c2
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rcases c with ⟨c1, c2, c3, c4, c5⟩ | ⟨c1, c2⟩
    · refine Or.inl ⟨c1, Or.inr (Or.inr ⟨c2, c3⟩), fun j hj => ?_⟩
      rw [hB0 j hj]
      by_cases hj0 : j = 0
      · subst hj0; unfold blkB
        constructor
        · intro _; omega
        · intro _; exact Or.inl c4
      · by_cases hj1 : j = 1
        · subst hj1; unfold blkB
          constructor
          · intro _; omega
          · intro _; exact Or.inl c5
        · have := hocc (g.R + j) (by omega)
          unfold blkB; omega
    · exact Or.inr c2
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rcases c with ⟨c1, c2, c3⟩ | c
    · refine Or.inl ⟨c1, c2, fun j hj => ?_⟩
      rw [hB0 j hj, ← c3 j hj]
      constructor
      · rintro (a1 | a1)
        · exact a1
        · omega
      · intro a1; exact Or.inl a1
    · exact Or.inr c

/-- 爬过整块之后，块下各行的颜色。 -/
theorem climb_base (M : ColM g k H Bc h f m col e fr G0) (hf : f = 0 ∨ f = 3)
    {last : Nat} {q : Player} (hB : ClimbB g Bc Bc' h m last q)
    (h1 : g.R + 4 ≤ last ∨ g.R + 5 ≤ h) (hn : last + 2 * k ≤ col.length)
    {y : Nat} (hy : y < last + 1) (hyR : y < g.R) :
    cl (col ++ [q]) y = 2 ↔ Bc' y = 1 := by
  have hs := shape_num M.shape
  obtain ⟨t1, t2⟩ := tail_col M hf
  have hlo := M.lo
  rw [cl_app_lt (by omega), hB y]
  by_cases hyh : y < h
  · rw [M.base y hyh hyR]
    constructor
    · intro a; exact Or.inl a
    · rintro (a | a | a)
      · exact a
      · omega
      · omega
  · have hGh : G0 = h := by omega
    have hoc := M.occ y (by omega)
    rw [t2 y (by omega) (by omega)]
    clear hB hs t2
    omega

/-- 爬过整块之后，块上各行的颜色。 -/
theorem climb_up (hg : g.Ok) (M : ColM g k H Bc h f m col e fr G0) (hf : f = 0 ∨ f = 3)
    {last : Nat} {q : Player} (hB : ClimbB g Bc Bc' h m last q) (h2 : h ≤ last + 1)
    (hn : last + 2 * k ≤ col.length)
    (hq : last + 2 * k < col.length → h ≤ last → (q = .black ↔ (last - h) % 2 = 1))
    {y : Nat} (y1 : g.R + 4 + 2 * k ≤ y) (y2 : y < last + 1 + 2 * k) :
    cl (col ++ [q]) y = 2 ↔ Bc' (y - 2 * k) = 1 := by
  have hs := shape_num M.shape
  have hp := G0_par hg.R2 M.shape
  have R2 := hg.R2
  have hlo := M.lo
  obtain ⟨t1, t2⟩ := tail_col M hf
  rw [hB (y - 2 * k)]
  by_cases hyh : y < h + 2 * k ∧ g.R + 5 ≤ h
  · rw [cl_app_lt (by clear hB hq t2; omega), M.up hyh.2 y y1 hyh.1]
    constructor
    · intro a; exact Or.inl a
    · rintro (a | a | a)
      · exact a
      · clear hB hq t2; omega
      · clear hB hq t2; omega
  · have hyG : G0 ≤ y ∧ h ≤ y - 2 * k ∧ (y - G0) % 2 = (y - 2 * k - h) % 2 := by
      clear t2 hB hq; omega
    have hoc := M.occ (y - 2 * k) hyG.2.1
    clear hs hp
    by_cases hyl : y - 2 * k = last
    · have hql : cl (col ++ [q]) y = 2 ↔ q = .black := by
        by_cases hyn : y = col.length
        · rw [cl_app_eq hyn]; cases q <;> simp [pcode]
        · rw [cl_app_lt (by clear hB hq t2; omega), t2 y hyG.1 (by clear hB hq t2; omega), hyG.2.2, hyl]
          exact (hq (by clear hB hq t2; omega) (by clear hB hq t2; omega)).symm
      rw [hql]
      constructor
      · intro a; exact Or.inr (Or.inr ⟨hyG.2.1, hyl, a⟩)
      · rintro (a | a | a)
        · exact absurd a hoc
        · clear hB hq t2 hql; omega
        · exact a.2.2
    · rw [cl_app_lt (by clear hB hq t2; omega), t2 y hyG.1 (by clear hB hq t2; omega)]
      clear hB hq t2
      omega

/-- 爬过整块之后的匹配（不含尾段）：`n` 是新列高，`q` 是最后一子的颜色。 -/
theorem climb_core (hg : g.Ok) (M : ColM g k H Bc h f m col e fr G0) (hf : f = 0 ∨ f = 3)
    (hpar : h < g.R → h % 2 = 1) {last f' : Nat} {q : Player}
    (hB : ClimbB g Bc Bc' h m last q) (h1 : g.R + 4 ≤ last ∨ g.R + 5 ≤ h) (h2 : h ≤ last + 1)
    (hT : if g.known then last + 1 ≤ g.T else last ≤ g.CAP ∧ (last = g.CAP → Bc' g.CAP = 1))
    (hn : last + 2 * k ≤ col.length) (hl : col.length < H)
    (hq : last + 2 * k < col.length → h ≤ last → (q = .black ↔ (last - h) % 2 = 1))
    (hup1 : m = 1 → f' ≠ 1 → Bc' (g.R + 4) = 1)
    (hnf : g.free = false → h ≤ g.R ∨ fr = 5 + 2 * k)
    (ht : Tail g k H (last + 1) f' (last + 1 + 2 * k) (col.length + 1) (cl (col ++ [q]))) :
    ColM g k H Bc' (last + 1) f' m (col ++ [q]) (topE g k h e) (topF g k h fr) (last + 1 + 2 * k) := by
  have hL : (col ++ [q]).length = col.length + 1 := len_app
  have hs := shape_num M.shape
  have R2 := hg.R2
  have hocc := M.occ
  have hlo := M.lo
  have hny : ∀ y, y < g.R + 4 + 2 * k → y < col.length := by
    clear hB hT hq hup1 hnf ht hocc; omega
  refine ⟨climb_shape hg M hpar hB h1 h2, ?_, ?_, ?_, fun a _ c => hup1 a c, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr h9
    rcases (hB r).mp h9 with a | a | a
    · exact hocc r (by omega) a
    · omega
    · omega
  · intro hm j hj h9
    rcases (hB _).mp h9 with a | a | a
    · exact M.mx hm j hj a
    · exact a.2.2.2 ⟨hm, by omega, by omega⟩
    · clear hB hT hq hup1 hnf ht hocc; omega
  · rcases ok_num hg with ⟨a, _⟩ | ⟨a, _⟩
    · rw [a] at hT ⊢; simpa using hT
    · rw [a] at hT ⊢
      simp only [Bool.false_eq_true, ite_false] at hT ⊢
      exact ⟨by omega, fun h => hT.2 (by omega)⟩
  · rw [hL]; clear hB hT hq hup1 hnf ht hocc; omega
  · rw [hL]; exact hl
  · intro y hy hyR; exact climb_base M hf hB h1 hn hy hyR
  · intro _ y y1 y2 y3
    rw [cl_app_lt (hny y y3)]
    exact climb_blk hg M hf hpar y1 y3 (hny y y3)
  · intro _ y y1 y2; exact climb_up hg M hf hB h2 hn hq y1 y2
  · rw [hL]; exact ht
  · intro hfr
    refine ⟨by omega, fun _ => ?_⟩
    unfold topF
    split
    · rfl
    · have := hnf hfr; omega

end C4W7.Block
