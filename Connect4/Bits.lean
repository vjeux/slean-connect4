import Connect4.Determinacy

/-!
# Boards as numbers

A set of cells is a number: the cell in column `c`, row `r` is bit `c * (h + 1) + r`. So a column takes
`h + 1` bits, one more than it has cells, which keeps lines from running over into the next column.

Lean's kernel computes with such numbers quickly. This file defines the few operations that the checker
needs and proves what they mean on a board.
-/

namespace Connect4

/-! The kernel has to unfold `x &&& y` to `Nat.land x y` before it can compute, so the checker uses the
functions themselves. -/

local infixl:60 " &. " => Nat.land
local infixl:55 " |. " => Nat.lor
local infixl:58 " ^. " => Nat.xor
local infixl:75 " <<. " => Nat.shiftLeft
local infixl:75 " >>. " => Nat.shiftRight

theorem land_eq (x y : Nat) : x &. y = x &&& y := rfl
theorem lor_eq (x y : Nat) : x |. y = x ||| y := rfl
theorem xor_eq (x y : Nat) : x ^. y = x ^^^ y := rfl
theorem shl_eq (x y : Nat) : x <<. y = x <<< y := rfl
theorem shr_eq (x y : Nat) : x >>. y = x >>> y := rfl

/-- Four bits of `x`, each `d` after the one before. -/
def hit (d x : Nat) : Bool :=
  Bool.not (Nat.beq (x &. (x >>. d) &. ((x &. (x >>. d)) >>. (Nat.add d d))) 0)

/-- Is there a line of four in `x`? The four numbers are the distances between neighbours on a line:
on top of each other, side by side, diagonally up and diagonally down. -/
def four (h x : Nat) : Bool :=
  Bool.or (hit 1 x) (Bool.or (hit (Nat.add h 1) x) (Bool.or (hit (Nat.add h 2) x) (hit h x)))

/-- The cells that would complete a line in direction `d`. -/
def completes (d x : Nat) : Nat :=
  ((x >>. d) &. (x >>. Nat.mul 2 d) &. ((x >>. Nat.mul 3 d) |. (x <<. d))) |.
  ((x <<. d) &. (x <<. Nat.mul 2 d) &. ((x <<. Nat.mul 3 d) |. (x >>. d)))

/-- The cells that would complete a line of four. -/
def winning (h x : Nat) : Nat :=
  completes 1 x |. completes (Nat.add h 1) x |. completes (Nat.add h 2) x |. completes h x

theorem ne_zero_iff {x : Nat} : x ≠ 0 ↔ ∃ i, x.testBit i = true := by
  constructor
  · exact Nat.exists_testBit_of_ne_zero
  · intro ⟨i, hi⟩ h
    simp [h] at hi

theorem hit_iff {d x : Nat} : hit d x = true ↔ ∃ i, x.testBit i = true ∧ x.testBit (i + d) = true ∧
    x.testBit (i + 2 * d) = true ∧ x.testBit (i + 3 * d) = true := by
  have : hit d x = true ↔ x &&& (x >>> d) &&& ((x &&& (x >>> d)) >>> (d + d)) ≠ 0 := by
    rw [hit, Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq]
    exact Iff.rfl
  rw [this, ne_zero_iff]
  constructor
  · intro ⟨i, hi⟩
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true] at hi
    refine ⟨i, hi.1.1, ?_, ?_, ?_⟩
    · rw [Nat.add_comm]; exact hi.1.2
    · rw [show i + 2 * d = d + d + i by omega]; exact hi.2.1
    · rw [show i + 3 * d = d + (d + d + i) by omega]; exact hi.2.2
  · intro ⟨i, h0, h1, h2, h3⟩
    refine ⟨i, ?_⟩
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
    refine ⟨⟨h0, ?_⟩, ?_, ?_⟩
    · rw [Nat.add_comm]; exact h1
    · rw [show d + d + i = i + 2 * d by omega]; exact h2
    · rw [show d + (d + d + i) = i + 3 * d by omega]; exact h3

/-- A distance between neighbours on a line. -/
def IsStep (h d : Nat) : Prop := d = 1 ∨ d = h + 1 ∨ d = h + 2 ∨ d = h

theorem four_iff {h x : Nat} : four h x = true ↔ ∃ d i, IsStep h d ∧ x.testBit i = true ∧
    x.testBit (i + d) = true ∧ x.testBit (i + 2 * d) = true ∧ x.testBit (i + 3 * d) = true := by
  have : four h x = true ↔ hit 1 x = true ∨ hit (h + 1) x = true ∨ hit (h + 2) x = true ∨
      hit h x = true := by
    simp [four, Bool.or_eq_true]
  rw [this]
  simp only [hit_iff, IsStep]
  constructor
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩)
    · exact ⟨_, i, .inl rfl, hi⟩
    · exact ⟨_, i, .inr (.inl rfl), hi⟩
    · exact ⟨_, i, .inr (.inr (.inl rfl)), hi⟩
    · exact ⟨_, i, .inr (.inr (.inr rfl)), hi⟩
  · rintro ⟨d, i, rfl | rfl | rfl | rfl, hi⟩
    · exact .inl ⟨i, hi⟩
    · exact .inr (.inl ⟨i, hi⟩)
    · exact .inr (.inr (.inl ⟨i, hi⟩))
    · exact .inr (.inr (.inr ⟨i, hi⟩))

/-- `x` is a subset of `y`. -/
def Sub (x y : Nat) : Prop := ∀ i, x.testBit i = true → y.testBit i = true

theorem four_mono {h x y : Nat} (hxy : Sub x y) (hx : four h x = true) : four h y = true := by
  rw [four_iff] at *
  obtain ⟨d, i, hd, h0, h1, h2, h3⟩ := hx
  exact ⟨d, i, hd, hxy _ h0, hxy _ h1, hxy _ h2, hxy _ h3⟩

theorem completes_iff {d x i : Nat} : (completes d x).testBit i = true ↔
    (x.testBit (i + d) = true ∧ x.testBit (i + 2 * d) = true ∧ x.testBit (i + 3 * d) = true) ∨
    (d ≤ i ∧ x.testBit (i - d) = true ∧ x.testBit (i + d) = true ∧ x.testBit (i + 2 * d) = true) ∨
    (2 * d ≤ i ∧ x.testBit (i - 2 * d) = true ∧ x.testBit (i - d) = true ∧
      x.testBit (i + d) = true) ∨
    (3 * d ≤ i ∧ x.testBit (i - 3 * d) = true ∧ x.testBit (i - 2 * d) = true ∧
      x.testBit (i - d) = true) := by
  simp only [completes, land_eq, lor_eq, shl_eq, shr_eq, Nat.mul_eq, Nat.testBit_or, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, ge_iff_le, Nat.add_comm _ i]
  constructor
  · rintro (⟨⟨h1, h2⟩, h3 | h3⟩ | ⟨⟨h1, h2⟩, h3 | h3⟩)
    · exact .inl ⟨h1, h2, h3⟩
    · exact .inr (.inl ⟨h3.1, h3.2, h1, h2⟩)
    · exact .inr (.inr (.inr ⟨h3.1, h3.2, h2.2, h1.2⟩))
    · exact .inr (.inr (.inl ⟨h2.1, h2.2, h1.2, h3⟩))
  · rintro (⟨h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩)
    · exact .inl ⟨⟨h1, h2⟩, .inl h3⟩
    · exact .inl ⟨⟨h2, h3⟩, .inr ⟨h0, h1⟩⟩
    · exact .inr ⟨⟨⟨by omega, h2⟩, ⟨h0, h1⟩⟩, .inr h3⟩
    · exact .inr ⟨⟨⟨by omega, h3⟩, ⟨by omega, h2⟩⟩, .inl ⟨h0, h1⟩⟩

theorem winning_iff {h x i : Nat} : (winning h x).testBit i = true ↔
    ∃ d, IsStep h d ∧ (completes d x).testBit i = true := by
  simp only [winning, lor_eq, Nat.testBit_or, Bool.or_eq_true, IsStep]
  constructor
  · rintro (((h | h) | h) | h)
    · exact ⟨_, .inl rfl, h⟩
    · exact ⟨_, .inr (.inl rfl), h⟩
    · exact ⟨_, .inr (.inr (.inl rfl)), h⟩
    · exact ⟨_, .inr (.inr (.inr rfl)), h⟩
  · rintro ⟨d, rfl | rfl | rfl | rfl, h⟩
    · exact .inl (.inl (.inl h))
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr h)
    · exact .inr h

/-- A disc on a winning cell completes a line of four. -/
theorem four_of_winning {h x y i : Nat} (hi : (winning h x).testBit i = true) (hxy : Sub x y)
    (hy : y.testBit i = true) : four h y = true := by
  obtain ⟨d, hd, hc⟩ := winning_iff.1 hi
  rw [four_iff]
  rcases completes_iff.1 hc with ⟨h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  · exact ⟨d, i, hd, hy, hxy _ h1, hxy _ h2, hxy _ h3⟩
  · refine ⟨d, i - d, hd, hxy _ h1, ?_, ?_, ?_⟩
    · rw [show i - d + d = i by omega]; exact hy
    · rw [show i - d + 2 * d = i + d by omega]; exact hxy _ h2
    · rw [show i - d + 3 * d = i + 2 * d by omega]; exact hxy _ h3
  · refine ⟨d, i - 2 * d, hd, hxy _ h1, ?_, ?_, ?_⟩
    · rw [show i - 2 * d + d = i - d by omega]; exact hxy _ h2
    · rw [show i - 2 * d + 2 * d = i by omega]; exact hy
    · rw [show i - 2 * d + 3 * d = i + d by omega]; exact hxy _ h3
  · refine ⟨d, i - 3 * d, hd, hxy _ h1, ?_, ?_, ?_⟩
    · rw [show i - 3 * d + d = i - 2 * d by omega]; exact hxy _ h2
    · rw [show i - 3 * d + 2 * d = i - d by omega]; exact hxy _ h3
    · rw [show i - 3 * d + 3 * d = i by omega]; exact hy

/-- A disc that completes a line of four was put on a winning cell. -/
theorem winning_of_four {h x y i : Nat} (hh : 0 < h) (hx : four h x = false) (hy : four h y = true)
    (hxy : ∀ j, y.testBit j = true → j = i ∨ x.testBit j = true) :
    (winning h x).testBit i = true := by
  obtain ⟨d, j, hd, h0, h1, h2, h3⟩ := four_iff.1 hy
  rw [winning_iff]
  refine ⟨d, hd, completes_iff.2 ?_⟩
  have hd0 : 0 < d := by
    rcases hd with rfl | rfl | rfl | rfl <;> omega
  by_cases e0 : j = i
  · subst e0
    exact .inl ⟨(hxy _ h1).resolve_left (by omega), (hxy _ h2).resolve_left (by omega),
      (hxy _ h3).resolve_left (by omega)⟩
  · have k0 := (hxy _ h0).resolve_left e0
    by_cases e1 : j + d = i
    · subst e1
      refine .inr (.inl ⟨by omega, ?_, ?_, ?_⟩)
      · rw [show j + d - d = j by omega]; exact k0
      · rw [show j + d + d = j + 2 * d by omega]; exact (hxy _ h2).resolve_left (by omega)
      · rw [show j + d + 2 * d = j + 3 * d by omega]; exact (hxy _ h3).resolve_left (by omega)
    · have k1 := (hxy _ h1).resolve_left e1
      by_cases e2 : j + 2 * d = i
      · subst e2
        refine .inr (.inr (.inl ⟨by omega, ?_, ?_, ?_⟩))
        · rw [show j + 2 * d - 2 * d = j by omega]; exact k0
        · rw [show j + 2 * d - d = j + d by omega]; exact k1
        · rw [show j + 2 * d + d = j + 3 * d by omega]; exact (hxy _ h3).resolve_left (by omega)
      · have k2 := (hxy _ h2).resolve_left e2
        by_cases e3 : j + 3 * d = i
        · subst e3
          refine .inr (.inr (.inr ⟨by omega, ?_, ?_, ?_⟩))
          · rw [show j + 3 * d - 3 * d = j by omega]; exact k0
          · rw [show j + 3 * d - 2 * d = j + d by omega]; exact k1
          · rw [show j + 3 * d - d = j + 2 * d by omega]; exact k2
        · have k3 := (hxy _ h3).resolve_left e3
          have : four h x = true := four_iff.2 ⟨d, j, hd, k0, k1, k2, k3⟩
          simp [this] at hx

end Connect4
