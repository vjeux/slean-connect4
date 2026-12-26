import Connect4.Checker
import Connect4.Position

/-!
# Lines that aren't vertical

A line of four that isn't vertical has a cell in each of four columns next to each other. If each of its discs is on
a disc of the other player, these discs are a line, too (`line_below`). It was complete first, so a line has to have a
disc that isn't on one of the other player.
-/

namespace Connect4

/-- The directions of a line that isn't vertical. -/
inductive Slope where
  | flat
  | up
  | down

/-- The row of the line's cell in the `i`-th of its columns, if its lowest row is `r`. -/
def Slope.row (s : Slope) (r i : Nat) : Nat :=
  match s with
  | flat => r
  | up => r + i
  | down => r + 3 - i

/-- `p` has a line that starts in column `c`. -/
def Board.Line (b : Board) (p : Player) (s : Slope) (c r : Nat) : Prop :=
  ∀ i, i < 4 → b.Has p (c + i) (s.row r i)

theorem four_iff_line {w h : Nat} {b : Board} {p : Player} (hb : Fits w h b) : b.Four w h p ↔
    (∃ c r, ∀ i, i < 4 → b.Has p c (r + i)) ∨ ∃ s c r, b.Line p s c r := by
  constructor
  · rintro ⟨c, _, r, _, h4 | h4 | h4 | h4⟩
    · exact .inr ⟨.flat, c, r, h4⟩
    · exact .inl ⟨c, r, h4⟩
    · exact .inr ⟨.up, c, r, h4⟩
    · exact .inr ⟨.down, c, r, h4⟩
  · rintro (⟨c, r, h4⟩ | ⟨s, c, r, h4⟩)
    · have := hb.has (h4 0 (by omega))
      exact ⟨c, this.1, r, this.2, .inr (.inl h4)⟩
    · have h0 := hb.has (h4 0 (by omega))
      have h3 := hb.has (h4 3 (by omega))
      cases s with
      | flat => exact ⟨c, h0.1, r, h0.2, .inl h4⟩
      | up => exact ⟨c, h0.1, r, h0.2, .inr (.inr (.inl h4))⟩
      | down =>
        refine ⟨c, h0.1, r, ?_, .inr (.inr (.inr h4))⟩
        have := h3.2
        simp only [Slope.row] at this
        omega

/-- If there's a disc of `p` right below each cell of a line, these discs are a line, too. -/
theorem line_below {b : Board} {p : Player} {s : Slope} {c r : Nat}
    (H : ∀ i, i < 4 → ∃ t, s.row r i = t + 1 ∧ b.Has p (c + i) t) : ∃ r', b.Line p s c r' := by
  refine ⟨r - 1, fun i hi => ?_⟩
  obtain ⟨t, ht, hh⟩ := H i hi
  obtain ⟨t₀, h₀, _⟩ := H 0 (by omega)
  obtain ⟨t₃, h₃, _⟩ := H 3 (by omega)
  have : s.row (r - 1) i = t := by
    cases s <;> simp only [Slope.row] at * <;> omega
  rw [this]
  exact hh

/-! ## Lines through given cells -/

theorem through_iff {d n v : Nat} : through d n v = true ↔
    ∃ i, (∀ j, j < 4 → n.testBit (i + j * d) = true) ∧ ∃ j, j < 4 ∧ v.testBit (i + j * d) = true := by
  have : through d n v = true ↔ (n &&& (n >>> d)) &&& ((n &&& (n >>> d)) >>> (d + d)) &&&
      ((v ||| (v >>> d)) ||| ((v ||| (v >>> d)) >>> (d + d))) ≠ 0 := some?_iff
  rw [this, ne_zero_iff]
  have e0 : ∀ i, i + 0 * d = i := by intro i; omega
  have e1 : ∀ i, i + 1 * d = d + i := by intro i; omega
  have e2 : ∀ i, i + 2 * d = d + d + i := by intro i; omega
  have e3 : ∀ i, i + 3 * d = d + (d + d + i) := by intro i; omega
  constructor
  · rintro ⟨i, hi⟩
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, Bool.and_eq_true,
      Bool.or_eq_true] at hi
    obtain ⟨⟨⟨h0, h1⟩, h2, h3⟩, hv⟩ := hi
    refine ⟨i, fun j hj => ?_, ?_⟩
    · match j, hj with
      | 0, _ => rw [e0]; exact h0
      | 1, _ => rw [e1]; exact h1
      | 2, _ => rw [e2]; exact h2
      | 3, _ => rw [e3]; exact h3
    · rcases hv with (h | h) | (h | h)
      · exact ⟨0, by omega, by rw [e0]; exact h⟩
      · exact ⟨1, by omega, by rw [e1]; exact h⟩
      · exact ⟨2, by omega, by rw [e2]; exact h⟩
      · exact ⟨3, by omega, by rw [e3]; exact h⟩
  · rintro ⟨i, hn, j, hj, hv⟩
    refine ⟨i, ?_⟩
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, Bool.and_eq_true,
      Bool.or_eq_true]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · have := hn 0 (by omega); rwa [e0] at this
    · have := hn 1 (by omega); rwa [e1] at this
    · have := hn 2 (by omega); rwa [e2] at this
    · have := hn 3 (by omega); rwa [e3] at this
    · match j, hj, hv with
      | 0, _, hv => rw [e0] at hv; exact .inl (.inl hv)
      | 1, _, hv => rw [e1] at hv; exact .inl (.inr hv)
      | 2, _, hv => rw [e2] at hv; exact .inr (.inl hv)
      | 3, _, hv => rw [e3] at hv; exact .inr (.inr hv)

/-- The distance between neighbours on a line. -/
def Slope.step (s : Slope) (n : Nat) : Nat :=
  match s with
  | flat => n + 1
  | up => n + 2
  | down => n

theorem bit_line {n c r i : Nat} (s : Slope) (hi : i < 4) :
    bit n (c + i) (s.row r i) = bit n c (s.row r 0) + i * s.step n := by
  match i, hi with
  | 0, _ => simp
  | 1, _ => cases s <;> simp only [Slope.row, Slope.step, bit, Nat.add_mul] <;> omega
  | 2, _ => cases s <;> simp only [Slope.row, Slope.step, bit, Nat.add_mul] <;> omega
  | 3, _ => cases s <;> simp only [Slope.row, Slope.step, bit, Nat.add_mul] <;> omega

theorem Slope.row_le (s : Slope) {r i j : Nat} (hi : i < 4) (hj : j < 4) :
    s.row r i ≤ s.row r j + 3 := by
  cases s <;> simp only [Slope.row] <;> omega

/-- If all cells of a line are in `n` and one is in `v`, `through` finds it. -/
theorem through_line {H n v c r : Nat} (s : Slope)
    (hn : ∀ i, i < 4 → n.testBit (bit H (c + i) (s.row r i)) = true)
    (hv : ∃ i, i < 4 ∧ v.testBit (bit H (c + i) (s.row r i)) = true) :
    through (s.step H) n v = true := by
  rw [through_iff]
  refine ⟨bit H c (s.row r 0), fun j hj => ?_, ?_⟩
  · rw [← bit_line s hj]; exact hn j hj
  · obtain ⟨j, hj, h⟩ := hv
    exact ⟨j, hj, by rw [← bit_line s hj]; exact h⟩

end Connect4
