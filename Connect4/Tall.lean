import Connect4.Safe

/-!
# All heights at once

Can `p` make sure not to lose on a board with `w` columns, whatever its height? A table can answer that,
too, if `p` plays the upper part of the board by a fixed rule: answer on top.

So we look at the lowest `k` rows of a board with `k + 2 * j` rows, and `j` can be any number. Above them,
only one thing matters about a column: whether the number of its empty cells is odd. Then the opponent can
take the last cell, and `p` has no answer on top and must move somewhere else. (Or `p` uses up the odd cell
first.)

This file is about the moves in this picture of a board. The checker is in `Connect4/TallChecker.lean`.
-/

namespace Connect4

local infixl:60 " &. " => Nat.land
local infixl:55 " |. " => Nat.lor
local infixl:58 " ^. " => Nat.xor
local infixl:75 " <<. " => Nat.shiftLeft
local infixl:75 " >>. " => Nat.shiftRight

/-! ## Positions

A column takes `k + 4` bits: the `k` rows that are looked at, three rows for what is above them (a line that
starts below row `k` reaches no higher), and a spare one. -/

/-- The bit of `next` in a column with `n` discs: the first empty cell if it's in the lowest `k` rows.
Else it's in row `k`, or in row `k + 1` if an odd number of cells is empty. -/
def level (k h n : Nat) : Nat := if n < k then n else k + (h - n) % 2

theorem level_low {k h n : Nat} (hn : n < k) : level k h n = n := by simp [level, hn]

theorem level_high {k h n : Nat} (hn : k ≤ n) : level k h n = k + (h - n) % 2 := by
  simp [level, Nat.not_lt.2 hn]

theorem level_le {k h n : Nat} : level k h n ≤ k + 3 := by
  unfold level
  split <;> omega

/-- The three numbers show the lowest `k` rows of `b`. Above them, each disc of the opponent is on a disc
of `p`, and `p` has the top disc of every column that isn't full. -/
structure Tall (w k h : Nat) (p : Player) (b : Board) (mine opp next : Nat) : Prop where
  fits : Fits w h b
  mine : ∀ c r, r ≤ k + 3 → (mine.testBit (bit (k + 3) c r) = true ↔ r < k ∧ b.Has p c r)
  opp : ∀ c r, r ≤ k + 3 → (opp.testBit (bit (k + 3) c r) = true ↔ r < k ∧ b.Has p.other c r)
  next : ∀ c r, r ≤ k + 3 →
    (next.testBit (bit (k + 3) c r) = true ↔ c < w ∧ r = level k h (b c).length)
  above : ∀ c r, k ≤ r → b.Has p.other c r → ∃ s, r = s + 1 ∧ b.Has p c s
  top : ∀ c, k ≤ (b c).length → (b c).length < h → ∃ s, (b c).length = s + 1 ∧ b.Has p c s
  -- with a disc in row `k - 1`, `p` answers in the rows `k + 1`, `k + 3` and so on
  answers : ∀ c s, k = s + 1 → b.Has p c s → ¬b.Has p c k

/-- `next`, when a column goes from the cell `m` on to the cell `m'`. -/
def move (next m m' : Nat) : Nat := Nat.xor (Nat.xor next m) m'

theorem testBit_move {w H c r next m m' : Nat} {l l' : Nat → Nat}
    (hn : ∀ x y, y ≤ H → (next.testBit (bit H x y) = true ↔ x < w ∧ y = l x))
    (hm : ∀ i, m.testBit i = true ↔ i = bit H c (l c)) (hm' : ∀ i, m'.testBit i = true ↔ i = bit H c r)
    (hc : c < w) (hl : l c ≤ H) (hr : r ≤ H) (hne : l c ≠ r) (hsame : ∀ x, x ≠ c → l' x = l x)
    (hnew : l' c = r) :
    ∀ x y, y ≤ H → ((move next m m').testBit (bit H x y) = true ↔ x < w ∧ y = l' x) := by
  intro x y hy
  have e : (move next m m').testBit (bit H x y) =
      ((next.testBit (bit H x y) ^^ m.testBit (bit H x y)) ^^ m'.testBit (bit H x y)) := by
    rw [move, xor_eq, xor_eq, Nat.testBit_xor, Nat.testBit_xor]
  have h1 := hn x y hy
  have h2 := hm (bit H x y)
  have h3 := hm' (bit H x y)
  rw [bit_inj hy hl] at h2
  rw [bit_inj hy hr] at h3
  rw [e]
  by_cases ex : x = c
  · subst ex
    rw [hnew]
    have h1 : next.testBit (bit H x y) = m.testBit (bit H x y) := by
      rw [Bool.eq_iff_iff, h1, h2]
      simp [hc]
    rw [h1, Bool.xor_self, Bool.false_xor, h3]
    simp [hc]
  · have h2 : m.testBit (bit H x y) = false := by
      rw [Bool.eq_false_iff]; intro h; exact ex (h2.1 h).1
    have h3 : m'.testBit (bit H x y) = false := by
      rw [Bool.eq_false_iff]; intro h; exact ex (h3.1 h).1
    rw [h2, h3, Bool.xor_false, Bool.xor_false, h1, hsame x ex]

theorem testBit_shl_one_bit {m j n : Nat} (hm : ∀ i, m.testBit i = true ↔ i = j) :
    ∀ i, (m <<< n).testBit i = true ↔ i = j + n := by
  intro i
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, hm]
  omega

theorem testBit_shr_one_bit {m j : Nat} (hm : ∀ i, m.testBit i = true ↔ i = j + 1) :
    ∀ i, (m >>> 1).testBit i = true ↔ i = j := by
  intro i
  rw [Nat.testBit_shiftRight, hm]
  omega

section moves

variable {w k h : Nat} {p : Player} {b : Board} {mine opp next c m : Nat}

theorem length_drop (b : Board) (q : Player) (c x : Nat) :
    ((b.drop q c) x).length = if x = c then (b c).length + 1 else (b x).length := by
  split
  · next e => rw [e, length_drop_same]
  · next e => exact length_drop_ne _ _ e

/-- `opp` after a disc of the opponent in the lowest `k` rows. -/
theorem Tall.opp_bits (ht : Tall w k h p b mine opp next) (hl : (b c).length < k)
    (hm : ∀ i, m.testBit i = true ↔ i = bit (k + 3) c (b c).length) :
    ∀ x r, r ≤ k + 3 →
      ((opp ||| m).testBit (bit (k + 3) x r) = true ↔ r < k ∧ (b.drop p.other c).Has p.other x r) := by
  intro x r hr
  rw [Nat.testBit_or, Bool.or_eq_true, ht.opp x r hr, hm, bit_inj hr (by omega), has_drop]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨rfl, rfl⟩)
    · exact ⟨h1, .inl h2⟩
    · exact ⟨hl, .inr ⟨rfl, rfl, rfl⟩⟩
  · rintro ⟨h1, h2 | ⟨_, h2⟩⟩
    · exact .inl ⟨h1, h2⟩
    · exact .inr h2

theorem Tall.above_low (ht : Tall w k h p b mine opp next) (hl : (b c).length < k) :
    ∀ x r, k ≤ r → (b.drop p.other c).Has p.other x r →
      ∃ s, r = s + 1 ∧ (b.drop p.other c).Has p x s := by
  intro x r hr hx
  rcases has_drop.1 hx with hx | ⟨_, rfl, rfl⟩
  · obtain ⟨s, hs, hh⟩ := ht.above x r hr hx
    exact ⟨s, hs, has_drop.2 (.inl hh)⟩
  · omega

theorem Tall.above_high (ht : Tall w k h p b mine opp next) (hl : k ≤ (b c).length)
    (hh : (b c).length < h) :
    ∀ x r, k ≤ r → (b.drop p.other c).Has p.other x r →
      ∃ s, r = s + 1 ∧ (b.drop p.other c).Has p x s := by
  intro x r hr hx
  rcases has_drop.1 hx with hx | ⟨_, rfl, rfl⟩
  · obtain ⟨s, hs, hh⟩ := ht.above x r hr hx
    exact ⟨s, hs, has_drop.2 (.inl hh)⟩
  · obtain ⟨s, hs, hh⟩ := ht.top x hl hh
    exact ⟨s, hs, has_drop.2 (.inl hh)⟩

/-- `opp` after a disc of the opponent above row `k`. -/
theorem Tall.opp_bits_high (ht : Tall w k h p b mine opp next) (hl : k ≤ (b c).length) :
    ∀ x r, r ≤ k + 3 →
      (opp.testBit (bit (k + 3) x r) = true ↔ r < k ∧ (b.drop p.other c).Has p.other x r) := by
  intro x r hr
  rw [ht.opp x r hr, has_drop]
  constructor
  · exact fun ⟨h1, h2⟩ => ⟨h1, .inl h2⟩
  · rintro ⟨h1, h2 | ⟨_, rfl, rfl⟩⟩
    · exact ⟨h1, h2⟩
    · omega

theorem Tall.mine_bits_opp (ht : Tall w k h p b mine opp next) :
    ∀ x r, r ≤ k + 3 →
      (mine.testBit (bit (k + 3) x r) = true ↔ r < k ∧ (b.drop p.other c).Has p x r) := by
  intro x r hr
  rw [ht.mine x r hr, has_drop]
  simp [p.ne_other]

/-- The cells that are free after a disc of the opponent in the lowest `k` rows. -/
theorem Tall.next_bits (ht : Tall w k h p b mine opp next) (hc : c < w) (hl : (b c).length < k)
    (hm : ∀ i, m.testBit i = true ↔ i = bit (k + 3) c (b c).length) :
    ∀ x r, r < k → ((move next m (m <<< 1)).testBit (bit (k + 3) x r) = true ↔
      x < w ∧ r = ((b.drop p.other c) x).length) := by
  intro x r hr
  have := testBit_move (r := (b c).length + 1) (m' := m <<< 1)
    (l' := fun x => if x = c then (b c).length + 1 else level k h (b x).length)
    ht.next (by rw [level_low hl]; exact hm) (testBit_shl_one_bit hm) hc level_le (by omega)
    (by rw [level_low hl]; omega) (fun x hx => by simp [hx]) (by simp) x r (by omega)
  rw [this, length_drop]
  by_cases e : x = c
  · simp [e]
  · simp only [e, ite_false]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      by_cases hx : (b x).length < k
      · rwa [level_low hx] at h2
      · rw [level_high (by omega)] at h2
        omega
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [level_low (by omega)]; exact h2⟩

/-- `p` drops a disc in the lowest `k` rows. -/
theorem Tall.mine_drops (ht : Tall w k h p b mine opp next) (hh : k ≤ h) (hpar : (h - k) % 2 = 0)
    (hc : c < w) (hl : (b c).length < k)
    (hm : ∀ i, m.testBit i = true ↔ i = bit (k + 3) c (b c).length) :
    Tall w k h p (b.drop p c) (mine ||| m) opp (move next m (m <<< 1)) where
  fits := ht.fits.drop ⟨hc, by omega⟩
  mine x r hr := by
    rw [Nat.testBit_or, Bool.or_eq_true, ht.mine x r hr, hm, bit_inj hr (by omega), has_drop]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨rfl, rfl⟩)
      · exact ⟨h1, .inl h2⟩
      · exact ⟨hl, .inr ⟨rfl, rfl, rfl⟩⟩
    · rintro ⟨h1, h2 | ⟨_, h2⟩⟩
      · exact .inl ⟨h1, h2⟩
      · exact .inr h2
  opp x r hr := by
    rw [ht.opp x r hr, has_drop]
    simp [p.other_ne]
  next := by
    refine testBit_move (r := (b c).length + 1) ht.next (by rw [level_low hl]; exact hm)
      (testBit_shl_one_bit hm) hc level_le (by omega) (by rw [level_low hl]; omega) (fun x hx => by rw [length_drop_ne _ _ hx]) ?_
    rw [length_drop_same]
    unfold level
    split <;> omega
  above x r hr hx := by
    obtain ⟨s, hs, hh⟩ := ht.above x r hr ((has_drop.1 hx).resolve_right fun h => p.other_ne h.1)
    exact ⟨s, hs, has_drop.2 (.inl hh)⟩
  top x h1 h2 := by
    by_cases e : x = c
    · subst e
      exact ⟨_, length_drop_same _ _ _, has_drop.2 (.inr ⟨rfl, rfl, rfl⟩)⟩
    · rw [length_drop_ne _ _ e] at h1 h2 ⊢
      obtain ⟨s, hs, hh⟩ := ht.top x h1 h2
      exact ⟨s, hs, has_drop.2 (.inl hh)⟩
  answers x s hs h1 h2 := by
    rcases has_drop.1 h2 with h2' | ⟨_, rfl, h2'⟩
    · rcases has_drop.1 h1 with h1' | ⟨_, rfl, h1'⟩
      · exact ht.answers x s hs h1' h2'
      · have := h2'.lt
        omega
    · omega

/-- The opponent drops a disc in the lowest `k` rows, and there is room for a disc on it below row `k`, or
the board ends there. -/
theorem Tall.opp_drops (ht : Tall w k h p b mine opp next) (hh : k ≤ h) (hc : c < w)
    (hl : (b c).length < k) (hlow : (b c).length + 1 < k ∨ h = k)
    (hm : ∀ i, m.testBit i = true ↔ i = bit (k + 3) c (b c).length) :
    Tall w k h p (b.drop p.other c) mine (opp ||| m) (move next m (m <<< 1)) where
  fits := ht.fits.drop ⟨hc, by omega⟩
  mine := ht.mine_bits_opp
  opp := ht.opp_bits hl hm
  next := by
    refine testBit_move (r := (b c).length + 1) ht.next (by rw [level_low hl]; exact hm)
      (testBit_shl_one_bit hm) hc level_le (by omega) (by rw [level_low hl]; omega) (fun x hx => by rw [length_drop_ne _ _ hx]) ?_
    rw [length_drop_same]
    unfold level
    split <;> omega
  above := ht.above_low hl
  top x h1 h2 := by
    by_cases e : x = c
    · subst e
      rw [length_drop_same] at h1 h2
      omega
    · rw [length_drop_ne _ _ e] at h1 h2 ⊢
      obtain ⟨s, hs, hh⟩ := ht.top x h1 h2
      exact ⟨s, hs, has_drop.2 (.inl hh)⟩
  answers x s hs h1 h2 := ht.answers x s hs
    ((has_drop.1 h1).resolve_right fun h => p.ne_other h.1)
    ((has_drop.1 h2).resolve_right fun h => p.ne_other h.1)

/-- The opponent drops a disc into row `k - 1`, and `p` answers on top. -/
theorem Tall.opp_top (ht : Tall w k h p b mine opp next) (hh : k < h) (hpar : (h - k) % 2 = 0)
    (hc : c < w) (hl : (b c).length + 1 = k)
    (hm : ∀ i, m.testBit i = true ↔ i = bit (k + 3) c (b c).length) :
    Tall w k h p ((b.drop p.other c).drop p c) mine (opp ||| m) (move next m (m <<< 2)) where
  fits := (ht.fits.drop ⟨hc, by omega⟩).drop ⟨hc, by rw [length_drop_same]; omega⟩
  mine x r hr := by
    rw [ht.mine x r hr, has_mine]
    constructor
    · exact fun ⟨h1, h2⟩ => ⟨h1, .inl h2⟩
    · rintro ⟨h1, h2 | ⟨_, h2⟩⟩
      · exact ⟨h1, h2⟩
      · rw [length_drop_same] at h2
        omega
  opp x r hr := by
    rw [ht.opp_bits (by omega) hm x r hr, has_drop (p := p)]
    simp [p.other_ne]
  next := by
    refine testBit_move (r := (b c).length + 2) ht.next (by rw [level_low (by omega)]; exact hm)
      (testBit_shl_one_bit hm) hc level_le (by omega) (by rw [level_low (by omega)]; omega)
      (fun x hx => by rw [length_drop_ne _ _ hx, length_drop_ne _ _ hx]) ?_
    rw [length_drop_same, length_drop_same, level_high (by omega)]
    omega
  above x r hr hx := by
    obtain ⟨s, hs, hh⟩ := ht.above_low (c := c) (by omega) x r hr
      ((has_drop.1 hx).resolve_right fun h => p.other_ne h.1)
    exact ⟨s, hs, has_drop.2 (.inl hh)⟩
  top x h1 h2 := by
    by_cases e : x = c
    · subst e
      exact ⟨_, length_drop_same _ _ _, has_drop.2 (.inr ⟨rfl, rfl, rfl⟩)⟩
    · rw [length_drop_ne _ _ e, length_drop_ne _ _ e] at h1 h2 ⊢
      obtain ⟨s, hs, hh⟩ := ht.top x h1 h2
      exact ⟨s, hs, has_mine.2 (.inl hh)⟩
  answers x s hs h1 h2 := by
    rcases has_mine.1 h1 with h1' | ⟨rfl, h1'⟩
    · rcases has_mine.1 h2 with h2' | ⟨rfl, _⟩
      · exact ht.answers x s hs h1' h2'
      · -- the disc in row `k - 1` is one of the opponent
        have e : s = (b x).length := by omega
        exact absurd h1'.lt (by omega)
    · rw [length_drop_same] at h1'
      omega

/-- The opponent drops a disc above row `k`, and `p` answers on top: nothing changes. -/
theorem Tall.opp_above (ht : Tall w k h p b mine opp next) (hc : c < w) (hl : k ≤ (b c).length)
    (hh : (b c).length + 1 < h) :
    Tall w k h p ((b.drop p.other c).drop p c) mine opp next where
  fits := (ht.fits.drop ⟨hc, by omega⟩).drop ⟨hc, by rwa [length_drop_same]⟩
  mine x r hr := by
    rw [ht.mine x r hr, has_mine]
    constructor
    · exact fun ⟨h1, h2⟩ => ⟨h1, .inl h2⟩
    · rintro ⟨h1, h2 | ⟨_, h2⟩⟩
      · exact ⟨h1, h2⟩
      · rw [length_drop_same] at h2
        omega
  opp x r hr := by
    rw [ht.opp_bits_high hl x r hr, has_drop (p := p)]
    simp [p.other_ne]
  next x r hr := by
    rw [ht.next x r hr]
    by_cases e : x = c
    · subst e
      rw [length_drop_same, length_drop_same, level_high hl, level_high (by omega)]
      have : (h - ((b x).length + 1 + 1)) % 2 = (h - (b x).length) % 2 := by omega
      rw [this]
    · rw [length_drop_ne _ _ e, length_drop_ne _ _ e]
  above x r hr hx := by
    obtain ⟨s, hs, hh⟩ := ht.above_high (c := c) hl (by omega) x r hr
      ((has_drop.1 hx).resolve_right fun h => p.other_ne h.1)
    exact ⟨s, hs, has_drop.2 (.inl hh)⟩
  top x h1 h2 := by
    by_cases e : x = c
    · subst e
      exact ⟨_, length_drop_same _ _ _, has_drop.2 (.inr ⟨rfl, rfl, rfl⟩)⟩
    · rw [length_drop_ne _ _ e, length_drop_ne _ _ e] at h1 h2 ⊢
      obtain ⟨s, hs, hh⟩ := ht.top x h1 h2
      exact ⟨s, hs, has_mine.2 (.inl hh)⟩
  answers x s hs h1 h2 := by
    rcases has_mine.1 h1 with h1 | ⟨rfl, h1⟩
    · rcases has_mine.1 h2 with h2 | ⟨rfl, h2⟩
      · exact ht.answers x s hs h1 h2
      · rw [length_drop_same] at h2
        omega
    · rw [length_drop_same] at h1
      omega

/-- The opponent takes the last cell of a column. -/
theorem Tall.opp_last (ht : Tall w k h p b mine opp next) (hc : c < w) (hl : k ≤ (b c).length)
    (hh : (b c).length + 1 = h) (hm : ∀ i, m.testBit i = true ↔ i = bit (k + 3) c (k + 1)) :
    Tall w k h p (b.drop p.other c) mine opp (move next m (m >>> 1)) where
  fits := ht.fits.drop ⟨hc, by omega⟩
  mine := ht.mine_bits_opp
  opp := ht.opp_bits_high hl
  next := by
    have e : level k h (b c).length = k + 1 := by rw [level_high hl]; omega
    refine testBit_move ht.next (by rw [e]; exact hm) (testBit_shr_one_bit hm) hc level_le
      (r := k) (by omega) (by rw [e]; omega) (fun x hx => by rw [length_drop_ne _ _ hx]) ?_
    rw [length_drop_same, level_high (by omega)]
    omega
  above := ht.above_high hl (by omega)
  top x h1 h2 := by
    by_cases e : x = c
    · subst e
      rw [length_drop_same] at h2
      omega
    · rw [length_drop_ne _ _ e] at h1 h2 ⊢
      obtain ⟨s, hs, hh⟩ := ht.top x h1 h2
      exact ⟨s, hs, has_drop.2 (.inl hh)⟩
  answers x s hs h1 h2 := ht.answers x s hs
    ((has_drop.1 h1).resolve_right fun h => p.ne_other h.1)
    ((has_drop.1 h2).resolve_right fun h => p.ne_other h.1)

/-- `p` drops a disc above row `k` in a column with an odd number of empty cells. -/
theorem Tall.mine_above (ht : Tall w k h p b mine opp next) (hpar : (h - k) % 2 = 0) (hc : c < w)
    (hl : k ≤ (b c).length) (hh : (h - (b c).length) % 2 = 1) (hm : ∀ i, m.testBit i = true ↔ i = bit (k + 3) c (k + 1)) :
    Tall w k h p (b.drop p c) mine opp (move next m (m >>> 1)) where
  fits := ht.fits.drop ⟨hc, by omega⟩
  mine x r hr := by
    rw [ht.mine x r hr, has_drop]
    constructor
    · exact fun ⟨h1, h2⟩ => ⟨h1, .inl h2⟩
    · rintro ⟨h1, h2 | ⟨_, rfl, h2⟩⟩
      · exact ⟨h1, h2⟩
      · omega
  opp x r hr := by
    rw [ht.opp x r hr, has_drop]
    simp [p.other_ne]
  next := by
    have e : level k h (b c).length = k + 1 := by rw [level_high hl]; omega
    refine testBit_move ht.next (by rw [e]; exact hm) (testBit_shr_one_bit hm) hc level_le
      (r := k) (by omega) (by rw [e]; omega) (fun x hx => by rw [length_drop_ne _ _ hx]) ?_
    rw [length_drop_same, level_high (by omega)]
    omega
  above x r hr hx := by
    obtain ⟨s, hs, hh⟩ := ht.above x r hr ((has_drop.1 hx).resolve_right fun h => p.other_ne h.1)
    exact ⟨s, hs, has_drop.2 (.inl hh)⟩
  top x h1 h2 := by
    by_cases e : x = c
    · subst e
      exact ⟨_, length_drop_same _ _ _, has_drop.2 (.inr ⟨rfl, rfl, rfl⟩)⟩
    · rw [length_drop_ne _ _ e] at h1 h2 ⊢
      obtain ⟨s, hs, hh⟩ := ht.top x h1 h2
      exact ⟨s, hs, has_drop.2 (.inl hh)⟩
  answers x s hs h1 h2 := by
    rcases has_drop.1 h1 with h1 | ⟨_, rfl, h1⟩
    · rcases has_drop.1 h2 with h2 | ⟨_, rfl, h2⟩
      · exact ht.answers x s hs h1 h2
      · omega
    · omega

/-- The mirror image. -/
theorem Tall.flip (ht : Tall w k h p b mine opp next) :
    Tall w k h p (Connect4.flip w b) (mirror (k + 3) w mine) (mirror (k + 3) w opp)
      (mirror (k + 3) w next) where
  fits := fits_flip ht.fits
  mine x r hr := by
    rw [testBit_mirror hr, ht.mine _ _ hr, has_flip]
    constructor
    · exact fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩
    · exact fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩
  opp x r hr := by
    rw [testBit_mirror hr, ht.opp _ _ hr, has_flip]
    constructor
    · exact fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩
    · exact fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩
  next x r hr := by
    rw [testBit_mirror hr, ht.next _ _ hr]
    constructor
    · rintro ⟨hc, _, e⟩
      exact ⟨hc, by rw [flip_lt _ hc]; exact e⟩
    · rintro ⟨hc, e⟩
      exact ⟨hc, by omega, by rwa [flip_lt _ hc] at e⟩
  above x r hr hx := by
    obtain ⟨h1, h2⟩ := has_flip.1 hx
    obtain ⟨s, hs, hh⟩ := ht.above _ _ hr h2
    exact ⟨s, hs, has_flip.2 ⟨h1, hh⟩⟩
  top x h1 h2 := by
    by_cases hx : x < w
    · rw [flip_lt _ hx] at h1 h2 ⊢
      obtain ⟨s, hs, hh⟩ := ht.top _ h1 h2
      exact ⟨s, hs, has_flip.2 ⟨hx, hh⟩⟩
    · exfalso
      have e : Connect4.flip w b x = [] := flip_ge b (by omega)
      rw [e] at h1 h2
      have h0 : k = 0 := by simpa using h1
      subst h0
      have := ht.fits.outside w (Nat.le_refl w)
      obtain ⟨s, hs, _⟩ := ht.top w (by omega) (by rw [this]; exact h2)
      rw [this] at hs
      simp at hs
  answers x s hs h1 h2 :=
    ht.answers _ s hs (has_flip.1 h1).2 (has_flip.1 h2).2

end moves

end Connect4
