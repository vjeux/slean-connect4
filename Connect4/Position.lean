import Connect4.Bits

/-!
# A position as three numbers

The checker keeps a position as three sets of cells: the discs of the player it argues for (`mine`), the
discs of the opponent (`opp`), and for each column the first cell above its discs (`next`, one bit per
column; for a full column it's the spare bit on top). `Shows` says that three numbers show a board.
-/

namespace Connect4

/-! ## Cells and bits -/

/-- The bit of the cell in column `c`, row `r`. -/
def bit (h c r : Nat) : Nat := c * (h + 1) + r

theorem bit_inj {h c r c' r' : Nat} (hr : r ≤ h) (hr' : r' ≤ h) :
    bit h c r = bit h c' r' ↔ c = c' ∧ r = r' := by
  constructor
  · intro e
    have e1 := congrArg (· / (h + 1)) e
    have e2 := congrArg (· % (h + 1)) e
    simp only [bit] at e1 e2
    rw [Nat.mul_comm c, Nat.mul_comm c', Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)] at e1
    rw [Nat.mul_comm c, Nat.mul_comm c', Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e2
    omega
  · rintro ⟨rfl, rfl⟩
    rfl

theorem exists_bit (h i : Nat) : ∃ c r, r ≤ h ∧ i = bit h c r := by
  refine ⟨i / (h + 1), i % (h + 1), ?_, ?_⟩
  · have := Nat.mod_lt i (show 0 < h + 1 by omega)
    omega
  · rw [bit, Nat.mul_comm, Nat.div_add_mod]

theorem bit_right (h c r : Nat) : bit h (c + 1) r = bit h c r + (h + 1) := by
  simp only [bit, Nat.add_mul]; omega

theorem bit_up (h c r : Nat) : bit h c (r + 1) = bit h c r + 1 := by
  simp only [bit]; omega

/-! ## Boards -/

/-- The discs of `b` are on a board with `w` columns and `h` rows. -/
structure Fits (w h : Nat) (b : Board) : Prop where
  outside : ∀ c, w ≤ c → b c = []
  height : ∀ c, (b c).length ≤ h

theorem fits_empty (w h : Nat) : Fits w h .empty :=
  ⟨fun _ _ => rfl, fun _ => Nat.zero_le _⟩

theorem Fits.drop {w h : Nat} {b : Board} (hb : Fits w h b) {p : Player} {c : Nat}
    (hc : b.Legal w h c) : Fits w h (b.drop p c) := by
  constructor
  · intro c' hc'
    rw [Board.drop_ne _ _ (by have := hc.1; omega)]
    exact hb.outside c' hc'
  · intro c'
    by_cases e : c' = c
    · subst e
      rw [Board.drop_same, List.length_append, List.length_singleton]
      exact hc.2
    · rw [Board.drop_ne _ _ e]
      exact hb.height c'

theorem Board.Has.lt {b : Board} {p : Player} {c r : Nat} (hr : b.Has p c r) : r < (b c).length := by
  unfold Board.Has at hr
  exact (List.getElem?_eq_some_iff.1 hr).1

theorem Fits.has {w h : Nat} {b : Board} (hb : Fits w h b) {p : Player} {c r : Nat}
    (hr : b.Has p c r) : c < w ∧ r < h := by
  have h1 := hr.lt
  have h2 := hb.height c
  refine ⟨?_, by omega⟩
  apply Classical.byContradiction
  intro hc
  rw [hb.outside c (by omega)] at h1
  simp at h1

theorem has_drop {b : Board} {p q : Player} {c c' r : Nat} :
    (b.drop p c).Has q c' r ↔ b.Has q c' r ∨ (q = p ∧ c' = c ∧ r = (b c).length) := by
  by_cases e : c' = c
  · subst e
    unfold Board.Has
    rw [Board.drop_same, List.getElem?_append]
    split
    · next hr =>
      constructor
      · exact .inl
      · rintro (h | ⟨_, _, h⟩)
        · exact h
        · omega
    · next hr =>
      rw [List.getElem?_eq_none (by omega : (b c').length ≤ r)]
      constructor
      · intro h
        have h1 := (List.getElem?_eq_some_iff.1 h).1
        simp only [List.length_singleton] at h1
        have h2 : r = (b c').length := by omega
        subst h2
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h
        exact .inr ⟨h.symm, rfl, rfl⟩
      · rintro (h | ⟨h1, _, h2⟩)
        · simp at h
        · subst h1 h2
          simp
  · unfold Board.Has
    rw [Board.drop_ne _ _ e]
    simp [e]

/-! ## Lines of four -/

/-- A line of four is four bits with the same distance between neighbours. -/
theorem line_of_board {w h : Nat} {b : Board} {p : Player} {P : Nat → Prop}
    (hx : ∀ c r, b.Has p c r → P (bit h c r)) (h4 : b.Four w h p) :
    ∃ d i, IsStep h d ∧ P i ∧ P (i + d) ∧ P (i + 2 * d) ∧ P (i + 3 * d) := by
  obtain ⟨c, _, r, _, h4 | h4 | h4 | h4⟩ := h4
  · refine ⟨h + 1, bit h c r, .inr (.inl rfl), hx _ _ (h4 0 (by omega)), ?_, ?_, ?_⟩
    · rw [← bit_right]; exact hx _ _ (h4 1 (by omega))
    · rw [show bit h c r + 2 * (h + 1) = bit h (c + 2) r by rw [bit_right, bit_right]; omega]
      exact hx _ _ (h4 2 (by omega))
    · rw [show bit h c r + 3 * (h + 1) = bit h (c + 3) r by
        rw [bit_right, bit_right, bit_right]; omega]
      exact hx _ _ (h4 3 (by omega))
  · exact ⟨1, bit h c r, .inl rfl, hx _ _ (h4 0 (by omega)), hx _ _ (h4 1 (by omega)),
      hx _ _ (h4 2 (by omega)), hx _ _ (h4 3 (by omega))⟩
  · refine ⟨h + 2, bit h c r, .inr (.inr (.inl rfl)), hx _ _ (h4 0 (by omega)), ?_, ?_, ?_⟩
    · rw [show bit h c r + (h + 2) = bit h (c + 1) (r + 1) by rw [bit_right, bit_up]; omega]
      exact hx _ _ (h4 1 (by omega))
    · rw [show bit h c r + 2 * (h + 2) = bit h (c + 2) (r + 2) by
        rw [bit_right, bit_right, bit_up, bit_up]; omega]
      exact hx _ _ (h4 2 (by omega))
    · rw [show bit h c r + 3 * (h + 2) = bit h (c + 3) (r + 3) by
        rw [bit_right, bit_right, bit_right, bit_up, bit_up, bit_up]; omega]
      exact hx _ _ (h4 3 (by omega))
  · refine ⟨h, bit h c (r + 3), .inr (.inr (.inr rfl)), hx _ _ (h4 0 (by omega)), ?_, ?_, ?_⟩
    · rw [show bit h c (r + 3) + h = bit h (c + 1) (r + 2) by
        rw [bit_right, bit_up, bit_up, bit_up]; omega]
      exact hx _ _ (h4 1 (by omega))
    · rw [show bit h c (r + 3) + 2 * h = bit h (c + 2) (r + 1) by
        rw [bit_right, bit_right, bit_up, bit_up, bit_up]; omega]
      exact hx _ _ (h4 2 (by omega))
    · rw [show bit h c (r + 3) + 3 * h = bit h (c + 3) r by
        rw [bit_right, bit_right, bit_right, bit_up, bit_up, bit_up]; omega]
      exact hx _ _ (h4 3 (by omega))

/-- If every disc of `p` is in `x`, then `p`'s lines of four are lines in `x`. -/
theorem four_of_board {w h : Nat} {b : Board} {p : Player} {x : Nat}
    (hx : ∀ c r, b.Has p c r → x.testBit (bit h c r) = true) (h4 : b.Four w h p) :
    four h x = true :=
  four_iff.2 (line_of_board hx h4)

/-- If `x` holds only discs of `p`, then the lines of four in `x` are `p`'s. Columns take `n + 1` bits here,
and `n` can be another number than the height of the board. -/
theorem board_of_four' {w h n : Nat} {b : Board} {p : Player} {x : Nat} (hb : Fits w h b)
    (hx : ∀ c r, r ≤ n → x.testBit (bit n c r) = true → r < n ∧ b.Has p c r) (h4 : four n x = true) :
    b.Four w h p := by
  obtain ⟨d, i, hd, h0, h1, h2, h3⟩ := four_iff.1 h4
  obtain ⟨c, r, hr, rfl⟩ := exists_bit n i
  have n0 := (hx _ _ hr h0).1
  have k0 := (hx _ _ hr h0).2
  have f0 := hb.has k0
  rcases hd with rfl | rfl | rfl | rfl
  · rw [show bit n c r + 1 = bit n c (r + 1) by rw [bit_up]] at h1
    have n1 := (hx _ _ (by omega) h1).1
    have k1 := (hx _ _ (by omega) h1).2
    rw [show bit n c r + 2 * 1 = bit n c (r + 2) by rw [bit_up, bit_up]] at h2
    have n2 := (hx _ _ (by omega) h2).1
    have k2 := (hx _ _ (by omega) h2).2
    rw [show bit n c r + 3 * 1 = bit n c (r + 3) by rw [bit_up, bit_up, bit_up]] at h3
    have k3 := (hx _ _ (by omega) h3).2
    refine ⟨c, f0.1, r, f0.2, .inr (.inl fun i hi => ?_)⟩
    match i, hi with
    | 0, _ => exact k0
    | 1, _ => exact k1
    | 2, _ => exact k2
    | 3, _ => exact k3
  · rw [← bit_right] at h1
    have k1 := (hx _ _ hr h1).2
    rw [show bit n c r + 2 * (n + 1) = bit n (c + 2) r by rw [bit_right, bit_right]; omega] at h2
    have k2 := (hx _ _ hr h2).2
    rw [show bit n c r + 3 * (n + 1) = bit n (c + 3) r by
      rw [bit_right, bit_right, bit_right]; omega] at h3
    have k3 := (hx _ _ hr h3).2
    refine ⟨c, f0.1, r, f0.2, .inl fun i hi => ?_⟩
    match i, hi with
    | 0, _ => exact k0
    | 1, _ => exact k1
    | 2, _ => exact k2
    | 3, _ => exact k3
  · rw [show bit n c r + (n + 2) = bit n (c + 1) (r + 1) by rw [bit_right, bit_up]; omega] at h1
    have n1 := (hx _ _ (by omega) h1).1
    have k1 := (hx _ _ (by omega) h1).2
    rw [show bit n c r + 2 * (n + 2) = bit n (c + 2) (r + 2) by
      rw [bit_right, bit_right, bit_up, bit_up]; omega] at h2
    have n2 := (hx _ _ (by omega) h2).1
    have k2 := (hx _ _ (by omega) h2).2
    rw [show bit n c r + 3 * (n + 2) = bit n (c + 3) (r + 3) by
      rw [bit_right, bit_right, bit_right, bit_up, bit_up, bit_up]; omega] at h3
    have k3 := (hx _ _ (by omega) h3).2
    refine ⟨c, f0.1, r, f0.2, .inr (.inr (.inl fun i hi => ?_))⟩
    match i, hi with
    | 0, _ => exact k0
    | 1, _ => exact k1
    | 2, _ => exact k2
    | 3, _ => exact k3
  · -- going down, a line can't leave through the bottom row: the bits there belong to spare cells
    have spare : ∀ c, x.testBit (bit d c d) = true → False := fun c hc => by
      have := (hx c d (Nat.le_refl d) hc).1; omega
    match r, hr, h0, h1, h2, h3, k0, f0, n0 with
    | 0, _, _, h1, _, _, _, _, _ =>
      rw [show bit d c 0 + d = bit d c d by simp only [bit]; omega] at h1
      exact (spare _ h1).elim
    | 1, _, _, _, h2, _, _, _, _ =>
      rw [show bit d c 1 + 2 * d = bit d (c + 1) d by simp only [bit, Nat.add_mul]; omega] at h2
      exact (spare _ h2).elim
    | 2, _, _, _, _, h3, _, _, _ =>
      rw [show bit d c 2 + 3 * d = bit d (c + 2) d by simp only [bit, Nat.add_mul]; omega] at h3
      exact (spare _ h3).elim
    | r + 3, hr, _, h1, h2, h3, k0, f0, _ =>
      rw [show bit d c (r + 3) + d = bit d (c + 1) (r + 2) by
        rw [bit_right, bit_up, bit_up, bit_up]; omega] at h1
      rw [show bit d c (r + 3) + 2 * d = bit d (c + 2) (r + 1) by
        rw [bit_right, bit_right, bit_up, bit_up, bit_up]; omega] at h2
      rw [show bit d c (r + 3) + 3 * d = bit d (c + 3) r by
        rw [bit_right, bit_right, bit_right, bit_up, bit_up, bit_up]; omega] at h3
      refine ⟨c, f0.1, r, by omega, .inr (.inr (.inr fun i hi => ?_))⟩
      match i, hi with
      | 0, _ => exact k0
      | 1, _ => exact (hx _ _ (by omega) h1).2
      | 2, _ => exact (hx _ _ (by omega) h2).2
      | 3, _ => exact (hx _ _ (by omega) h3).2

/-- If `x` holds only discs of `p`, then the lines of four in `x` are `p`'s. -/
theorem board_of_four {w h : Nat} {b : Board} {p : Player} {x : Nat} (hb : Fits w h b)
    (hx : ∀ c r, r ≤ h → x.testBit (bit h c r) = true → b.Has p c r) (h4 : four h x = true) :
    b.Four w h p :=
  board_of_four' hb (fun c r hr hi => ⟨(hb.has (hx c r hr hi)).2, hx c r hr hi⟩) h4

/-! ## Positions -/

/-- The three numbers show the board `b`, for player `p`. -/
structure Shows (w h : Nat) (p : Player) (b : Board) (mine opp next : Nat) : Prop where
  fits : Fits w h b
  mine : ∀ c r, r ≤ h → (mine.testBit (bit h c r) = true ↔ b.Has p c r)
  opp : ∀ c r, r ≤ h → (opp.testBit (bit h c r) = true ↔ b.Has p.other c r)
  next : ∀ c r, r ≤ h → (next.testBit (bit h c r) = true ↔ c < w ∧ r = (b c).length)

/-- The lowest `k` cells of column `c`. -/
def column (h k c : Nat) : Nat := Nat.shiftLeft (Nat.sub (Nat.pow 2 k) 1) (Nat.mul c (Nat.add h 1))

theorem testBit_column {h k c c' r : Nat} (hk : k ≤ h + 1) (hr : r ≤ h) :
    (column h k c).testBit (bit h c' r) = true ↔ c' = c ∧ r < k := by
  have : column h k c = (2 ^ k - 1) <<< (c * (h + 1)) := rfl
  rw [this, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq,
    decide_eq_true_eq]
  constructor
  · intro ⟨h1, h2⟩
    simp only [bit] at h1 h2
    have hc : c' = c := by
      rcases Nat.lt_trichotomy c' c with hlt | rfl | hgt
      · have := Nat.mul_le_mul_right (h + 1) (Nat.succ_le_of_lt hlt)
        simp only [Nat.succ_eq_add_one, Nat.add_mul] at this
        omega
      · rfl
      · have := Nat.mul_le_mul_right (h + 1) (Nat.succ_le_of_lt hgt)
        simp only [Nat.succ_eq_add_one, Nat.add_mul] at this
        omega
    subst hc
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, h2⟩
    simp only [bit]
    omega

/-- The lowest `k` rows of the board. -/
def rows (h k : Nat) : Nat → Nat
  | 0 => 0
  | w + 1 => Nat.lor (rows h k w) (column h k w)

theorem testBit_rows {h k w c r : Nat} (hk : k ≤ h + 1) (hr : r ≤ h) :
    (rows h k w).testBit (bit h c r) = true ↔ c < w ∧ r < k := by
  induction w with
  | zero => simp [rows]
  | succ w ih =>
    rw [rows, lor_eq, Nat.testBit_or, Bool.or_eq_true, ih, testBit_column hk hr]
    omega

/-- The cell that a disc in column `c` lands on; `0` if the column is full. -/
def landing (h next c : Nat) : Nat := Nat.land next (column h h c)

/-- `next`, after a disc has landed on `m`. -/
def after (next m : Nat) : Nat := Nat.xor (Nat.xor next m) (Nat.shiftLeft m 1)

theorem testBit_landing {w h : Nat} {p : Player} {b : Board} {mine opp next c c' r : Nat}
    (hs : Shows w h p b mine opp next) (hr : r ≤ h) :
    (landing h next c).testBit (bit h c' r) = true ↔
      b.Legal w h c ∧ c' = c ∧ r = (b c).length := by
  rw [landing, land_eq, Nat.testBit_and, Bool.and_eq_true, hs.next _ _ hr,
    testBit_column (by omega) hr, Board.Legal]
  constructor
  · rintro ⟨⟨h1, h2⟩, rfl, h3⟩
    exact ⟨⟨h1, by omega⟩, rfl, h2⟩
  · rintro ⟨⟨h1, h2⟩, rfl, h3⟩
    exact ⟨⟨h1, h3⟩, rfl, by omega⟩

theorem landing_ne_zero {w h : Nat} {p : Player} {b : Board} {mine opp next c : Nat}
    (hs : Shows w h p b mine opp next) : landing h next c ≠ 0 ↔ b.Legal w h c := by
  rw [ne_zero_iff]
  constructor
  · intro ⟨i, hi⟩
    obtain ⟨c', r, hr, rfl⟩ := exists_bit h i
    exact ((testBit_landing hs hr).1 hi).1
  · intro hl
    exact ⟨bit h c (b c).length, (testBit_landing hs (hs.fits.height c)).2 ⟨hl, rfl, rfl⟩⟩

/-- The landing cell of a column that isn't full is one bit. -/
theorem testBit_landing' {w h : Nat} {p : Player} {b : Board} {mine opp next c i : Nat}
    (hs : Shows w h p b mine opp next) (hl : b.Legal w h c) :
    (landing h next c).testBit i = true ↔ i = bit h c (b c).length := by
  obtain ⟨c', r, hr, rfl⟩ := exists_bit h i
  rw [testBit_landing hs hr, bit_inj hr (hs.fits.height c)]
  simp [hl]

theorem testBit_after {w h : Nat} {p q : Player} {b : Board} {mine opp next c : Nat}
    (hs : Shows w h p b mine opp next) (hl : b.Legal w h c) :
    ∀ c' r, r ≤ h → ((after next (landing h next c)).testBit (bit h c' r) = true ↔
      c' < w ∧ r = ((b.drop q c) c').length) := by
  intro c' r hr
  have hlen := hl.2
  have hshift : ((landing h next c) <<< 1).testBit (bit h c' r) = true ↔
      c' = c ∧ r = (b c).length + 1 := by
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, testBit_landing' hs hl]
    rw [← bit_inj hr (show (b c).length + 1 ≤ h by omega), bit_up]
    omega
  have hland := testBit_landing' (i := bit h c' r) hs hl
  rw [bit_inj hr (by omega)] at hland
  have hnext := hs.next c' r hr
  have key : (after next (landing h next c)).testBit (bit h c' r) =
      ((next.testBit (bit h c' r) ^^ (landing h next c).testBit (bit h c' r)) ^^
        ((landing h next c) <<< 1).testBit (bit h c' r)) := by
    rw [after, xor_eq, xor_eq, shl_eq, Nat.testBit_xor, Nat.testBit_xor]
  rw [key]
  by_cases e : c' = c
  · subst e
    rw [Board.drop_same, List.length_append, List.length_singleton]
    have hc := hl.1
    by_cases e1 : r = (b c').length
    · have a1 := hnext.2 ⟨hc, e1⟩
      have a2 := hland.2 ⟨rfl, e1⟩
      have a3 : ((landing h next c') <<< 1).testBit (bit h c' r) = false := by
        rw [Bool.eq_false_iff]; intro hh; have := (hshift.1 hh).2; omega
      rw [a1, a2, a3, show ((true ^^ true) ^^ false) = false from rfl]
      simp only [Bool.false_eq_true, false_iff]
      omega
    · have a1 : next.testBit (bit h c' r) = false := by
        rw [Bool.eq_false_iff]; intro hh; exact e1 (hnext.1 hh).2
      have a2 : (landing h next c').testBit (bit h c' r) = false := by
        rw [Bool.eq_false_iff]; intro hh; exact e1 (hland.1 hh).2
      rw [a1, a2, show ∀ x, ((false ^^ false) ^^ x) = x from by decide, hshift]
      simp [hc]
  · rw [Board.drop_ne _ _ e]
    have a2 : (landing h next c).testBit (bit h c' r) = false := by
      rw [Bool.eq_false_iff]; intro hh; exact e (hland.1 hh).1
    have a3 : ((landing h next c) <<< 1).testBit (bit h c' r) = false := by
      rw [Bool.eq_false_iff]; intro hh; exact e (hshift.1 hh).1
    rw [a2, a3]
    simpa using hnext

/-- The three numbers after a move of `p`. -/
theorem Shows.mine_moves {w h : Nat} {p : Player} {b : Board} {mine opp next c : Nat}
    (hs : Shows w h p b mine opp next) (hl : b.Legal w h c) :
    Shows w h p (b.drop p c) (Nat.lor mine (landing h next c)) opp (after next (landing h next c)) where
  fits := hs.fits.drop hl
  mine c' r hr := by
    rw [lor_eq, Nat.testBit_or, Bool.or_eq_true, hs.mine _ _ hr, testBit_landing' hs hl,
      bit_inj hr (hs.fits.height c), has_drop]
    simp
  opp c' r hr := by
    rw [hs.opp _ _ hr, has_drop]
    simp [Player.other_ne]
  next := testBit_after hs hl

/-- The three numbers after a move of the opponent. -/
theorem Shows.opp_moves {w h : Nat} {p : Player} {b : Board} {mine opp next c : Nat}
    (hs : Shows w h p b mine opp next) (hl : b.Legal w h c) :
    Shows w h p (b.drop p.other c) mine (Nat.lor opp (landing h next c))
      (after next (landing h next c)) where
  fits := hs.fits.drop hl
  mine c' r hr := by
    rw [hs.mine _ _ hr, has_drop]
    have : p ≠ p.other := fun e => p.other_ne e.symm
    simp [this]
  opp c' r hr := by
    rw [lor_eq, Nat.testBit_or, Bool.or_eq_true, hs.opp _ _ hr, testBit_landing' hs hl,
      bit_inj hr (hs.fits.height c), has_drop]
    simp
  next := testBit_after hs hl

/-- The empty board. -/
theorem shows_empty (w h : Nat) (p : Player) : Shows w h p .empty 0 0 (rows h 1 w) where
  fits := fits_empty w h
  mine c r _ := by simp [Board.Has, Board.empty]
  opp c r _ := by simp [Board.Has, Board.empty]
  next c r hr := by
    rw [testBit_rows (by omega) hr]
    simp only [Board.empty, List.length_nil]
    omega

theorem Shows.four_mine {w h : Nat} {p : Player} {b : Board} {mine opp next : Nat}
    (hs : Shows w h p b mine opp next) : four h mine = true ↔ b.Four w h p :=
  ⟨board_of_four hs.fits fun c r hr => (hs.mine c r hr).1,
   four_of_board fun c r hr => (hs.mine c r (by have := hs.fits.has hr; omega)).2 hr⟩

theorem Shows.four_opp {w h : Nat} {p : Player} {b : Board} {mine opp next : Nat}
    (hs : Shows w h p b mine opp next) : four h opp = true ↔ b.Four w h p.other :=
  ⟨board_of_four hs.fits fun c r hr => (hs.opp c r hr).1,
   four_of_board fun c r hr => (hs.opp c r (by have := hs.fits.has hr; omega)).2 hr⟩

end Connect4
