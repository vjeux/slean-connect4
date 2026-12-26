import Connect4.Pairs

/-!
# Two columns that switch

In a column with an odd number of empty cells, answering on top goes wrong at the end: the opponent gets the last
cell, and there's nothing on top of it. If there are two such columns, `i` and `j`, that's no harm: when the opponent
fills one of them, `p` puts a disc into the other one. That one has an even number of empty cells after it, and `p`
goes on answering on top there. Only, from this disc on it's the opponent who gets the cells that would have been for
`p`, and the other way around.
-/

namespace Connect4

/-- The cells of the opponent before the switch: every second one, down from the top. The others are for `p`. -/
def Odd (h r : Nat) : Prop := (h - 1 - r) % 2 = 0

section

variable (h : Nat) (p : Player) (s : Board)

/-- Column `c` before the switch, up to row `z`. -/
def Normal (b : Board) (c z : Nat) : Prop := ∀ r, (s c).length ≤ r → r < z →
  (Odd h r → b.Has p.other c r) ∧ (¬Odd h r → b.Has p c r)

/-- Column `c` after the switch, from row `y` up to row `z`. -/
def Switched (b : Board) (c y z : Nat) : Prop := ∀ r, y ≤ r → r < z →
  (Odd h r → b.Has p c r) ∧ (¬Odd h r → b.Has p.other c r)

/-- Column `d` is full, and there was a switch in row `y` of column `c`. -/
structure Done (c d : Nat) (b : Board) (y : Nat) : Prop where
  full : (b d).length = h
  normal : Normal h p s b d h
  start : (s c).length ≤ y
  odd : Odd h y
  below : Normal h p s b c y
  above : Switched h p b c y (b c).length
  length : y < (b c).length ∧ (b c).length ≤ h ∧ (h - (b c).length) % 2 = 0

/-- Column `c` is as if there never would be a switch, and it isn't full. -/
structure Waiting (c : Nat) (b : Board) : Prop where
  normal : Normal h p s b c (b c).length
  length : (s c).length ≤ (b c).length ∧ (b c).length < h ∧ Odd h (b c).length

/-- What holds for the two columns before each move of the opponent. -/
def State (i j : Nat) (b : Board) : Prop :=
  (Waiting h p s i b ∧ Waiting h p s j b) ∨ (∃ y, Done h p s i j b y) ∨ ∃ y, Done h p s j i b y

/-- What holds after each move of the opponent, for column `c` and the other one, `d`. -/
structure Rules (c d : Nat) (b : Board) : Prop where
  full : ∀ r x, (s c).length ≤ r → r < h → ¬Odd h r → b.Has p.other c r →
    (s d).length ≤ x → x < h → ¬Odd h x → b.Has p d x
  under : ∀ r r', (s c).length ≤ r → r < r' → r' < h → ¬Odd h r → Odd h r' → b.Has p.other c r' → b.Has p c r
  apart : ∀ r, (s c).length ≤ r → r + 1 < h → b.Has p.other c r → ¬b.Has p.other c (r + 1)

end

variable {h : Nat} {p : Player} {s b : Board} {c d : Nat}

theorem not_theirs (hh : b.Has p c d) : ¬b.Has p.other c d := not_has_both hh

theorem Waiting.rules {d' : Nat} (hw : Waiting h p s c b) : Rules h p s c d' b where
  full r x h1 _ h3 h4 := (not_has_both ((hw.normal r h1 h4.lt).2 h3) h4).elim
  under r r' h1 h2 _ h4 _ h6 := (hw.normal r h1 (Nat.lt_trans h2 h6.lt)).2 h4
  apart r h1 h2 h3 h4 := by
    have l3 := h3.lt
    have l4 := h4.lt
    by_cases k : Odd h r
    · exact not_has_both ((hw.normal (r + 1) (by omega) l4).2 (by unfold Odd at *; omega)) h4
    · exact not_has_both ((hw.normal r h1 l3).2 k) h3

theorem Done.rules {y : Nat} (hd : Done h p s c d b y) : Rules h p s c d b where
  full r x _ _ _ _ h5 h6 h7 := (hd.normal x h5 h6).2 h7
  under r r' h1 h2 _ h4 h5 h6 := by
    by_cases k : r' < y
    · exact (hd.below r h1 (by omega)).2 h4
    · exact (not_has_both ((hd.above r' (by omega) h6.lt).1 h5) h6).elim
  apart r h1 h2 h3 h4 := by
    have l3 := h3.lt
    have l4 := h4.lt
    have := hd.odd
    by_cases k : Odd h r
    · by_cases k' : y ≤ r
      · exact not_has_both ((hd.above r k' l3).1 k) h3
      · exact not_has_both ((hd.below (r + 1) (by omega) (by unfold Odd at *; omega)).2 (by unfold Odd at *; omega)) h4
    · by_cases k' : y ≤ r + 1
      · exact not_has_both ((hd.above (r + 1) k' l4).1 (by unfold Odd at *; omega)) h4
      · exact not_has_both ((hd.below r h1 (by omega)).2 k) h3

theorem Done.rules' {y : Nat} (hd : Done h p s c d b y) : Rules h p s d c b where
  full r x h1 h2 h3 h4 _ _ _ := (not_has_both ((hd.normal r h1 h2).2 h3) h4).elim
  under r r' h1 h2 h3 h4 _ _ := (hd.normal r h1 (by omega)).2 h4
  apart r h1 h2 h3 h4 := by
    by_cases k : Odd h r
    · exact not_has_both ((hd.normal (r + 1) (by omega) h2).2 (by unfold Odd at *; omega)) h4
    · exact not_has_both ((hd.normal r h1 (by omega)).2 k) h3

theorem State.rules {i j : Nat} (hs : State h p s i j b) : Rules h p s i j b ∧ Rules h p s j i b := by
  rcases hs with ⟨h1, h2⟩ | ⟨y, h1⟩ | ⟨y, h1⟩
  · exact ⟨h1.rules, h2.rules⟩
  · exact ⟨h1.rules, h1.rules'⟩
  · exact ⟨h1.rules', h1.rules⟩

/-- Discs in other columns change nothing. -/
theorem Rules.congr {b' : Board} (hr : Rules h p s c d b) (hc : b' c = b c) (hd : b' d = b d) : Rules h p s c d b' := by
  have e : ∀ q r, b'.Has q c r ↔ b.Has q c r := fun q r => by unfold Board.Has; rw [hc]
  have e' : ∀ q r, b'.Has q d r ↔ b.Has q d r := fun q r => by unfold Board.Has; rw [hd]
  exact ⟨fun r x => by rw [e, e']; exact hr.full r x, fun r r' => by rw [e, e]; exact hr.under r r',
    fun r => by rw [e, e]; exact hr.apart r⟩

theorem State.congr {i j : Nat} {b' : Board} (hs : State h p s i j b) (hi : b' i = b i) (hj : b' j = b j) :
    State h p s i j b' := by
  have e : ∀ q r, b'.Has q i r ↔ b.Has q i r := fun q r => by unfold Board.Has; rw [hi]
  have e' : ∀ q r, b'.Has q j r ↔ b.Has q j r := fun q r => by unfold Board.Has; rw [hj]
  rcases hs with ⟨⟨h1, h2⟩, h3, h4⟩ | ⟨y, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨y, h1, h2, h3, h4, h5, h6, h7⟩
  · refine .inl ⟨⟨?_, by rw [hi]; exact h2⟩, ⟨?_, by rw [hj]; exact h4⟩⟩
    · rw [hi]; intro r; rw [e, e]; exact h1 r
    · rw [hj]; intro r; rw [e', e']; exact h3 r
  · refine .inr (.inl ⟨y, by rw [hj]; exact h1, ?_, h3, h4, ?_, ?_, by rw [hi]; exact h7⟩)
    · intro r; rw [e', e']; exact h2 r
    · intro r; rw [e, e]; exact h5 r
    · rw [hi]; intro r; rw [e, e]; exact h6 r
  · refine .inr (.inr ⟨y, by rw [hi]; exact h1, ?_, h3, h4, ?_, ?_, by rw [hj]; exact h7⟩)
    · intro r; rw [e, e]; exact h2 r
    · intro r; rw [e', e']; exact h5 r
    · rw [hj]; intro r; rw [e', e']; exact h6 r

theorem Normal.mono {b' : Board} {z : Nat} (hn : Normal h p s b c z) (hb : ∀ q r, b.Has q c r → b'.Has q c r) :
    Normal h p s b' c z := fun r h1 h2 => ⟨fun k => hb _ _ ((hn r h1 h2).1 k), fun k => hb _ _ ((hn r h1 h2).2 k)⟩

/-- Column `d` has no switch, so the other column doesn't matter. -/
theorem Waiting.rules_of {b' : Board} {d' : Nat} (hw : Waiting h p s c b) (e : b' c = b c) :
    Rules h p s c d' b' := by
  refine Waiting.rules ⟨?_, by rw [e]; exact hw.length⟩
  rw [e]
  intro r h1 h2
  unfold Board.Has
  rw [e]
  exact hw.normal r h1 h2

/-- The opponent moves in column `c`, and both columns are waiting. -/
theorem Waiting.move (hcd : c ≠ d) (hc : Waiting h p s c b) (hd : Waiting h p s d b) :
    Rules h p s c d (b.drop p.other c) ∧ Rules h p s d c (b.drop p.other c) ∧
    (((b c).length + 1 < h ∧ Waiting h p s c ((b.drop p.other c).drop p c) ∧
        Waiting h p s d ((b.drop p.other c).drop p c)) ∨
      ((b c).length + 1 = h ∧ Done h p s d c ((b.drop p.other c).drop p d) (b d).length)) := by
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hc
  obtain ⟨hd1, hd2, hd3, hd4⟩ := hd
  have old : ∀ e q x r, b.Has q x r → ((b.drop p.other c).drop p e).Has q x r := fun e q x r hh =>
    has_drop.2 (.inl (has_drop.2 (.inl hh)))
  -- column `c` with the new disc
  have hn : Normal h p s (b.drop p.other c) c ((b c).length + 1) := by
    intro r h1 h2
    by_cases e : r = (b c).length
    · subst e
      exact ⟨fun _ => has_drop.2 (.inr ⟨rfl, rfl, rfl⟩), fun k => (k hc4).elim⟩
    · exact hc1.mono (fun q r hh => has_drop.2 (.inl hh)) r h1 (by omega)
  have ld : (b.drop p.other c) d = b d := Board.drop_ne _ _ (Ne.symm hcd)
  refine ⟨⟨fun r x h1 _ h3 h4 _ _ _ => ?_, fun r r' h1 h2 _ h4 _ h6 => ?_, fun r h1 _ h3 h4 => ?_⟩,
    Waiting.rules_of (b := b) ⟨hd1, hd2, hd3, hd4⟩ ld, ?_⟩
  · have := h4.lt
    rw [length_drop_same] at this
    exact (not_has_both ((hn r h1 this).2 h3) h4).elim
  · have := h6.lt
    rw [length_drop_same] at this
    exact (hn r h1 (by omega)).2 h4
  · have l4 := h4.lt
    rw [length_drop_same] at l4
    by_cases k : Odd h r
    · exact not_has_both ((hn (r + 1) (by omega) l4).2 (by unfold Odd at *; omega)) h4
    · exact not_has_both ((hn r h1 (by omega)).2 k) h3
  · by_cases k : (b c).length + 1 < h
    · refine .inl ⟨k, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [length_drop_same, length_drop_same]
        intro r h1 h2
        by_cases e : r = (b c).length + 1
        · subst e
          refine ⟨fun k' => ?_, fun _ => has_drop.2 (.inr ⟨rfl, rfl, (length_drop_same _ _ _).symm⟩)⟩
          unfold Odd at *; omega
        · exact hn.mono (fun q r hh => has_drop.2 (.inl hh)) r h1 (by omega)
      · rw [length_drop_same, length_drop_same]; unfold Odd at *; omega
      · rw [length_drop_ne _ _ (Ne.symm hcd), ld]; exact hd1.mono (old c · d ·)
      · rw [length_drop_ne _ _ (Ne.symm hcd), ld]; exact ⟨hd2, hd3, hd4⟩
    · have k : (b c).length + 1 = h := by omega
      have l : (((b.drop p.other c).drop p d) d).length = (b d).length + 1 := by rw [length_drop_same, ld]
      refine .inr ⟨k, by rw [length_drop_ne _ _ hcd, length_drop_same]; exact k, ?_, hd2, hd4,
        hd1.mono (old d · d ·), ?_, by rw [l]; unfold Odd at *; omega⟩
      · rw [k] at hn; exact hn.mono fun q r hh => has_drop.2 (.inl hh)
      · rw [l]
        intro r h1 h2
        have : r = (b d).length := by omega
        subst this
        exact ⟨fun _ => has_drop.2 (.inr ⟨rfl, rfl, by rw [ld]⟩), fun k => (k hd4).elim⟩

/-- The opponent moves in column `c`, after the switch there. -/
theorem Done.move {y : Nat} (hcd : c ≠ d) (hd : Done h p s c d b y) (hlt : (b c).length < h) :
    Rules h p s c d (b.drop p.other c) ∧ Rules h p s d c (b.drop p.other c) ∧ (b c).length + 1 < h ∧
      Done h p s c d ((b.drop p.other c).drop p c) y := by
  have hodd : ¬Odd h (b c).length := by have := hd.length; unfold Odd; omega
  have h1 : (b c).length + 1 < h := by have := hd.length; omega
  have ld : (b.drop p.other c) d = b d := Board.drop_ne _ _ (Ne.symm hcd)
  have old : ∀ q x r, b.Has q x r → (b.drop p.other c).Has q x r := fun q x r hh => has_drop.2 (.inl hh)
  have old' : ∀ q x r, b.Has q x r → ((b.drop p.other c).drop p c).Has q x r := fun q x r hh =>
    has_drop.2 (.inl (old q x r hh))
  have habove : Switched h p (b.drop p.other c) c y ((b c).length + 1) := by
    intro r h1 h2
    by_cases e : r = (b c).length
    · subst e
      exact ⟨fun k => (hodd k).elim, fun _ => has_drop.2 (.inr ⟨rfl, rfl, rfl⟩)⟩
    · have := hd.above r h1 (by omega)
      exact ⟨fun k => old _ _ _ (this.1 k), fun k => old _ _ _ (this.2 k)⟩
  have hnorm : Normal h p s (b.drop p.other c) d h := hd.normal.mono (old · d ·)
  have hbelow : Normal h p s (b.drop p.other c) c y := hd.below.mono (old · c ·)
  refine ⟨⟨fun r x _ _ _ _ h5 h6 h7 => (hnorm x h5 h6).2 h7, fun r r' h1 h2 _ h4 h5 h6 => ?_,
    fun r h1 _ h3 h4 => ?_⟩, ⟨fun r x h1 h2 h3 h4 _ _ _ => (not_has_both ((hnorm r h1 h2).2 h3) h4).elim,
    fun r r' h1 h2 h3 h4 _ _ => (hnorm r h1 (by omega)).2 h4, fun r h1 h2 h3 h4 => ?_⟩, h1, ?_⟩
  · by_cases k : r' < y
    · exact (hbelow r h1 (by omega)).2 h4
    · have := h6.lt
      rw [length_drop_same] at this
      exact (not_has_both ((habove r' (by omega) this).1 h5) h6).elim
  · have l3 := h3.lt
    have l4 := h4.lt
    rw [length_drop_same] at l3 l4
    have := hd.odd
    by_cases k : Odd h r
    · by_cases k' : y ≤ r
      · exact not_has_both ((habove r k' l3).1 k) h3
      · exact not_has_both ((hbelow (r + 1) (by omega) (by unfold Odd at *; omega)).2 (by unfold Odd at *; omega)) h4
    · by_cases k' : y ≤ r + 1
      · exact not_has_both ((habove (r + 1) k' l4).1 (by unfold Odd at *; omega)) h4
      · exact not_has_both ((hbelow r h1 (by omega)).2 k) h3
  · by_cases k : Odd h r
    · exact not_has_both ((hnorm (r + 1) (by omega) h2).2 (by unfold Odd at *; omega)) h4
    · exact not_has_both ((hnorm r h1 (by omega)).2 k) h3
  · have l : (((b.drop p.other c).drop p c) c).length = (b c).length + 2 := by simp
    refine ⟨by rw [length_drop_ne _ _ (Ne.symm hcd), ld]; exact hd.full, hd.normal.mono (old' · d ·), hd.start,
      hd.odd, hd.below.mono (old' · c ·), ?_, by rw [l]; have := hd.length; omega⟩
    rw [l]
    intro r h1 h2
    by_cases e : r = (b c).length + 1
    · subst e
      refine ⟨fun _ => has_drop.2 (.inr ⟨rfl, rfl, (length_drop_same _ _ _).symm⟩), fun k => ?_⟩
      unfold Odd at *; omega
    · have := habove r h1 (by omega)
      exact ⟨fun k => has_drop.2 (.inl (this.1 k)), fun k => has_drop.2 (.inl (this.2 k))⟩

/-- A round in the two columns. -/
theorem State.move {i j w : Nat} (hij : i ≠ j) (hs : State h p s i j b) (hjw : j < w) (hiw : i < w)
    (hc : b.Legal w h c) (hx : c = i ∨ c = j) :
    (Rules h p s i j (b.drop p.other c) ∧ Rules h p s j i (b.drop p.other c)) ∧
      ∃ d, (d = i ∨ d = j) ∧ (b.drop p.other c).Legal w h d ∧ State h p s i j ((b.drop p.other c).drop p d) := by
  have top : (b c).length + 1 < h → (b.drop p.other c).Legal w h c := fun k => ⟨hc.1, by rwa [length_drop_same]⟩
  rcases hs with ⟨h1, h2⟩ | ⟨y, h1⟩ | ⟨y, h1⟩
  · rcases hx with rfl | rfl
    · obtain ⟨r1, r2, ⟨k, w1, w2⟩ | ⟨k, k'⟩⟩ := h1.move hij h2
      · exact ⟨⟨r1, r2⟩, c, .inl rfl, top k, .inl ⟨w1, w2⟩⟩
      · refine ⟨⟨r1, r2⟩, j, .inr rfl, ⟨hjw, ?_⟩, .inr (.inr ⟨_, k'⟩)⟩
        rw [length_drop_ne _ _ (Ne.symm hij)]; exact h2.length.2.1
    · obtain ⟨r1, r2, ⟨k, w1, w2⟩ | ⟨k, k'⟩⟩ := h2.move (Ne.symm hij) h1
      · exact ⟨⟨r2, r1⟩, c, .inr rfl, top k, .inl ⟨w2, w1⟩⟩
      · refine ⟨⟨r2, r1⟩, i, .inl rfl, ⟨hiw, ?_⟩, .inr (.inl ⟨_, k'⟩)⟩
        rw [length_drop_ne _ _ hij]; exact h1.length.2.1
  · rcases hx with rfl | rfl
    · obtain ⟨r1, r2, k, k'⟩ := h1.move hij hc.2
      exact ⟨⟨r1, r2⟩, c, .inl rfl, top k, .inr (.inl ⟨y, k'⟩)⟩
    · have := h1.full; have := hc.2; omega
  · rcases hx with rfl | rfl
    · have := h1.full; have := hc.2; omega
    · obtain ⟨r1, r2, k, k'⟩ := h1.move (Ne.symm hij) hc.2
      exact ⟨⟨r2, r1⟩, c, .inr rfl, top k, .inr (.inr ⟨y, k'⟩)⟩

/-! ## At the end of the game -/

/-- What the two columns look like on a full board: the switch was in row `y` of column `c`. -/
def Final (h : Nat) (p : Player) (s : Board) (c d : Nat) (b : Board) : Prop :=
  ∃ y, (s c).length ≤ y ∧ y < h ∧ Odd h y ∧ Normal h p s b d h ∧ Normal h p s b c y ∧ Switched h p b c y h

theorem Done.final {y : Nat} (hd : Done h p s c d b y) (hc : h ≤ (b c).length) : Final h p s c d b := by
  have e : (b c).length = h := Nat.le_antisymm hd.length.2.1 hc
  have k := hd.above
  rw [e] at k
  exact ⟨y, hd.start, by have := hd.length.1; omega, hd.odd, hd.normal, hd.below, k⟩

theorem State.final {i j : Nat} (hs : State h p s i j b) (hi : h ≤ (b i).length) (hj : h ≤ (b j).length) :
    Final h p s i j b ∨ Final h p s j i b := by
  rcases hs with ⟨h1, _⟩ | ⟨y, h1⟩ | ⟨y, h1⟩
  · have := h1.length; omega
  · exact .inl (h1.final hi)
  · exact .inr (h1.final hj)

theorem State.le {i j : Nat} (hs : State h p s i j b) (hi : (s i).length ≤ h) (hj : (s j).length ≤ h) :
    (s i).length ≤ (b i).length ∧ (s j).length ≤ (b j).length := by
  rcases hs with ⟨h1, h2⟩ | ⟨y, h1⟩ | ⟨y, h1⟩
  · exact ⟨h1.length.1, h2.length.1⟩
  · have := h1.start; have := h1.length; have := h1.full; omega
  · have := h1.start; have := h1.length; have := h1.full; omega

/-! ## The cells of the two columns, as numbers -/

theorem testBit_odds : ∀ (n r : Nat), (odds n).testBit r = true ↔ r < n ∧ (n - 1 - r) % 2 = 0 := by
  intro n
  induction n with
  | zero => exact fun r => by rw [show odds 0 = 0 from rfl]; simp
  | succ n ih =>
    intro r
    have e : odds (n + 1) = (2 ^ (n + 1) - 1) ^^^ odds n := rfl
    have k := ih r
    rw [e, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    by_cases h1 : r < n + 1
    · rw [decide_eq_true h1]
      cases hb : (odds n).testBit r with
      | true =>
        have := k.1 hb
        simp only [Bool.xor_self, Bool.false_eq_true, false_iff]
        omega
      | false =>
        have : ¬(r < n ∧ (n - 1 - r) % 2 = 0) := fun k' => by rw [k.2 k'] at hb; cases hb
        simp only [Bool.xor_false, true_iff]
        omega
    · have : (odds n).testBit r = false := by
        rw [Bool.eq_false_iff]; intro k'; have := (k.1 k').1; omega
      rw [decide_eq_false h1, this]
      simp only [Bool.xor_self, Bool.false_eq_true, false_iff]
      omega

theorem testBit_in_column {c' r x : Nat} (hx : ∀ i, x.testBit i = true → i ≤ h) (hr : r ≤ h) :
    (x <<< (c * (h + 1))).testBit (bit h c' r) = true ↔ c' = c ∧ x.testBit r = true := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    have : bit h c' r = bit h c (bit h c' r - c * (h + 1)) := by simp only [bit] at *; omega
    obtain ⟨rfl, e⟩ := (bit_inj hr (hx _ h2)).1 this
    rw [← e] at h2
    exact ⟨rfl, h2⟩
  · rintro ⟨rfl, h2⟩
    have : bit h c' r - c' * (h + 1) = r := by simp only [bit]; omega
    rw [this]
    exact ⟨by simp only [bit]; omega, h2⟩

theorem testBit_diff {x y i : Nat} :
    (x ^^^ (x &&& y)).testBit i = true ↔ x.testBit i = true ∧ ¬y.testBit i = true := by
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases x.testBit i <;> cases y.testBit i <;> simp

theorem testBit_cellsIf {k : Bool} {x i : Nat} :
    (cellsIf k x).testBit i = true ↔ k = true ∧ x.testBit i = true := by
  cases k <;> simp [cellsIf]

section

variable {w mine opp next : Nat} (hs : Shows w h p s mine opp next) (hl : s.Legal w h c)
include hs hl

theorem log2_landing : Nat.log2 (landing h next c) = bit h c (s c).length := by
  have : landing h next c = 2 ^ bit h c (s c).length := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Bool.eq_iff_iff, testBit_landing' hs hl, Nat.testBit_two_pow, decide_eq_true_eq]
    exact eq_comm
  rw [this, Nat.log2_two_pow]

theorem testBit_firsts {c' r : Nat} (hr : r ≤ h) : (firsts h next c).testBit (bit h c' r) = true ↔
    c' = c ∧ (s c).length ≤ r ∧ r < h ∧ Odd h r := by
  have e : firsts h next c = (column h h c ^^^ (column h h c &&& under h (Nat.log2 (landing h next c)))) &&&
    (odds h <<< (c * (h + 1))) := rfl
  rw [e, Nat.testBit_and, Bool.and_eq_true, testBit_diff, log2_landing hs hl, testBit_column (by omega) hr,
    testBit_under (hs.fits.height c) hr,
    testBit_in_column (fun i hi => by have := ((testBit_odds h i).1 hi).1; omega) hr, testBit_odds]
  unfold Odd
  constructor
  · rintro ⟨⟨⟨rfl, h1⟩, h2⟩, _, _, h3⟩
    exact ⟨rfl, Nat.le_of_not_lt fun k => h2 ⟨rfl, k⟩, h1, h3⟩
  · rintro ⟨rfl, h1, h2, h3⟩
    exact ⟨⟨⟨rfl, h2⟩, fun k => by omega⟩, rfl, h2, h3⟩

theorem testBit_seconds {c' r : Nat} (hr : r ≤ h) : (seconds h next c).testBit (bit h c' r) = true ↔
    c' = c ∧ (s c).length ≤ r ∧ r < h ∧ ¬Odd h r := by
  have e : seconds h next c = (column h h c ^^^ (column h h c &&& under h (Nat.log2 (landing h next c)))) ^^^
    ((column h h c ^^^ (column h h c &&& under h (Nat.log2 (landing h next c)))) &&&
      (odds h <<< (c * (h + 1)))) := rfl
  rw [e, testBit_diff, testBit_diff, log2_landing hs hl, testBit_column (by omega) hr,
    testBit_under (hs.fits.height c) hr,
    testBit_in_column (fun i hi => by have := ((testBit_odds h i).1 hi).1; omega) hr, testBit_odds]
  unfold Odd
  constructor
  · rintro ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩
    exact ⟨rfl, Nat.le_of_not_lt fun k => h2 ⟨rfl, k⟩, h1, fun k => h3 ⟨rfl, h1, k⟩⟩
  · rintro ⟨rfl, h1, h2, h3⟩
    exact ⟨⟨⟨rfl, h2⟩, fun k => by omega⟩, fun k => h3 k.2.2⟩

end

/-- The four cells of a line. -/
theorem testBit_line {d i x : Nat} :
    ((2 ^ i ||| 2 ^ (i + d)) ||| (2 ^ (i + 2 * d) ||| 2 ^ (i + 3 * d))).testBit x = true ↔
      ∃ k, k < 4 ∧ i + k * d = x := by
  simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ((rfl | rfl) | rfl | rfl)
    · exact ⟨0, by omega, by omega⟩
    · exact ⟨1, by omega, by omega⟩
    · exact ⟨2, by omega, rfl⟩
    · exact ⟨3, by omega, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    match k, hk with
    | 0, _ => exact .inl (.inl (by omega))
    | 1, _ => exact .inl (.inr (by omega))
    | 2, _ => exact .inr (.inl rfl)
    | 3, _ => exact .inr (.inr rfl)

/-- The cells below a line. -/
theorem testBit_below {d i x : Nat} (hx : ((under h i ||| under h (i + d)) ||| (under h (i + 2 * d) |||
    under h (i + 3 * d))).testBit x = true) : ∃ k, k < 4 ∧ (under h (i + k * d)).testBit x = true := by
  simp only [Nat.testBit_or, Bool.or_eq_true] at hx
  rcases hx with (hx | hx) | hx | hx
  · exact ⟨0, by omega, by simpa using hx⟩
  · exact ⟨1, by omega, by simpa using hx⟩
  · exact ⟨2, by omega, hx⟩
  · exact ⟨3, by omega, hx⟩

/-! ## The check -/

/-- A line of the opponent that `lateSwitch` says yes to: either it needs a switch in both columns, or `p` would have
a line by now. -/
theorem lateSwitch_sound {w mine opp next low i j d n fi si fj sj : Nat} {b' : Board}
    (hs : Shows w h p s mine opp next) (hli : s.Legal w h i) (hlj : s.Legal w h j) (hij : i ≠ j)
    (hfi : firsts h next i = fi) (hsi : seconds h next i = si) (hfj : firsts h next j = fj)
    (hsj : seconds h next j = sj)
    (hroom : ∀ c r, r ≤ h → low.testBit (bit h c r) = true → c < w ∧ r + 1 < h)
    (hf : Fits w h b') (hm : ∀ c r, r ≤ h → mine.testBit (bit h c r) = true → b'.Has p c r)
    (hab : ∀ c r r', low.testBit (bit h c r) = true → r < r' → b'.Has p.other c r' → b'.Has p c (r + 1))
    (hr : Rules h p s i j b' ∧ Rules h p s j i b') (hp4 : ¬b'.Four w h p)
    (hall : ∀ k, k < 4 → ∃ c r, r ≤ h ∧ n + k * d = bit h c r ∧ b'.Has p.other c r) :
    lateSwitch h mine low fi si fj sj d n ≠ true := by
  intro hlate
  obtain ⟨ri, rj⟩ := hr
  generalize hline : ((2 ^ n ||| 2 ^ (n + d)) ||| (2 ^ (n + 2 * d) ||| 2 ^ (n + 3 * d))) = line
  generalize hbelow : ((under h n ||| under h (n + d)) ||| (under h (n + 2 * d) ||| under h (n + 3 * d))) = below
  have hlate : pick (both (some? (line &&& si)) (some? (line &&& sj))) true (four h
      (((mine ||| (((low ||| (cellsIf (!(some? (line &&& si))) fi ||| cellsIf (!(some? (line &&& sj))) fj)) &&&
        below) <<< 1)) ||| cellsIf (some? (line &&& sj)) si) ||| cellsIf (some? (line &&& si)) sj)) = true := by
    subst hline hbelow; exact hlate
  -- the cells of a line are the opponent's
  have theirs : ∀ c r, r ≤ h → line.testBit (bit h c r) = true → b'.Has p.other c r := by
    intro c r hr hi
    rw [← hline] at hi
    obtain ⟨k, hk, e⟩ := testBit_line.1 hi
    obtain ⟨c', r', hr', e', hh⟩ := hall k hk
    obtain ⟨rfl, rfl⟩ := (bit_inj hr hr').1 (e.symm.trans e')
    exact hh
  -- if the line has a cell from after the switch, then `p` has all of those in the other column
  have key : ∀ {c c'} , s.Legal w h c → s.Legal w h c' → Rules h p s c c' b' →
      some? (line &&& seconds h next c) = true → ∀ x r, r ≤ h →
      (seconds h next c').testBit (bit h x r) = true → b'.Has p x r := by
    intro c c' hc hc' hrule ht x r hr hi
    obtain ⟨m, hm'⟩ := ne_zero_iff.1 (some?_iff.1 ht)
    rw [Nat.testBit_and, Bool.and_eq_true] at hm'
    obtain ⟨c₀, r₀, hr₀, rfl⟩ := exists_bit h m
    obtain ⟨rfl, k1, k2, k3⟩ := (testBit_seconds hs hc hr₀).1 hm'.2
    obtain ⟨rfl, k4, k5, k6⟩ := (testBit_seconds hs hc' hr).1 hi
    exact hrule.full r₀ r k1 k2 k3 (theirs _ _ hr₀ hm'.1) k4 k5 k6
  -- if it has none, then `p` has answered on top there
  have answered : ∀ {c c' : Nat}, s.Legal w h c → Rules h p s c c' b' → (!(some? (line &&& seconds h next c))) = true →
      ∀ x r r', r ≤ h → (firsts h next c).testBit (bit h x r) = true → line.testBit (bit h x r') = true →
        r' ≤ h → r < r' → b'.Has p x (r + 1) := by
    intro c c' hc hrule ht x r r' hr hi hl hr' hlt
    rw [Bool.not_eq_true', some?_eq_false] at ht
    obtain ⟨rfl, k1, k2, k3⟩ := (testBit_firsts hs hc hr).1 hi
    have hh := theirs _ _ hr' hl
    have := (hf.has hh).2
    have hodd : Odd h r' := by
      apply Classical.byContradiction
      intro k
      have : (line &&& seconds h next x).testBit (bit h x r') = true := by
        rw [Nat.testBit_and, hl, (testBit_seconds hs hc hr').2 ⟨rfl, by omega, this, k⟩]; rfl
      rw [ht] at this
      simp at this
    refine hrule.under (r + 1) r' (by omega) ?_ this ?_ hodd hh
    · unfold Odd at *; omega
    · unfold Odd at *; omega
  subst hfi hsi hfj hsj
  rw [pick_iff, both_iff] at hlate
  rcases hlate with ⟨⟨ti, tj⟩, _⟩ | ⟨_, hfour⟩
  · -- a cell from after the switch in both columns
    obtain ⟨m, hm'⟩ := ne_zero_iff.1 (some?_iff.1 tj)
    rw [Nat.testBit_and, Bool.and_eq_true] at hm'
    obtain ⟨c₀, r₀, hr₀, rfl⟩ := exists_bit h m
    exact not_has_both (key hli hlj ri ti _ _ hr₀ hm'.2) (theirs _ _ hr₀ hm'.1)
  · refine hp4 (board_of_four hf (fun c r hr hi => ?_) hfour)
    simp only [Nat.testBit_or, Bool.or_eq_true, testBit_cellsIf] at hi
    rcases hi with ((hi | hi) | ⟨tj, hi⟩) | ⟨ti, hi⟩
    · exact hm c r hr hi
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hi
      obtain ⟨h1, hi⟩ := hi
      obtain ⟨c', r', hr', e⟩ := exists_bit h (bit h c r - 1)
      rw [e, Nat.testBit_and, Bool.and_eq_true] at hi
      obtain ⟨hi, hu⟩ := hi
      -- the cell of the line above it
      rw [← hbelow] at hu
      obtain ⟨k, hk, hu⟩ := testBit_below hu
      obtain ⟨c'', r'', hr'', e'', hh⟩ := hall k hk
      rw [e''] at hu
      obtain ⟨rfl, hlt⟩ := (testBit_under hr'' hr').1 hu
      have hl : line.testBit (bit h c' r'') = true := by
        rw [← hline]; exact testBit_line.2 ⟨k, hk, e''⟩
      have := (hf.has hh).2
      have : bit h c r = bit h c' (r' + 1) := by rw [bit_up]; omega
      obtain ⟨rfl, rfl⟩ := (bit_inj hr (by omega)).1 this
      simp only [Nat.testBit_or, Bool.or_eq_true, testBit_cellsIf] at hi
      rcases hi with hi | ⟨ti, hi⟩ | ⟨tj, hi⟩
      · exact hab c r' r'' hi hlt hh
      · exact answered hli ri ti c r' r'' hr' hi hl hr'' hlt
      · exact answered hlj rj tj c r' r'' hr' hi hl hr'' hlt
    · exact key hlj hli rj tj c r hr hi
    · exact key hli hlj ri ti c r hr hi

/-- `lineAnyway`: `p` has a line at the end if there was a switch in column `c`. -/
theorem lineAnyway_sound {w mine opp next ours : Nat} {b' : Board} (hs : Shows w h p s mine opp next)
    (hlc : s.Legal w h c) (hld : s.Legal w h d)
    (hline : lineAnyway h ours (firsts h next c) (seconds h next c) (seconds h next d) = true)
    (hf : Fits w h b') (ho : ∀ c r, r ≤ h → ours.testBit (bit h c r) = true → b'.Has p c r)
    (hfin : Final h p s c d b') : b'.Four w h p := by
  obtain ⟨y, h1, h2, h3, h4, h5, h6⟩ := hfin
  have hi := every_sound _ _ hline (bit h c y) ((testBit_firsts hs hlc (by omega)).2 ⟨rfl, h1, h2, h3⟩)
  refine board_of_four hf (fun x r hr hx => ?_) hi
  have hx : ((ours ||| seconds h next d) ||| ((seconds h next c &&& under h (bit h c y)) |||
      (firsts h next c ^^^ (firsts h next c &&& under h (bit h c y))))).testBit (bit h x r) = true := hx
  simp only [Nat.testBit_or, Bool.or_eq_true] at hx
  rcases hx with (hx | hx) | hx | hx
  · exact ho _ _ hr hx
  · obtain ⟨rfl, k1, k2, k3⟩ := (testBit_seconds hs hld hr).1 hx
    exact (h4 r k1 k2).2 k3
  · rw [Nat.testBit_and, Bool.and_eq_true] at hx
    obtain ⟨rfl, k1, k2, k3⟩ := (testBit_seconds hs hlc hr).1 hx.1
    exact (h5 r k1 ((testBit_under (by omega) hr).1 hx.2).2).2 k3
  · obtain ⟨hx, hu⟩ := testBit_diff.1 hx
    obtain ⟨rfl, k1, k2, k3⟩ := (testBit_firsts hs hlc hr).1 hx
    exact (h6 r (Nat.le_of_not_lt fun k => hu ((testBit_under (by omega) hr).2 ⟨rfl, k⟩)) k2).1 k3

end Connect4
