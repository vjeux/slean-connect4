import Connect4.TallChecker
import Connect4.Turns

/-!
# Wins for all heights at once: the positions

`Connect4/TallChecker.lean` is about not losing. This is the same for wins: a table says what `p` does in the lowest `k` rows of a board with
`k + 2 * j` rows, and in a column that has got to row `k`, `p` answers on top. Only one thing is kept of such a column, in `next`:

* row `k`: an even number of cells is empty. `p` has the top disc.
* row `k + 1`: an odd number is empty, and `p` has the top disc.
* row `k + 2`: the column is full, and the opponent has the top disc.

A position is settled if answering on top is enough from there on: that's the rule of `Connect4/Turns.lean`, for all heights at once. The line
for `p` can be below row `k`. Or it's in the top row, in four neighbouring columns that the opponent can't fill.
-/

namespace Connect4

local infixl:60 " &. " => Nat.land
local infixl:55 " |. " => Nat.lor
local infixl:58 " ^. " => Nat.xor
local infixl:75 " <<. " => Nat.shiftLeft
local infixl:75 " >>. " => Nat.shiftRight

/-- The cells that the opponent may have in the three rows from row `k` on, in the columns that have got there. On a disc of `p` in row
`k - 1` they get the rows `k` and `k + 2`. On one of their own there's a disc of `p`, and then they may get the rows `k + 1` and `k + 2`. -/
noncomputable def aboveTall (w k H mine opp : Nat) : Nat :=
  let top := rows H k w ^. rows H (Nat.sub k 1) w
  let a := mine &. top
  let b := opp &. top
  ((a <<. 1) |. (a <<. 3)) |. ((b <<. 2) |. (b <<. 3))

/-- The opponent has no line now, and none can come above row `k` with a disc that isn't on one of `p`. -/
noncomputable def quietTall (w k H mine opp : Nat) : Bool :=
  let v := opp ^. (opp &. (mine <<. 1))
  let n := opp |. aboveTall w k H mine opp
  both (Bool.not (hit 1 opp)) <|
  both (Bool.not (through (Nat.add H 1) n v)) <|
  both (Bool.not (through (Nat.add H 2) n v)) (Bool.not (through H n v))

/-- The cells up to row `k + 1` with an even number of cells between them and that row. -/
noncomputable def stripesTall (k H w : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun c x => x |. (odds (Nat.add k 2) <<. Nat.mul c (Nat.add H 1))) w

/-- The empty cells that the opponent may get in a column where `p` can't always answer on top. -/
noncomputable def freeTall (w k H mine opp : Nat) : Nat :=
  let f := rows H H w ^. (mine |. opp)
  f ^. (f &. ((opp &. (rows H k w ^. rows H (Nat.sub k 1) w)) <<. 1))

/-- No line for the opponent, if they get the cells `theirs`. A line needs one of the cells `loose`: those aren't on a disc of `p`. -/
noncomputable def noLines (H theirs loose : Nat) : Bool :=
  both (Bool.not (through (Nat.add H 1) theirs loose)) <|
  both (Bool.not (through (Nat.add H 2) theirs loose)) (Bool.not (through H theirs loose))

/-- Does `f` hold for one of the columns? -/
noncomputable def anyColumn (f : Nat → Bool) (w : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) false (fun c more => pick (f c) true more) w

/-- The columns with a cell in `x`, as a number with one bit for each. -/
noncomputable def columnsOf (H x w : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun c s => Bool.rec s (s |. (1 <<. c)) (some? (x &. column H H c))) w

/-- The columns in `N` have an odd number of empty cells. When the opponent has filled one of them, `p` moves in another one, and there the opponent may
get any cell of `free` from then on. `fills` has the columns that the opponent can fill. This can go on for `n` rounds. -/
noncomputable def turnsTall (w H fills loose free n : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool)
    (fun N theirs => both (noLines H theirs loose) (Nat.beq (N &. fills) 0))
    (fun _ more N theirs => both (noLines H theirs loose) <|
      columns (fun a => pick (picked (N &. fills) a)
        (anyColumn (fun f => both (picked (N ^. (1 <<. a)) f)
          (more ((N ^. (1 <<. a)) ^. (1 <<. f)) (theirs |. (free &. column H H f)))) w) true) w) n

/-- Does `p` win by answering on top? The opponent can't fill the columns in `c`, and there `p` always answers on top. That gives `p` a line. -/
noncomputable def steadyTall (w k H mine opp next c : Nat) : Bool :=
  let upTo := rows H (Nat.add k 1) w
  let row := upTo ^. rows H k w
  let room := next &. rows H k w
  let cells := among H c w
  let low := lowers (upTo ^. (upTo &. ((winning H mine &. upTo) >>. 1))) (Nat.add (Nat.div k 2) 1) room
  let l := low &. cells
  let ends := l |. (next &. cells)
  let odd := next &. stripesTall k H w
  let loose := (opp |. room) ^. ((opp |. room) &. (mine <<. 1))
  both (Nat.beq (ends &. (row <<. 1)) 0) <|
  both (Bool.or (four H ((mine |. (l <<. 1)) &. rows H k w)) (hit (Nat.add H 1) (ends &. row))) <|
  both (Nat.beq (((room &. (opp <<. 1)) &. (opp <<. 2)) &. (opp <<. 3)) 0) <|
  turnsTall w H (columnsOf H ((low |. next) &. (row <<. 1)) w) loose (freeTall w k H mine opp) (Nat.div w 2)
    (columnsOf H (odd ^. (odd &. cells)) w) (opp |. (low |. aboveTall w k H mine opp))

/-! ## Positions -/

/-- How a column stands: see above. -/
def stand (k h : Nat) (p : Player) (b : Board) (c : Nat) : Nat :=
  if (b c).length < k then (b c).length
  else if (b c).length < h then k + (h - (b c).length) % 2
  else if b.Has p.other c (h - 1) then k + 2 else k

/-- The three numbers show the lowest `k` rows of `b`. Above them, each disc of the opponent is on a disc of `p`, and `p` has the top disc of
every column that isn't full. -/
structure Towers (w k h : Nat) (p : Player) (b : Board) (mine opp next : Nat) : Prop where
  fits : Fits w h b
  mine : ∀ c r, r ≤ k + 3 → (mine.testBit (bit (k + 3) c r) = true ↔ r < k ∧ b.Has p c r)
  opp : ∀ c r, r ≤ k + 3 → (opp.testBit (bit (k + 3) c r) = true ↔ r < k ∧ b.Has p.other c r)
  next : ∀ c r, r ≤ k + 3 → (next.testBit (bit (k + 3) c r) = true ↔ c < w ∧ r = stand k h p b c)
  above : ∀ c r, k ≤ r → b.Has p.other c r → ∃ s, r = s + 1 ∧ b.Has p c s
  top : ∀ c, k ≤ (b c).length → (b c).length < h → ∃ s, (b c).length = s + 1 ∧ b.Has p c s
  -- a column where `p` has the disc in row `k - 1` goes on with one of the opponent, and `p` gets its last cell
  even : ∀ c, b.Has p c (k - 1) → (h - (b c).length) % 2 = 0 ∧ ¬b.Has p c k

section stand

variable {k h : Nat} {p : Player} {b : Board} {c : Nat}

theorem stand_low (hl : (b c).length < k) : stand k h p b c = (b c).length := by simp [stand, hl]

theorem stand_high (hl : k ≤ (b c).length) (hh : (b c).length < h) : stand k h p b c = k + (h - (b c).length) % 2 := by
  simp [stand, Nat.not_lt.2 hl, hh]

/-- Only the column itself counts. -/
theorem stand_congr {b' : Board} {c' : Nat} (e : b' c' = b c) : stand k h p b' c' = stand k h p b c := by
  have h1 : b'.Has p.other c' (h - 1) ↔ b.Has p.other c (h - 1) := by unfold Board.Has; rw [e]
  simp only [stand, h1, congrArg List.length e]

theorem stand_le : stand k h p b c ≤ k + 2 := by
  unfold stand
  repeat' split
  all_goals omega

theorem stand_ge (hl : k ≤ (b c).length) : k ≤ stand k h p b c := by
  unfold stand
  rw [ite_eq_right (Nat.not_lt.2 hl)]
  repeat' split
  all_goals omega

end stand

/-! ## The cells of the opponent -/

section lines

variable {w k h : Nat} {p : Player} {s b : Board} {mine opp next : Nat}

theorem testBit_top {c r : Nat} (hr : r ≤ k + 3) :
    (rows (k + 3) k w ^^^ rows (k + 3) (k - 1) w).testBit (bit (k + 3) c r) = true ↔ c < w ∧ k - 1 ≤ r ∧ r < k :=
  testBit_between (by omega) (by omega) hr

/-- A bit of row `k - 1`, moved up. -/
theorem testBit_top_up (hk : 1 ≤ k) {x n c r : Nat} (hc : c < w) (hr : r ≤ k + 3) (h1 : 1 ≤ n) (h2 : n ≤ 3) :
    ((x &&& (rows (k + 3) k w ^^^ rows (k + 3) (k - 1) w)) <<< n).testBit (bit (k + 3) c r) = true ↔
      x.testBit (bit (k + 3) c (k - 1)) = true ∧ r + 1 = k + n := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h3, h4⟩
    obtain ⟨c', r', hr', e'⟩ := exists_bit (k + 3) (bit (k + 3) c r - n)
    rw [e', Nat.testBit_and, Bool.and_eq_true, testBit_top hr'] at h4
    have : bit (k + 3) c r = bit (k + 3) c' (r' + n) := by simp only [bit] at *; omega
    obtain ⟨rfl, rfl⟩ := (bit_inj hr (by omega)).1 this
    obtain ⟨h4, _, _, _⟩ := h4
    rw [show k - 1 = r' by omega]
    exact ⟨h4, by omega⟩
  · rintro ⟨h3, h4⟩
    have : bit (k + 3) c r - n = bit (k + 3) c (k - 1) := by simp only [bit]; omega
    refine ⟨by simp only [bit]; omega, ?_⟩
    rw [this, Nat.testBit_and, h3, (testBit_top (by omega)).2 ⟨hc, by omega, by omega⟩]
    rfl

/-- Where the opponent's discs above row `k` can be. -/
theorem testBit_aboveTall (hk : 1 ≤ k) {c r : Nat} (hc : c < w) (hr : r ≤ k + 3) :
    (aboveTall w k (k + 3) mine opp).testBit (bit (k + 3) c r) = true ↔
      (mine.testBit (bit (k + 3) c (k - 1)) = true ∧ (r = k ∨ r = k + 2)) ∨
      (opp.testBit (bit (k + 3) c (k - 1)) = true ∧ (r = k + 1 ∨ r = k + 2)) := by
  have e : aboveTall w k (k + 3) mine opp =
      (((mine &&& (rows (k + 3) k w ^^^ rows (k + 3) (k - 1) w)) <<< 1) |||
        ((mine &&& (rows (k + 3) k w ^^^ rows (k + 3) (k - 1) w)) <<< 3)) |||
      (((opp &&& (rows (k + 3) k w ^^^ rows (k + 3) (k - 1) w)) <<< 2) |||
        ((opp &&& (rows (k + 3) k w ^^^ rows (k + 3) (k - 1) w)) <<< 3)) := rfl
  rw [e, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true,
    testBit_top_up hk hc hr (by omega) (by omega), testBit_top_up hk hc hr (by omega) (by omega),
    testBit_top_up hk hc hr (by omega) (by omega), testBit_top_up hk hc hr (by omega) (by omega)]
  constructor
  · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩))
    · exact .inl ⟨h1, by omega⟩
    · exact .inl ⟨h1, by omega⟩
    · exact .inr ⟨h1, by omega⟩
    · exact .inr ⟨h1, by omega⟩
  · rintro (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩)
    · exact .inl (.inl ⟨h1, by omega⟩)
    · exact .inl (.inr ⟨h1, by omega⟩)
    · exact .inr (.inl ⟨h1, by omega⟩)
    · exact .inr (.inr ⟨h1, by omega⟩)

/-- Somebody has the disc in row `k - 1` of a column that has got to row `k`. -/
theorem has_top (hk : 1 ≤ k) {c : Nat} (hl : k ≤ (b c).length) : b.Has p c (k - 1) ∨ b.Has p.other c (k - 1) := by
  obtain ⟨q, hq⟩ : ∃ q, b.Has q c (k - 1) := ⟨(b c)[k - 1]'(by omega), List.getElem?_eq_getElem (by omega)⟩
  rcases Player.eq_or_eq_other p q with rfl | rfl
  · exact .inl hq
  · exact .inr hq

/-- A disc of the opponent in the three rows from row `k` on, if each of them is on a disc of `p`. -/
theorem above_bits (hk : 1 ≤ k) (hb : Fits w h b)
    (hmine : ∀ c r, r ≤ k + 3 → (mine.testBit (bit (k + 3) c r) = true ↔ r < k ∧ b.Has p c r))
    (hopp : ∀ c r, r ≤ k + 3 → (opp.testBit (bit (k + 3) c r) = true ↔ r < k ∧ b.Has p.other c r))
    (habove : ∀ c r, k ≤ r → b.Has p.other c r → ∃ s, r = s + 1 ∧ b.Has p c s)
    (heven : ∀ c, b.Has p c (k - 1) → ¬b.Has p c k)
    {c r : Nat} (hr : k ≤ r) (hr' : r < k + 3) (hh : b.Has p.other c r) :
    (aboveTall w k (k + 3) mine opp).testBit (bit (k + 3) c r) = true := by
  have hc := (hb.has hh).1
  have hl := hh.lt
  obtain ⟨t, ht, hh'⟩ := habove c r hr hh
  rw [testBit_aboveTall hk hc (by omega), hmine _ _ (by omega), hopp _ _ (by omega)]
  rcases has_top (p := p) hk (by omega : k ≤ (b c).length) with hq | hq
  · have : r ≠ k + 1 := by
      rintro rfl
      have : t = k := by omega
      subst this
      exact heven c hq hh'
    exact .inl ⟨⟨by omega, hq⟩, by omega⟩
  · refine .inr ⟨⟨by omega, hq⟩, ?_⟩
    have : r ≠ k := by
      rintro rfl
      have : t = r - 1 := by omega
      subst this
      exact not_has_both hh' hq
    omega

/-- Nothing of `p` is right below a disc that isn't on one. -/
theorem not_under (hmine : ∀ c r, r ≤ k + 3 → (mine.testBit (bit (k + 3) c r) = true ↔ r < k ∧ b.Has p c r)) {c r : Nat}
    (hr : r ≤ k + 3) (hno : ¬∃ t, r = t + 1 ∧ b.Has p c t) : ¬(mine <<< 1).testBit (bit (k + 3) c r) = true := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  rintro ⟨h1, h2⟩
  obtain ⟨c', r', hr', e⟩ := exists_bit (k + 3) (bit (k + 3) c r - 1)
  rw [e, hmine _ _ hr'] at h2
  have : bit (k + 3) c r = bit (k + 3) c' (r' + 1) := by rw [bit_up]; omega
  obtain ⟨rfl, rfl⟩ := (bit_inj hr (by omega)).1 this
  exact hno ⟨r', rfl, h2.2⟩

/-- If `quietTall` says yes, the opponent has no line, unless `p` has one, too. -/
theorem quietTall_sound (hk : 1 ≤ k) (hb : Fits w h b)
    (hmine : ∀ c r, r ≤ k + 3 → (mine.testBit (bit (k + 3) c r) = true ↔ r < k ∧ b.Has p c r))
    (hopp : ∀ c r, r ≤ k + 3 → (opp.testBit (bit (k + 3) c r) = true ↔ r < k ∧ b.Has p.other c r))
    (habove : ∀ c r, k ≤ r → b.Has p.other c r → ∃ s, r = s + 1 ∧ b.Has p c s)
    (heven : ∀ c, b.Has p c (k - 1) → ¬b.Has p c k)
    (hp : ¬b.Four w h p) (hq : quietTall w k (k + 3) mine opp = true) : ¬b.Four w h p.other := by
  have hq : hit 1 opp = false ∧ ∀ l : Slope, through (l.step (k + 3)) (opp ||| aboveTall w k (k + 3) mine opp)
      (opp ^^^ (opp &&& (mine <<< 1))) = false := by
    simp only [quietTall, both_iff, Bool.not_eq_true'] at hq
    exact ⟨hq.1, fun | .flat => hq.2.1 | .up => hq.2.2.1 | .down => hq.2.2.2⟩
  rw [four_iff_line hb]
  rintro (⟨x, r, h4⟩ | ⟨l, x, r, h4⟩)
  · have hr : r + 3 < k := by
      apply Classical.byContradiction
      intro hr
      obtain ⟨t, ht, hh⟩ := habove x (r + 3) (by omega) (h4 3 (by omega))
      have : t = r + 2 := by omega
      subst this
      exact not_has_both hh (h4 2 (by omega))
    have : hit 1 opp = true := hit_iff.2 ⟨bit (k + 3) x r,
      (hopp x r (by omega)).2 ⟨by omega, h4 0 (by omega)⟩,
      (hopp x (r + 1) (by omega)).2 ⟨by omega, h4 1 (by omega)⟩,
      (hopp x (r + 2) (by omega)).2 ⟨by omega, h4 2 (by omega)⟩,
      (hopp x (r + 3) (by omega)).2 ⟨by omega, h4 3 (by omega)⟩⟩
    simp [hq.1] at this
  · obtain ⟨i, hi, hno⟩ : ∃ i, i < 4 ∧ ¬∃ t, l.row r i = t + 1 ∧ b.Has p (x + i) t := by
      apply Classical.byContradiction
      intro H
      obtain ⟨r', h'⟩ := line_below (b := b) (p := p) (s := l) (c := x) (r := r)
        fun i hi => Classical.byContradiction fun h => H ⟨i, hi, h⟩
      exact hp ((four_iff_line hb).2 (.inr ⟨l, x, r', h'⟩))
    have hr : l.row r i < k := Nat.lt_of_not_le fun hr => hno (habove _ _ hr (h4 i hi))
    refine absurd (through_line (H := k + 3) (c := x) (r := r) l (fun j hj => ?_) ⟨i, hi, testBit_diff.2 ⟨?_, ?_⟩⟩)
      (by rw [hq.2 l]; simp)
    · have h5 := l.row_le (r := r) hj hi
      rw [Nat.testBit_or, Bool.or_eq_true]
      by_cases h6 : l.row r j < k
      · exact .inl ((hopp _ _ (by omega)).2 ⟨h6, h4 j hj⟩)
      · exact .inr (above_bits hk hb hmine hopp habove heven (by omega) (by omega) (h4 j hj))
    · exact (hopp _ _ (by omega)).2 ⟨hr, h4 i hi⟩
    · exact not_under hmine (by omega) hno

/-! ## Steady columns -/

/-- The free cells below row `k`. -/
theorem Towers.room (ht : Towers w k h p s mine opp next) {c r : Nat} (hr : r ≤ k + 3) :
    (next &&& rows (k + 3) k w).testBit (bit (k + 3) c r) = true ↔ c < w ∧ r = (s c).length ∧ (s c).length < k := by
  rw [Nat.testBit_and, Bool.and_eq_true, ht.next c r hr, testBit_rows (by omega) hr]
  constructor
  · rintro ⟨⟨h1, h2⟩, _, h3⟩
    by_cases hl : (s c).length < k
    · rw [stand_low hl] at h2; exact ⟨h1, h2, hl⟩
    · have := stand_ge (h := h) (p := p) (Nat.not_lt.1 hl); omega
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, by rw [stand_low h3]; exact h2⟩, h1, by omega⟩

/-- The opponent has no line in all that may come. -/
theorem Towers.no_line {G : Nat → Bool} {Lo : Nat → Nat → Prop} {l n : Nat} (hk : 1 ≤ k) (hpar : (h - k) % 2 = 0) (hkh : k ≤ h)
    (ht : Towers w k h p s mine opp next) (hq : ¬s.Four w h p.other)
    (hcalm : (((next &&& rows (k + 3) k w) &&& (opp <<< 1)) &&& (opp <<< 2)) &&& (opp <<< 3) = 0)
    (hlines : ∀ d : Slope, through (d.step (k + 3)) n
      ((opp ||| (next &&& rows (k + 3) k w)) ^^^ ((opp ||| (next &&& rows (k + 3) k w)) &&& (mine <<< 1))) = false)
    (hn : ∀ x r, r ≤ k + 3 → (opp ||| (l ||| aboveTall w k (k + 3) mine opp)).testBit (bit (k + 3) x r) = true ∨
      (G x = false ∧ (freeTall w k (k + 3) mine opp).testBit (bit (k + 3) x r) = true) → n.testBit (bit (k + 3) x r) = true)
    (hLo : ∀ x r, Lo x r → (r - (s x).length) % 2 = 0 ∧ ((s x).length < k → r < k + 3 → l.testBit (bit (k + 3) x r) = true))
    (hf : Fits w h b) (hb : Since w h p s G Lo b) (h4 : ¬b.Four w h p) : ¬b.Four w h p.other := by
  have old : ∀ x r, r < (s x).length → b.Has p.other x r → s.Has p.other x r := by
    intro x r hr hh
    obtain ⟨q, k⟩ : ∃ q, s.Has q x r := ⟨(s x)[r], List.getElem?_eq_getElem hr⟩
    rcases Player.eq_or_eq_other p q with rfl | rfl
    · exact absurd hh (not_has_both (hb.old _ _ _ k))
    · exact k
  -- a column that has got to row `k` goes on on a disc of `p`
  have ontop : ∀ x, k ≤ (s x).length → (s x).length < h → ∃ t, (s x).length = t + 1 ∧ b.Has p x t := fun x h1 h2 => by
    obtain ⟨t, e, hh⟩ := ht.top x h1 h2
    exact ⟨t, e, hb.old _ _ _ hh⟩
  rw [four_iff_line hf]
  rintro (⟨x, r, h4'⟩ | ⟨d, x, r, h4'⟩)
  · -- on top of each other
    have h3 := h4' 3 (by omega)
    have hfit := hf.has h3
    by_cases hr : r + 3 < (s x).length
    · exact hq ((four_iff_line ht.fits).2 (.inl ⟨x, r, fun i hi => old x _ (by omega) (h4' i hi)⟩))
    · have hr' : r + 3 = (s x).length := (hb.new x _ h3 (by omega)).resolve_right fun ⟨t, e, k⟩ => by
        have : t = r + 2 := by omega
        subst this
        exact not_has_both k (h4' 2 (by omega))
      by_cases hl : (s x).length < k
      · have h0 := (ht.opp x r (by omega)).2 ⟨by omega, old x r (by omega) (h4' 0 (by omega))⟩
        have h1 := (ht.opp x (r + 1) (by omega)).2 ⟨by omega, old x _ (by omega) (h4' 1 (by omega))⟩
        have h2 := (ht.opp x (r + 2) (by omega)).2 ⟨by omega, old x _ (by omega) (h4' 2 (by omega))⟩
        have hi : ((((next &&& rows (k + 3) k w) &&& (opp <<< 1)) &&& (opp <<< 2)) &&& (opp <<< 3)).testBit
            (bit (k + 3) x (s x).length) = true := by
          rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and, (ht.room (by omega)).2 ⟨hfit.1, rfl, hl⟩, ← hr',
            Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
            show bit (k + 3) x (r + 3) - 1 = bit (k + 3) x (r + 2) from rfl,
            show bit (k + 3) x (r + 3) - 2 = bit (k + 3) x (r + 1) from rfl,
            show bit (k + 3) x (r + 3) - 3 = bit (k + 3) x r from rfl, h0, h1, h2]
          have : bit (k + 3) x (r + 3) = bit (k + 3) x r + 3 := rfl
          simp [this]
        rw [hcalm] at hi
        simp at hi
      · obtain ⟨t, e, hh⟩ := ontop x (by omega) (by omega)
        have : t = r + 2 := by omega
        subst this
        exact not_has_both hh (h4' 2 (by omega))
  · -- a disc that isn't on one of `p`
    obtain ⟨i, hi, hno⟩ : ∃ i, i < 4 ∧ ¬∃ t, d.row r i = t + 1 ∧ b.Has p (x + i) t := by
      apply Classical.byContradiction
      intro H
      obtain ⟨r', h'⟩ := line_below (b := b) (p := p) (s := d) (c := x) (r := r)
        fun i hi => Classical.byContradiction fun k => H ⟨i, hi, k⟩
      exact h4 ((four_iff_line hf).2 (.inr ⟨d, x, r', h'⟩))
    -- it's below row `k`
    have hrk : d.row r i < k := by
      apply Nat.lt_of_not_le
      intro hr
      have hh := h4' i hi
      by_cases hl : d.row r i < (s (x + i)).length
      · obtain ⟨t, e, hh'⟩ := ht.above _ _ hr (old _ _ hl hh)
        exact hno ⟨t, e, hb.old _ _ _ hh'⟩
      · have e := (hb.new _ _ hh (by omega)).resolve_right hno
        obtain ⟨t, e', hh'⟩ := ontop (x + i) (by omega) (by have := (hf.has hh).2; omega)
        exact hno ⟨t, by omega, hh'⟩
    refine absurd (through_line (H := k + 3) (c := x) (r := r) d (fun j hj => ?_) ⟨i, hi, testBit_diff.2 ⟨?_, ?_⟩⟩)
      (by rw [hlines d]; simp)
    · have hh := h4' j hj
      have hfit := hf.has hh
      have h5 := d.row_le (r := r) hj hi
      generalize d.row r j = y at *
      generalize x + j = z at *
      refine hn _ _ (by omega) ?_
      rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true]
      by_cases hl : y < (s z).length
      · have hh := old _ _ hl hh
        by_cases h6 : y < k
        · exact .inl (.inl ((ht.opp _ _ (by omega)).2 ⟨h6, hh⟩))
        · exact .inl (.inr (.inr (above_bits hk ht.fits ht.mine ht.opp ht.above (fun c hc => (ht.even c hc).2) (by omega)
            (by omega) hh)))
      · -- on a disc of the opponent in row `k - 1` there's one of `p`
        have hne : s.Has p.other z (k - 1) → y ≠ k := by
          rintro h1 rfl
          have := h1.lt
          obtain ⟨t, e, hh'⟩ := ontop z (by omega) (by omega)
          have : t = y - 1 := by omega
          subst this
          exact not_has_both hh' (hb.old _ _ _ h1)
        cases hG : G z with
        | true =>
          obtain ⟨h1, h2⟩ := hLo _ _ (hb.second _ _ hfit.1 hG hh (by omega))
          by_cases h6 : (s z).length < k
          · exact .inl (.inr (.inl (h2 h6 (by omega))))
          · refine .inl (.inr (.inr ?_))
            rw [testBit_aboveTall hk hfit.1 (by omega), ht.mine _ _ (by omega), ht.opp _ _ (by omega)]
            rcases has_top (p := p) hk (by omega : k ≤ (s z).length) with h7 | h7
            · have := (ht.even z h7).1
              exact .inl ⟨⟨by omega, h7⟩, by omega⟩
            · have := hne h7
              exact .inr ⟨⟨by omega, h7⟩, by omega⟩
        | false =>
          refine .inr ⟨rfl, ?_⟩
          have e : freeTall w k (k + 3) mine opp = (rows (k + 3) (k + 3) w ^^^ (mine ||| opp)) ^^^
              ((rows (k + 3) (k + 3) w ^^^ (mine ||| opp)) &&&
                ((opp &&& (rows (k + 3) k w ^^^ rows (k + 3) (k - 1) w)) <<< 1)) := rfl
          rw [e, testBit_diff, Nat.testBit_xor, (testBit_rows (by omega) (by omega)).2 ⟨hfit.1, by omega⟩,
            testBit_top_up hk hfit.1 (by omega) (by omega) (by omega), ht.opp _ (k - 1) (by omega)]
          have hfree : (mine ||| opp).testBit (bit (k + 3) z y) = false := by
            rw [Bool.eq_false_iff]
            intro h7
            rw [Nat.testBit_or, Bool.or_eq_true, ht.mine _ _ (by omega), ht.opp _ _ (by omega)] at h7
            exact hl (h7.elim (fun h7 => h7.2.lt) fun h7 => h7.2.lt)
          rw [hfree]
          exact ⟨rfl, fun ⟨⟨_, h7⟩, h8⟩ => hne h7 (by omega)⟩
    · have hh := h4' i hi
      rw [Nat.testBit_or, Bool.or_eq_true]
      by_cases hl : d.row r i < (s (x + i)).length
      · exact .inl ((ht.opp _ _ (by omega)).2 ⟨hrk, old _ _ hl hh⟩)
      · have e := (hb.new _ _ hh (by omega)).resolve_right hno
        exact .inr ((ht.room (by omega)).2 ⟨(hf.has hh).1, e, by omega⟩)
    · refine not_under (b := s) ht.mine (by omega) fun ⟨t, e, hh⟩ => hno ⟨t, e, hb.old _ _ _ hh⟩

/-- The cells that the opponent gets if `p` always answers on top, whatever the height of the board. In a column that hasn't got to row `k` yet
they are in `low`, as far as we look, and they stop where `p` completes a line. -/
def Gets (w k h : Nat) (s : Board) (low : Nat) (x r : Nat) : Prop :=
  x < w ∧ (s x).length ≤ r ∧ r < h ∧ (r - (s x).length) % 2 = 0 ∧
    ((s x).length < k → ∀ r', (s x).length ≤ r' → r' ≤ r → (r' - (s x).length) % 2 = 0 → r' < k + 3 → low.testBit (bit (k + 3) x r') = true)

/-- What's known about the cells `low` that the opponent gets if `p` answers on top everywhere, as far as we look: from the first empty cell every second one,
up to where `p` completes a line. -/
structure Lowers (w k : Nat) (s : Board) (mine low : Nat) : Prop where
  inside : ∀ x r, r ≤ k + 3 → low.testBit (bit (k + 3) x r) = true → (s x).length < k ∧ (s x).length ≤ r ∧ (r - (s x).length) % 2 = 0
  below : ∀ x r, r ≤ k + 3 → low.testBit (bit (k + 3) x r) = true → ∀ r', (s x).length ≤ r' → r' ≤ r → (r' - (s x).length) % 2 = 0 →
    low.testBit (bit (k + 3) x r') = true
  start : ∀ x, x < w → (s x).length < k → low.testBit (bit (k + 3) x (s x).length) = true
  up : ∀ x r, r ≤ k → x < w → low.testBit (bit (k + 3) x r) = true →
    ((winning (k + 3) mine).testBit (bit (k + 3) x (r + 1)) = true ∧ r + 1 ≤ k) ∨ low.testBit (bit (k + 3) x (r + 2)) = true

theorem Towers.lowers (ht : Towers w k h p s mine opp next) : Lowers w k s mine
    (Connect4.lowers (rows (k + 3) (k + 1) w ^^^ (rows (k + 3) (k + 1) w &&& ((winning (k + 3) mine &&& rows (k + 3) (k + 1) w) >>> 1)))
      (Nat.div k 2 + 1) (next &&& rows (k + 3) k w)) := by
  generalize hgo' : rows (k + 3) (k + 1) w ^^^ (rows (k + 3) (k + 1) w &&&
    ((winning (k + 3) mine &&& rows (k + 3) (k + 1) w) >>> 1)) = go at *
  generalize hlow : Connect4.lowers go (Nat.div k 2 + 1) (next &&& rows (k + 3) k w) = low at *
  have go_iff : ∀ x r, r ≤ k + 3 → (go.testBit (bit (k + 3) x r) = true ↔ (x < w ∧ r ≤ k) ∧
      ¬((winning (k + 3) mine).testBit (bit (k + 3) x (r + 1)) = true ∧ r + 1 ≤ k)) := by
    intro x r hr
    rw [← hgo', testBit_diff, testBit_rows (by omega) hr, Nat.testBit_shiftRight, Nat.add_comm 1, ← bit_up, Nat.testBit_and,
      Bool.and_eq_true]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by omega, fun ⟨h3, h5⟩ => h2 ⟨h3, (testBit_rows (by omega) (by omega)).2 ⟨h1.1, by omega⟩⟩⟩
    · rintro ⟨h1, h2⟩
      refine ⟨by omega, fun ⟨h3, h5⟩ => h2 ⟨h3, ?_⟩⟩
      have := (testBit_rows (h := k + 3) (k := k + 1) (w := w) (by omega) (by omega)).1 h5
      omega
  have hgo : ∀ x r, r ≤ k + 3 → go.testBit (bit (k + 3) x r) = true → r + 2 < k + 3 := by
    intro x r hr hi
    have := ((go_iff x r hr).1 hi).1
    omega
  -- `low` in a column: from the first empty cell every second one, up to some point
  have hin : ∀ x r, r ≤ k + 3 → low.testBit (bit (k + 3) x r) = true →
      (s x).length < k ∧ (s x).length ≤ r ∧ (r - (s x).length) % 2 = 0 := by
    intro x r hr hi
    rw [← hlow] at hi
    refine lowers_ind (P := fun x r => (s x).length < k ∧ (s x).length ≤ r ∧ (r - (s x).length) % 2 = 0) hgo (fun x r _ hh => ?_) _ _
      (fun x r hr hi => ?_) x r hr hi
    · have hh : (s x).length < k ∧ (s x).length ≤ r ∧ (r - (s x).length) % 2 = 0 := hh
      show (s x).length < k ∧ (s x).length ≤ r + 2 ∧ (r + 2 - (s x).length) % 2 = 0
      omega
    · obtain ⟨_, h2, h3⟩ := (ht.room hr).1 hi
      show (s x).length < k ∧ (s x).length ≤ r ∧ (r - (s x).length) % 2 = 0
      omega
  have hall : ∀ n y, (∀ x r, r ≤ k + 3 → y.testBit (bit (k + 3) x r) = true → ∀ r', (s x).length ≤ r' → r' ≤ r → (r' - (s x).length) % 2 = 0 →
      low.testBit (bit (k + 3) x r') = true) → (∀ x r, r ≤ k + 3 → y.testBit (bit (k + 3) x r) = true → (r - (s x).length) % 2 = 0 ∧ (s x).length ≤ r) →
      Sub (Connect4.lowers go n y) low → ∀ x r, r ≤ k + 3 → (Connect4.lowers go n y).testBit (bit (k + 3) x r) = true → ∀ r', (s x).length ≤ r' → r' ≤ r →
        (r' - (s x).length) % 2 = 0 → low.testBit (bit (k + 3) x r') = true := by
    intro n
    induction n with
    | zero => intro y h1 _ _; exact h1
    | succ n ih =>
      intro y h1 h2 hsub x r hr hi r' h3 h5 h6
      have e : Connect4.lowers go (n + 1) y = y ||| Connect4.lowers go n ((y &&& go) <<< 2) := rfl
      rw [e, Nat.testBit_or, Bool.or_eq_true] at hi
      have hsub' : Sub (Connect4.lowers go n ((y &&& go) <<< 2)) low := fun i hi => hsub i (by rw [e, Nat.testBit_or, hi, Bool.or_true])
      -- a cell of the next round, and the one two rows below
      have hprev : ∀ x r, r ≤ k + 3 → ((y &&& go) <<< 2).testBit (bit (k + 3) x r) = true → ∃ t, r = t + 2 ∧ y.testBit (bit (k + 3) x t) = true := by
        intro x r hr hi
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_and, Bool.and_eq_true] at hi
        obtain ⟨h7, h8, h9⟩ := hi
        obtain ⟨x', t, ht', e'⟩ := exists_bit (k + 3) (bit (k + 3) x r - 2)
        rw [e'] at h8 h9
        have := hgo _ _ ht' h9
        have : bit (k + 3) x r = bit (k + 3) x' (t + 2) := by simp only [bit] at *; omega
        obtain ⟨rfl, rfl⟩ := (bit_inj hr (by omega)).1 this
        exact ⟨t, rfl, h8⟩
      rcases hi with hi | hi
      · exact h1 x r hr hi r' h3 h5 h6
      · refine ih _ (fun x r hr hi r' h3 h5 h6 => ?_) (fun x r hr hi => ?_) hsub' x r hr hi r' h3 h5 h6
        · obtain ⟨t, rfl, ht'⟩ := hprev x r hr hi
          by_cases e' : r' = t + 2
          · subst e'; exact hsub' _ (sub_lowers _ _ _ _ hi)
          · have := h2 x t (by omega) ht'
            exact h1 x t (by omega) ht' r' h3 (by omega) h6
        · obtain ⟨t, rfl, ht'⟩ := hprev x r hr hi
          have := h2 x t (by omega) ht'
          omega
  have hall : ∀ x r, r ≤ k + 3 → low.testBit (bit (k + 3) x r) = true → ∀ r', (s x).length ≤ r' → r' ≤ r → (r' - (s x).length) % 2 = 0 →
      low.testBit (bit (k + 3) x r') = true := by
    have h0 : ∀ x r, r ≤ k + 3 → (next &&& rows (k + 3) k w).testBit (bit (k + 3) x r) = true → r = (s x).length := fun x r hr hi =>
      ((ht.room hr).1 hi).2.1
    have := hall (Nat.div k 2 + 1) (next &&& rows (k + 3) k w) (fun x r hr hi r' h3 h5 h6 => by
      have := h0 x r hr hi
      have : r' = r := by omega
      subst this
      rw [← hlow]
      exact sub_lowers _ _ _ _ hi) (fun x r hr hi => by have := h0 x r hr hi; omega) (by rw [hlow]; exact fun _ hi => hi)
    rwa [hlow] at this
  have hstart : ∀ x, x < w → (s x).length < k → low.testBit (bit (k + 3) x (s x).length) = true := by
    intro x hx hl
    rw [← hlow]
    exact sub_lowers _ _ _ _ ((ht.room (by omega)).2 ⟨hx, rfl, hl⟩)
  have hup : ∀ x r, r ≤ k → x < w → low.testBit (bit (k + 3) x r) = true →
      ((winning (k + 3) mine).testBit (bit (k + 3) x (r + 1)) = true ∧ r + 1 ≤ k) ∨ low.testBit (bit (k + 3) x (r + 2)) = true := by
    intro x r hr hx hi
    by_cases hw : (winning (k + 3) mine).testBit (bit (k + 3) x (r + 1)) = true ∧ r + 1 ≤ k
    · exact .inl hw
    · refine .inr ?_
      rw [← hlow] at hi ⊢
      refine lowers_goes_on hgo _ _ (fun x r hr hi => ?_) x r (by omega) hi ((go_iff x r (by omega)).2 ⟨⟨hx, hr⟩, hw⟩)
      show k + 3 ≤ r + 2 * (k / 2 + 1) + 2
      omega
  exact ⟨hin, hall, hstart, hup⟩

/-- What `p` knows if it always answers on top. -/
theorem Towers.calm {low : Nat} (ht : Towers w k h p s mine opp next) (hlo : Lowers w k s mine low) :
    Calm w h p s (Gets w k h s low) (fun x r => r ≤ k ∧ (winning (k + 3) mine).testBit (bit (k + 3) x r) = true) := by
  refine ⟨fun x r hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1⟩, fun x hx hlt => ⟨hx, Nat.le_refl _, hlt, by omega, ?_⟩,
    fun x r hr hi => ?_, fun b hf hm x r ⟨hr, hi⟩ hh => ?_⟩
  · intro hlk r' h1 h2 h3 h5
    have : r' = (s x).length := by omega
    subst this
    exact hlo.start x hx hlk
  · obtain ⟨hx, h1, h2, h3, h5⟩ := hi
    by_cases hw : (winning (k + 3) mine).testBit (bit (k + 3) x (r + 1)) = true ∧ r + 1 ≤ k
    · exact .inl ⟨hw.2, hw.1⟩
    · refine .inr ⟨hx, by omega, hr, by omega, fun hlk r' h6 h7 h8 h9 => ?_⟩
      by_cases e : r' = r + 2
      · subst e
        exact (hlo.up x r (by omega) hx (h5 hlk r h1 (Nat.le_refl _) h3 (by omega))).resolve_left hw
      · exact h5 hlk r' h6 (by omega) h8 h9
  · -- `p` completes a line
    have key : ∀ i, (mine ||| 2 ^ bit (k + 3) x r).testBit i = true ↔ mine.testBit i = true ∨ i = bit (k + 3) x r := by
      intro i
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq]
      exact or_congr Iff.rfl eq_comm
    refine board_of_four' (n := k + 3) (x := mine ||| 2 ^ bit (k + 3) x r) hf ?_
      (four_of_winning hi (fun i hi => (key i).2 (.inl hi)) ((key _).2 (.inr rfl)))
    intro x' r' hr' hi
    rcases (key _).1 hi with hi | hi
    · obtain ⟨h1, h2⟩ := (ht.mine _ _ hr').1 hi
      exact ⟨by omega, hm _ _ h2⟩
    · obtain ⟨rfl, rfl⟩ := (bit_inj hr' (by omega)).1 hi
      exact ⟨by omega, hh⟩

/-- A column that the opponent can't fill: they never get to row `k + 1`. -/
theorem gets_closed {low x r : Nat} (hpar : (h - k) % 2 = 0) (hkh : k + 2 ≤ h)
    (hno : ¬(low.testBit (bit (k + 3) x (k + 1)) = true ∨ stand k h p s x = k + 1)) (hi : Gets w k h s low x r) : r + 1 < h := by
  obtain ⟨_, h1, h2, h3, h5⟩ := hi
  apply Nat.lt_of_not_le
  intro hle
  by_cases hlk : (s x).length < k
  · exact hno (.inl (h5 hlk (k + 1) (by omega) (by omega) (by omega) (by omega)))
  · refine hno (.inr ?_)
    rw [stand_high (by omega) (by omega)]
    omega

/-- The number of empty cells of a column is odd if it's in `stripesTall`. -/
theorem Towers.odd_iff (hpar : (h - k) % 2 = 0) (hkh : k + 2 ≤ h) (ht : Towers w k h p s mine opp next) {x r : Nat} (hr : r ≤ k + 3) :
    (next &&& stripesTall k (k + 3) w).testBit (bit (k + 3) x r) = true ↔ x < w ∧ r = stand k h p s x ∧ (h - (s x).length) % 2 = 1 := by
  have hs : ∀ (w x r : Nat), r ≤ k + 3 → ((stripesTall k (k + 3) w).testBit (bit (k + 3) x r) = true ↔ x < w ∧ r < k + 2 ∧ (k + 1 - r) % 2 = 0) := by
    intro w
    induction w with
    | zero => intro x r _; rw [show stripesTall k (k + 3) 0 = 0 from rfl]; simp
    | succ w ih =>
      intro x r hr
      have e : stripesTall k (k + 3) (w + 1) = stripesTall k (k + 3) w ||| (odds (k + 2) <<< (w * (k + 3 + 1))) := rfl
      rw [e, Nat.testBit_or, Bool.or_eq_true, ih x r hr,
        testBit_in_column (fun i hi => by have := ((testBit_odds _ i).1 hi).1; omega) hr, testBit_odds]
      omega
  have hle := ht.fits.height x
  have hstand : stand k h p s x < k + 2 ∧ (k + 1 - stand k h p s x) % 2 = 0 ↔ (h - (s x).length) % 2 = 1 := by
    unfold stand
    repeat' split
    all_goals omega
  rw [Nat.testBit_and, Bool.and_eq_true, ht.next _ _ hr, hs _ _ _ hr]
  constructor
  · rintro ⟨⟨h1, rfl⟩, _, h2⟩
    exact ⟨h1, rfl, hstand.1 h2⟩
  · rintro ⟨h1, rfl, h2⟩
    exact ⟨⟨h1, rfl⟩, h1, hstand.2 h2⟩

theorem testBit_columnsOf {H y x : Nat} : ∀ w, (columnsOf H y w).testBit x = true ↔ x < w ∧ ∃ r, r < H ∧ y.testBit (bit H x r) = true := by
  intro w
  induction w with
  | zero => rw [show columnsOf H y 0 = 0 from rfl]; simp
  | succ w ih =>
    have e : columnsOf H y (w + 1) = Bool.rec (columnsOf H y w) (columnsOf H y w ||| 1 <<< w) (some? (y &&& column H H w)) := rfl
    have hc : some? (y &&& column H H w) = true ↔ ∃ r, r < H ∧ y.testBit (bit H w r) = true := by
      rw [some?_iff, ne_zero_iff]
      constructor
      · rintro ⟨i, hi⟩
        obtain ⟨x', r, hr, rfl⟩ := exists_bit H i
        rw [Nat.testBit_and, Bool.and_eq_true, testBit_column (by omega) hr] at hi
        obtain ⟨h1, rfl, h2⟩ := hi
        exact ⟨r, h2, h1⟩
      · rintro ⟨r, h1, h2⟩
        exact ⟨bit H w r, by rw [Nat.testBit_and, Bool.and_eq_true, testBit_column (by omega) (by omega)]; exact ⟨h2, rfl, h1⟩⟩
    rw [e]
    have hb : ((1 : Nat) <<< w).testBit x = true ↔ x = w := by
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2⟩
        have := Nat.testBit_one_eq_true_iff_self_eq_zero.1 h2
        omega
      · rintro rfl
        simp
    cases hs : some? (y &&& column H H w) with
    | true =>
      show (columnsOf H y w ||| 1 <<< w).testBit x = true ↔ _
      rw [Nat.testBit_or, Bool.or_eq_true, ih, hb]
      constructor
      · rintro (⟨h1, h2⟩ | rfl)
        · exact ⟨by omega, h2⟩
        · exact ⟨by omega, hc.1 hs⟩
      · rintro ⟨h1, h2⟩
        by_cases e' : x = w
        · exact .inr e'
        · exact .inl ⟨by omega, h2⟩
    | false =>
      show (columnsOf H y w).testBit x = true ↔ _
      rw [ih]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩
        by_cases e' : x = w
        · subst e'; rw [hc.2 h2] at hs; cases hs
        · exact ⟨by omega, h2⟩

theorem anyColumn_iff {f : Nat → Bool} {w : Nat} : anyColumn f w = true ↔ ∃ c, c < w ∧ f c = true := by
  induction w with
  | zero => exact ⟨fun hh => absurd hh (by simp [anyColumn]), fun ⟨c, hc, _⟩ => absurd hc (Nat.not_lt_zero c)⟩
  | succ w ih =>
    show pick (f w) true (anyColumn f w) = true ↔ _
    rw [pick_iff, ih]
    constructor
    · rintro (⟨h, _⟩ | ⟨_, c, h1, h2⟩)
      · exact ⟨w, by omega, h⟩
      · exact ⟨c, by omega, h2⟩
    · rintro ⟨c, h1, h2⟩
      by_cases e : c = w
      · subst e; exact .inl ⟨h2, rfl⟩
      · cases hf : f w with
        | true => exact .inl ⟨rfl, rfl⟩
        | false => exact .inr ⟨rfl, c, by omega, h2⟩

theorem noLines_iff {H n v : Nat} : noLines H n v = true ↔ ∀ d : Slope, through (d.step H) n v = false := by
  unfold noLines
  rw [both_iff, both_iff, Bool.not_eq_true', Bool.not_eq_true', Bool.not_eq_true']
  constructor
  · rintro ⟨h1, h2, h3⟩ d
    cases d with
    | flat => exact h1
    | up => exact h2
    | down => exact h3
  · intro h
    exact ⟨h .flat, h .up, h .down⟩

/-- What `turnsTall` says. -/
theorem turnsTall_sound {L : Nat → Nat → Prop} {fills loose free base : Nat}
    (hno : ∀ (n : Nat) (M : Nat → Bool), noLines (k + 3) n loose = true →
      (∀ x r, r ≤ k + 3 → base.testBit (bit (k + 3) x r) = true ∨ (M x = true ∧ free.testBit (bit (k + 3) x r) = true) →
        n.testBit (bit (k + 3) x r) = true) → NoLine w h p s L M)
    (hfree : ∀ x r, r ≤ k + 3 → free.testBit (bit (k + 3) x r) = true → r < k + 3)
    (hfills : ∀ x, x < w → fills.testBit x = false → ∀ r, L x r → r + 1 < h) :
    ∀ (n N theirs : Nat) (M : Nat → Bool), turnsTall w (k + 3) fills loose free n N theirs = true →
      (∀ x r, r ≤ k + 3 → base.testBit (bit (k + 3) x r) = true ∨ (M x = true ∧ free.testBit (bit (k + 3) x r) = true) →
        theirs.testBit (bit (k + 3) x r) = true) →
      Turns w h p s L n M (fun x => decide (x < w) && N.testBit x) := by
  intro n
  induction n with
  | zero =>
    intro N theirs M hn hth
    have hn : both (noLines (k + 3) theirs loose) (Nat.beq (N &&& fills) 0) = true := hn
    rw [both_iff, beq_iff] at hn
    refine ⟨hno _ _ hn.1 hth, fun a ha => ?_⟩
    rw [Bool.and_eq_true, decide_eq_true_eq] at ha
    refine hfills a ha.1 ?_
    have : (N &&& fills).testBit a = false := by rw [hn.2]; simp
    rwa [Nat.testBit_and, ha.2, Bool.true_and] at this
  | succ n ih =>
    intro N theirs M hn hth
    have hn : both (noLines (k + 3) theirs loose) (columns (fun a => pick (picked (N &&& fills) a)
        (anyColumn (fun f => both (picked (N ^^^ 1 <<< a) f)
          (turnsTall w (k + 3) fills loose free n ((N ^^^ 1 <<< a) ^^^ 1 <<< f) (theirs ||| (free &&& column (k + 3) (k + 3) f)))) w) true) w) = true := hn
    rw [both_iff, columns_iff] at hn
    refine ⟨hno _ _ hn.1 hth, fun a ha => ?_⟩
    rw [Bool.and_eq_true, decide_eq_true_eq] at ha
    have h1 := hn.2 a ha.1
    rw [pick_iff, picked_eq, Nat.testBit_and, ha.2, Bool.true_and] at h1
    rcases h1 with ⟨_, h1⟩ | ⟨h1, _⟩
    · refine .inr ?_
      obtain ⟨f, hf, h1⟩ := anyColumn_iff.1 h1
      rw [both_iff, picked_eq] at h1
      obtain ⟨h1, h2⟩ := h1
      have hb : ∀ y x : Nat, ((1 : Nat) <<< y).testBit x = decide (x = y) := by
        intro y x
        rw [Nat.testBit_shiftLeft]
        by_cases e : x = y
        · subst e; simp
        · have : ¬(x ≥ y ∧ Nat.testBit 1 (x - y) = true) := fun ⟨h3, h4⟩ => by
            have := Nat.testBit_one_eq_true_iff_self_eq_zero.1 h4
            omega
          simp only [e, decide_false, Bool.and_eq_false_iff]
          by_cases h3 : x ≥ y
          · exact .inr (by simpa [h3] using this)
          · exact .inl (by simp [h3])
      rw [Nat.testBit_xor, hb] at h1
      have hfa : f ≠ a := by
        rintro rfl
        rw [ha.2] at h1
        simp at h1
      have hNf : N.testBit f = true := by simpa [hfa] using h1
      refine ⟨f, by simp [hf, hNf], hfa, ?_⟩
      have := ih _ _ (fun x => M x || x == f) h2 (fun x r hr hi => ?_)
      · have e : (fun x => (decide (x < w) && N.testBit x) && (x != a && x != f)) =
            fun x => decide (x < w) && ((N ^^^ 1 <<< a) ^^^ 1 <<< f).testBit x := by
          funext x
          rw [Nat.testBit_xor, Nat.testBit_xor, hb, hb]
          by_cases e1 : x = a
          · subst e1; simp [ha.2, hfa.symm]
          · by_cases e2 : x = f
            · subst e2; simp [hNf, hfa]
            · simp [e1, e2]
        rw [e]
        exact this
      · rw [Nat.testBit_or, Bool.or_eq_true]
        rcases hi with hi | ⟨hi, hfr⟩
        · exact .inl (hth x r hr (.inl hi))
        · rw [Bool.or_eq_true] at hi
          rcases hi with hi | hi
          · exact .inl (hth x r hr (.inr ⟨hi, hfr⟩))
          · have e : x = f := by simpa using hi
            subst e
            refine .inr ?_
            rw [Nat.testBit_and, Bool.and_eq_true, testBit_column (by omega) hr]
            exact ⟨hfr, rfl, hfree x r hr hfr⟩
    · exact .inl (hfills a ha.1 h1)


/-- **`p` wins** by answering on top, if `steadyTall` says yes: on every board with `k + 2 + 2 * j` rows. -/
theorem steadyTall_holds {c : Nat} (hk : 1 ≤ k) (hpar : (h - k) % 2 = 0) (hkh : k + 2 ≤ h)
    (ht : Towers w k h p s mine opp next) (hp : steadyTall w k (k + 3) mine opp next c = true)
    (h4 : ¬s.Four w h p) (hq : ¬s.Four w h p.other) : Holds w h true p s := by
  simp only [steadyTall, both_iff, Bool.or_eq_true, beq_iff, land_eq, lor_eq, xor_eq, shl_eq, shr_eq, Nat.add_eq] at hp
  obtain ⟨hclosed, hwin, hcalm, hturns⟩ := hp
  have hlo := ht.lowers
  generalize hlow : Connect4.lowers (rows (k + 3) (k + 1) w ^^^ (rows (k + 3) (k + 1) w &&&
    ((winning (k + 3) mine &&& rows (k + 3) (k + 1) w) >>> 1))) (Nat.div k 2 + 1) (next &&& rows (k + 3) k w) = low at *
  have hq' := ht.calm hlo
  have hL : ∀ x r, r ≤ k + 3 → ((low &&& among (k + 3) c w).testBit (bit (k + 3) x r) = true ↔
      low.testBit (bit (k + 3) x r) = true ∧ x < w ∧ r < k + 3 ∧ picked c x = true) := by
    intro x r hr
    rw [Nat.testBit_and, Bool.and_eq_true, testBit_among w x r hr]
  generalize hl : low &&& among (k + 3) c w = l at *
  -- how a steady column ends
  have hrow : ∀ x r, r ≤ k + 3 → ((rows (k + 3) (k + 1) w ^^^ rows (k + 3) k w).testBit (bit (k + 3) x r) = true ↔ x < w ∧ r = k) := by
    intro x r hr
    rw [testBit_between (by omega) (by omega) hr]
    omega
  have hrow1 : ∀ x r, r ≤ k + 3 → (((rows (k + 3) (k + 1) w ^^^ rows (k + 3) k w) <<< 1).testBit (bit (k + 3) x r) = true ↔ x < w ∧ r = k + 1) := by
    intro x r hr
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨x', r', hr', e⟩ := exists_bit (k + 3) (bit (k + 3) x r - 1)
      rw [e, hrow x' r' hr'] at h2
      have : bit (k + 3) x r = bit (k + 3) x' (r' + 1) := by rw [bit_up]; omega
      obtain ⟨rfl, rfl⟩ := (bit_inj hr (by omega)).1 this
      omega
    · rintro ⟨h1, rfl⟩
      exact ⟨by simp only [bit]; omega, by
        rw [show bit (k + 3) x (k + 1) - 1 = bit (k + 3) x k from rfl]; exact (hrow x k (by omega)).2 ⟨h1, rfl⟩⟩
  have hends : ∀ x r, r ≤ k + 3 → ((l ||| (next &&& among (k + 3) c w)).testBit (bit (k + 3) x r) = true ↔
      x < w ∧ r < k + 3 ∧ picked c x = true ∧ (low.testBit (bit (k + 3) x r) = true ∨ r = stand k h p s x)) := by
    intro x r hr
    rw [Nat.testBit_or, Bool.or_eq_true, hL x r hr, Nat.testBit_and, Bool.and_eq_true, testBit_among w x r hr, ht.next x r hr]
    constructor
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4, h5⟩)
      · exact ⟨h2, h3, h4, .inl h1⟩
      · exact ⟨h3, h4, h5, .inr h2⟩
    · rintro ⟨h1, h2, h3, h4 | h4⟩
      · exact .inl ⟨h4, h1, h2, h3⟩
      · exact .inr ⟨⟨h1, h4⟩, h1, h2, h3⟩
  have hodd : ∀ x, x < w → picked c x = true → ¬(low.testBit (bit (k + 3) x (k + 1)) = true ∨ stand k h p s x = k + 1) := by
    intro x hx hG hh
    have h1 := (hends x (k + 1) (by omega)).2 ⟨hx, by omega, hG, hh.imp id fun e => e.symm⟩
    have h2 : ((l ||| (next &&& among (k + 3) c w)) &&& ((rows (k + 3) (k + 1) w ^^^ rows (k + 3) k w) <<< 1)).testBit
        (bit (k + 3) x (k + 1)) = true := by
      rw [Nat.testBit_and, h1, (hrow1 x (k + 1) (by omega)).2 ⟨hx, rfl⟩]
      rfl
    rw [hclosed] at h2
    simp at h2
  have hclosedC : ∀ x r, (decide (x < w) && picked c x) = true → Gets w k h s low x r → r + 1 < h := by
    intro x r hC hi
    rw [Bool.and_eq_true, decide_eq_true_eq] at hC
    exact gets_closed hpar hkh (hodd x hC.1 hC.2) hi
  -- the columns that the opponent can fill
  have hfills : ∀ x, x < w → (columnsOf (k + 3) ((low ||| next) &&& ((rows (k + 3) (k + 1) w ^^^ rows (k + 3) k w) <<< 1)) w).testBit x = false →
      ∀ r, Gets w k h s low x r → r + 1 < h := by
    intro x hx hf r hi
    refine gets_closed (p := p) hpar hkh (fun hh => ?_) hi
    have : (columnsOf (k + 3) ((low ||| next) &&& ((rows (k + 3) (k + 1) w ^^^ rows (k + 3) k w) <<< 1)) w).testBit x = true := by
      rw [testBit_columnsOf]
      refine ⟨hx, k + 1, by omega, ?_⟩
      rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_or, Bool.or_eq_true, hrow1 x _ (by omega), ht.next x _ (by omega)]
      exact ⟨hh.imp id fun e => ⟨hx, e.symm⟩, hx, rfl⟩
    rw [hf] at this
    cases this
  -- those with an odd number of empty cells
  have hoddN : ∀ x, ((columnsOf (k + 3) ((next &&& stripesTall k (k + 3) w) ^^^ ((next &&& stripesTall k (k + 3) w) &&& among (k + 3) c w)) w).testBit x = true ↔
      x < w ∧ (h - (s x).length) % 2 = 1 ∧ picked c x = false) := by
    intro x
    rw [testBit_columnsOf]
    constructor
    · rintro ⟨hx, r, hr, hi⟩
      rw [testBit_diff, ht.odd_iff hpar hkh (by omega), testBit_among w x r (by omega)] at hi
      refine ⟨hx, hi.1.2.2, ?_⟩
      cases hG : picked c x with
      | false => rfl
      | true => exact absurd ⟨hx, hr, hG⟩ hi.2
    · rintro ⟨hx, ho, hG⟩
      have := stand_le (k := k) (h := h) (p := p) (b := s) (c := x)
      refine ⟨hx, stand k h p s x, by omega, ?_⟩
      rw [testBit_diff, ht.odd_iff hpar hkh (by omega), testBit_among w x _ (by omega)]
      exact ⟨⟨hx, rfl, ho⟩, fun hh => by rw [hG] at hh; exact absurd hh.2.2 (by simp)⟩
  have hfree : ∀ x r, r ≤ k + 3 → (freeTall w k (k + 3) mine opp).testBit (bit (k + 3) x r) = true → r < k + 3 := by
    intro x r hr hi
    have e : freeTall w k (k + 3) mine opp = (rows (k + 3) (k + 3) w ^^^ (mine ||| opp)) ^^^
        ((rows (k + 3) (k + 3) w ^^^ (mine ||| opp)) &&&
          ((opp &&& (rows (k + 3) k w ^^^ rows (k + 3) (k - 1) w)) <<< 1)) := rfl
    rw [e, testBit_diff, Nat.testBit_xor, Nat.testBit_or] at hi
    apply Classical.byContradiction
    intro hr'
    have h1 : (rows (k + 3) (k + 3) w).testBit (bit (k + 3) x r) = false := by
      rw [Bool.eq_false_iff]
      intro hh
      have := (testBit_rows (by omega) hr).1 hh
      omega
    have h2 : mine.testBit (bit (k + 3) x r) = false := by
      rw [Bool.eq_false_iff]
      intro hh
      have := (ht.mine x r hr).1 hh
      omega
    have h3 : opp.testBit (bit (k + 3) x r) = false := by
      rw [Bool.eq_false_iff]
      intro hh
      have := (ht.opp x r hr).1 hh
      omega
    rw [h1, h2, h3] at hi
    exact absurd hi.1 (by simp)
  have hT := turnsTall_sound (w := w) (h := h) (p := p) (s := s) (L := Gets w k h s low) (base := opp ||| (low ||| aboveTall w k (k + 3) mine opp))
    (fun n M hn hth => ?_) hfree hfills (Nat.div w 2) _ _ (fun _ => false) hturns (fun x r hr hi => hi.resolve_right fun hh => by cases hh.1)
  · refine Playing.holds hq' hclosedC (fun b hf hm ha => ?_) _ s _ _ _ rfl hT
      (Playing.start hq' ht.fits (fun x hx => ?_) (fun x hx ho => ?_) (fun x hx => ?_)) h4
    · -- a line for `p`
      have hget : ∀ x r, x < w → picked c x = true → low.testBit (bit (k + 3) x r) = true → r < k + 3 → r + 1 < h → b.Has p x (r + 1) := by
        intro x r hx hG hi hr hrh
        obtain ⟨_, h1, h2⟩ := hlo.inside x r (by omega) hi
        exact ha x r (by simp [hx, hG]) ⟨hx, h1, by omega, h2, fun _ r' h3 h5 h6 h7 => hlo.below x r (by omega) hi r' h3 h5 h6⟩
      rcases hwin with hwin | hwin
      · -- below row `k`
        refine board_of_four' (n := k + 3) hf (fun x r hr hi => ?_) hwin
        rw [Nat.testBit_and, Bool.and_eq_true, testBit_rows (by omega) hr, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
          Bool.and_eq_true, decide_eq_true_eq] at hi
        obtain ⟨hi, _, hrk⟩ := hi
        refine ⟨by omega, ?_⟩
        rcases hi with hi | ⟨h1, hi⟩
        · exact hm _ _ ((ht.mine _ _ hr).1 hi).2
        · obtain ⟨x', r', hr', e⟩ := exists_bit (k + 3) (bit (k + 3) x r - 1)
          rw [e] at hi
          obtain ⟨h2, h3, h5, h6⟩ := (hL x' r' hr').1 hi
          have : bit (k + 3) x r = bit (k + 3) x' (r' + 1) := by rw [bit_up]; omega
          obtain ⟨rfl, rfl⟩ := (bit_inj hr (by omega)).1 this
          exact hget _ _ h3 h6 h2 (by omega) (by omega)
      · -- in the top row
        have hlast : ∀ x r, r ≤ k + 3 → ((l ||| (next &&& among (k + 3) c w)) &&& (rows (k + 3) (k + 1) w ^^^ rows (k + 3) k w)).testBit
            (bit (k + 3) x r) = true → r = k ∧ x < w ∧ b.Has p x (h - 1) := by
          intro x r hr hi
          rw [Nat.testBit_and, Bool.and_eq_true, hends x r hr, hrow x r hr] at hi
          obtain ⟨⟨hx, _, hG, hi⟩, _, rfl⟩ := hi
          refine ⟨rfl, hx, ?_⟩
          by_cases hlk : (s x).length < r
          · -- a column that gets there, and then `p` always answers on top
            have hi : low.testBit (bit (r + 3) x r) = true := hi.resolve_right fun e => by rw [stand_low hlk] at e; omega
            obtain ⟨_, h1, h2⟩ := hlo.inside x r (by omega) hi
            have h3 := (hlo.up x r (Nat.le_refl _) hx hi).resolve_left (by omega)
            have := ha x (h - 2) (by simp [hx, hG]) ⟨hx, by omega, by omega, by omega, fun _ r' h5 h6 h7 h8 =>
              hlo.below x (r + 2) (by omega) h3 r' h5 (by omega) h7⟩
            rwa [show h - 2 + 1 = h - 1 by omega] at this
          · have hle := ht.fits.height x
            have hi : r = stand r h p s x := hi.resolve_left fun hi => hlk (hlo.inside x r (by omega) hi).1
            by_cases hlt : (s x).length < h
            · rw [stand_high (by omega) hlt] at hi
              have := ha x (h - 2) (by simp [hx, hG]) ⟨hx, by omega, by omega, by omega, fun h => absurd h hlk⟩
              rwa [show h - 2 + 1 = h - 1 by omega] at this
            · -- it's full already
              have hno : ¬s.Has p.other x (h - 1) := fun h1 => by
                have : stand r h p s x = r + 2 := by simp [stand, hlk, hlt, h1]
                omega
              obtain ⟨q, hh⟩ : ∃ q, s.Has q x (h - 1) := ⟨(s x)[h - 1]'(by omega), List.getElem?_eq_getElem (by omega)⟩
              rcases Player.eq_or_eq_other p q with rfl | rfl
              · exact hm _ _ hh
              · exact absurd hh hno
        obtain ⟨i, h0, h1, h2, h3⟩ := hit_iff.1 hwin
        obtain ⟨x, r, hr, rfl⟩ := exists_bit (k + 3) i
        obtain ⟨rfl, hx, k0⟩ := hlast x r hr h0
        have e : ∀ j, bit (r + 3) x r + j * (r + 3 + 1) = bit (r + 3) (x + j) r := by intro j; simp only [bit, Nat.add_mul]; omega
        rw [show bit (r + 3) x r + (r + 3 + 1) = bit (r + 3) (x + 1) r by rw [← e 1]; omega] at h1
        rw [e] at h2 h3
        refine ⟨x, hx, h - 1, by omega, .inl fun j hj => ?_⟩
        match j, hj with
        | 0, _ => exact k0
        | 1, _ => exact (hlast _ _ hr h1).2.2
        | 2, _ => exact (hlast _ _ hr h2).2.2
        | 3, _ => exact (hlast _ _ hr h3).2.2
    · rw [Bool.and_eq_true, decide_eq_true_eq] at hx
      exact ⟨hx.1, ((hoddN x).1 hx.2).2.1⟩
    · cases hG : picked c x with
      | true => exact .inr fun r hi => hclosedC x r (by simp [hx, hG]) hi
      | false => exact .inl (by rw [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hx, (hoddN x).2 ⟨hx, ho, hG⟩⟩)
    · rw [Bool.and_eq_true, decide_eq_true_eq] at hx
      rw [Bool.eq_false_iff]
      intro hh
      rw [Bool.and_eq_true, decide_eq_true_eq] at hh
      rw [((hoddN x).1 hh.2).2.2] at hx
      exact absurd hx.2 (by simp)
  · -- no line for the opponent
    intro b hf hb k4
    refine ht.no_line hk hpar (by omega) hq hcalm (l := low) (noLines_iff.1 hn) (fun x r hr hi => hth x r hr ?_)
      (fun x r hi => ⟨hi.2.2.2.1, fun hlk hr => hi.2.2.2.2 hlk r hi.2.1 (Nat.le_refl _) hi.2.2.2.1 hr⟩) hf hb k4
    refine hi.imp id fun hh => ⟨?_, hh.2⟩
    simpa using hh.1

end lines

end Connect4
