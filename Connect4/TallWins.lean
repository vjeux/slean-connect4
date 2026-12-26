import Connect4.TallChecker
import Connect4.Steady

/-!
# Wins for all heights at once

`Connect4/TallChecker.lean` is about not losing. This is the same for wins: a table says what `p` does in the lowest `k` rows of a board with
`k + 2 * j` rows, and in a column that has got to row `k`, `p` answers on top. Only one thing is kept of such a column, in `next`:

* row `k`: an even number of cells is empty. `p` has the top disc.
* row `k + 1`: an odd number is empty, and `p` has the top disc.
* row `k + 2`: the column is full, and the opponent has the top disc.

A position is settled if answering on top is enough from there on: that's the rule of `Connect4/Steady.lean`, for all heights at once. The line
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

/-- Does `p` win by answering on top, with the steady columns in `c`? -/
noncomputable def steadyTall (w k H mine opp next c : Nat) : Bool :=
  let upTo := rows H (Nat.add k 1) w
  let row := upTo ^. rows H k w
  let room := next &. rows H k w
  let cells := among H c w
  let l := lowers (upTo ^. (upTo &. ((winning H mine &. upTo) >>. 1))) (Nat.add (Nat.div k 2) 1) room &. cells
  let ends := l |. (next &. cells)
  let free := freeTall w k H mine opp
  let theirs := (opp |. l) |. (aboveTall w k H mine opp |. (free ^. (free &. cells)))
  let loose := (opp |. room) ^. ((opp |. room) &. (mine <<. 1))
  both (evenly H (next &. stripesTall k H w) c w) <|
  both (Nat.beq (ends &. (row <<. 1)) 0) <|
  both (Bool.or (four H ((mine |. (l <<. 1)) &. rows H k w)) (hit (Nat.add H 1) (ends &. row))) <|
  both (Nat.beq (((room &. (opp <<. 1)) &. (opp <<. 2)) &. (opp <<. 3)) 0) <|
  both (Bool.not (through (Nat.add H 1) theirs loose)) <|
  both (Bool.not (through (Nat.add H 2) theirs loose)) (Bool.not (through H theirs loose))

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
theorem Towers.no_line {G : Nat → Bool} {Lo : Nat → Nat → Prop} {l A : Nat} (hk : 1 ≤ k) (hpar : (h - k) % 2 = 0) (hkh : k ≤ h)
    (ht : Towers w k h p s mine opp next) (hq : ¬s.Four w h p.other)
    (hcalm : (((next &&& rows (k + 3) k w) &&& (opp <<< 1)) &&& (opp <<< 2)) &&& (opp <<< 3) = 0)
    (hlines : ∀ d : Slope, through (d.step (k + 3))
      ((opp ||| l) ||| (aboveTall w k (k + 3) mine opp |||
        (freeTall w k (k + 3) mine opp ^^^ (freeTall w k (k + 3) mine opp &&& A))))
      ((opp ||| (next &&& rows (k + 3) k w)) ^^^ ((opp ||| (next &&& rows (k + 3) k w)) &&& (mine <<< 1))) = false)
    (hA : ∀ x r, r ≤ k + 3 → A.testBit (bit (k + 3) x r) = true → G x = true)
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
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true]
      by_cases hl : y < (s z).length
      · have hh := old _ _ hl hh
        by_cases h6 : y < k
        · exact .inl (.inl ((ht.opp _ _ (by omega)).2 ⟨h6, hh⟩))
        · exact .inr (.inl (above_bits hk ht.fits ht.mine ht.opp ht.above (fun c hc => (ht.even c hc).2) (by omega)
            (by omega) hh))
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
          · exact .inl (.inr (h2 h6 (by omega)))
          · refine .inr (.inl ?_)
            rw [testBit_aboveTall hk hfit.1 (by omega), ht.mine _ _ (by omega), ht.opp _ _ (by omega)]
            rcases has_top (p := p) hk (by omega : k ≤ (s z).length) with h7 | h7
            · have := (ht.even z h7).1
              exact .inl ⟨⟨by omega, h7⟩, by omega⟩
            · have := hne h7
              exact .inr ⟨⟨by omega, h7⟩, by omega⟩
        | false =>
          refine .inr (.inr (testBit_diff.2 ⟨?_, fun h7 => by rw [hA _ _ (by omega) h7] at hG; cases hG⟩))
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

/-- The cells that the opponent gets in the steady columns `G`, whatever the height of the board. In a column that hasn't got to row `k` yet
they are in `l`, as far as we look, and they stop where `p` completes a line. -/
def Gets (w k h : Nat) (s : Board) (G : Nat → Bool) (l : Nat) (x r : Nat) : Prop :=
  G x = true ∧ x < w ∧ (s x).length ≤ r ∧ r < h ∧ (r - (s x).length) % 2 = 0 ∧
    ((s x).length < k → ∀ r', (s x).length ≤ r' → r' ≤ r → (r' - (s x).length) % 2 = 0 → r' < k + 3 → l.testBit (bit (k + 3) x r') = true)

/-- `p` wins if it answers on top in the steady columns `c`: if `steadyTall` says yes, it's so on every board with `k + 2 * j` rows. -/
theorem steadyTall_holds {c : Nat} (hk : 1 ≤ k) (hpar : (h - k) % 2 = 0) (hkh : k + 2 ≤ h)
    (ht : Towers w k h p s mine opp next) (hp : steadyTall w k (k + 3) mine opp next c = true)
    (h4 : ¬s.Four w h p) (hq : ¬s.Four w h p.other) : Holds w h true p s := by
  simp only [steadyTall, both_iff, Bool.or_eq_true, Bool.not_eq_true', beq_iff, land_eq, lor_eq, xor_eq, shl_eq, shr_eq, Nat.add_eq] at hp
  obtain ⟨heven, hclosed, hwin, hcalm, l₁, l₂, l₃⟩ := hp
  generalize hgo' : rows (k + 3) (k + 1) w ^^^ (rows (k + 3) (k + 1) w &&&
    ((winning (k + 3) mine &&& rows (k + 3) (k + 1) w) >>> 1)) = go at *
  generalize hlow : lowers go (Nat.div k 2 + 1) (next &&& rows (k + 3) k w) = low at *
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
      Sub (lowers go n y) low → ∀ x r, r ≤ k + 3 → (lowers go n y).testBit (bit (k + 3) x r) = true → ∀ r', (s x).length ≤ r' → r' ≤ r →
        (r' - (s x).length) % 2 = 0 → low.testBit (bit (k + 3) x r') = true := by
    intro n
    induction n with
    | zero => intro y h1 _ _; exact h1
    | succ n ih =>
      intro y h1 h2 hsub x r hr hi r' h3 h5 h6
      have e : lowers go (n + 1) y = y ||| lowers go n ((y &&& go) <<< 2) := rfl
      rw [e, Nat.testBit_or, Bool.or_eq_true] at hi
      have hsub' : Sub (lowers go n ((y &&& go) <<< 2)) low := fun i hi => hsub i (by rw [e, Nat.testBit_or, hi, Bool.or_true])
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
  have hodd : ∀ x, x < w → picked c x = true → low.testBit (bit (k + 3) x (k + 1)) = true ∨ stand k h p s x = k + 1 → False := by
    intro x hx hG hh
    have h1 := (hends x (k + 1) (by omega)).2 ⟨hx, by omega, hG, hh.imp id fun e => e.symm⟩
    have h2 : ((l ||| (next &&& among (k + 3) c w)) &&& ((rows (k + 3) (k + 1) w ^^^ rows (k + 3) k w) <<< 1)).testBit
        (bit (k + 3) x (k + 1)) = true := by
      rw [Nat.testBit_and, h1, Nat.testBit_shiftLeft, show bit (k + 3) x (k + 1) - 1 = bit (k + 3) x k from rfl,
        (hrow x k (by omega)).2 ⟨hx, rfl⟩, decide_eq_true (by simp only [bit]; omega : bit (k + 3) x (k + 1) ≥ 1)]
      rfl
    rw [hclosed] at h2
    simp at h2
  -- an even number of cells is empty in a steady column, or it stops
  have hst : Steady w h true p s (picked c) (Gets w k h s (picked c) l)
      (fun x r => r ≤ k ∧ (winning (k + 3) mine).testBit (bit (k + 3) x r) = true) := by
    refine ⟨fun x r hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1⟩, fun x hx hG hlt => ⟨hG, hx, Nat.le_refl _, hlt, by omega, ?_⟩,
      fun x r hr hi => ?_, fun b hf hm x r ⟨hr, hi⟩ hh => ?_, .inr fun x r hi => ?_⟩
    · intro hlk r' h1 h2 h3 h5
      have : r' = (s x).length := by omega
      subst this
      exact (hL _ _ (by omega)).2 ⟨hstart x hx hlk, hx, h5, hG⟩
    · obtain ⟨hG, hx, h1, h2, h3, h5⟩ := hi
      by_cases hw : (winning (k + 3) mine).testBit (bit (k + 3) x (r + 1)) = true ∧ r + 1 ≤ k
      · exact .inl ⟨hw.2, hw.1⟩
      · refine .inr ⟨hG, hx, by omega, hr, by omega, fun hlk r' h6 h7 h8 h9 => ?_⟩
        by_cases e : r' = r + 2
        · subst e
          have h10 := ((hL x r (by omega)).1 (h5 hlk r h1 (Nat.le_refl _) h3 (by omega))).1
          exact (hL _ _ (by omega)).2 ⟨(hup x r (by omega) hx h10).resolve_left hw, hx, h9, hG⟩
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
    · -- the opponent can't fill it
      obtain ⟨hG, hx, h1, h2, h3, h5⟩ := hi
      apply Nat.lt_of_not_le
      intro hle
      have e : r + 1 = h := by omega
      by_cases hlk : (s x).length < k
      · -- it would have got to row `k + 1`
        have := h5 hlk (k + 1) (by omega) (by omega) (by omega) (by omega)
        exact hodd x hx hG (.inl ((hL x _ (by omega)).1 this).1)
      · refine hodd x hx hG (.inr ?_)
        rw [stand_high (by omega) (by omega)]
        omega
  -- the number of empty cells in the other columns
  have hstripe : ∀ x, x < w → (some? ((next &&& stripesTall k (k + 3) w) &&& column (k + 3) (k + 3) x) = true ↔ (h - (s x).length) % 2 = 1) := by
    intro x hx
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
    rw [some?_iff, ne_zero_iff, ← hstand]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨x', r, hr, rfl⟩ := exists_bit (k + 3) i
      rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true, ht.next _ _ hr, hs _ _ _ hr,
        testBit_column (by omega) hr] at hi
      obtain ⟨⟨⟨_, h1⟩, _, h2⟩, rfl, _⟩ := hi
      rw [← h1]; exact h2
    · intro hh
      have h1 := stand_le (k := k) (h := h) (p := p) (b := s) (c := x)
      refine ⟨bit (k + 3) x (stand k h p s x), ?_⟩
      rw [Nat.testBit_and, Nat.testBit_and, (ht.next _ _ (by omega)).2 ⟨hx, rfl⟩, (hs _ _ _ (by omega)).2 ⟨hx, hh⟩,
        (testBit_column (by omega) (by omega)).2 ⟨rfl, by omega⟩]
      rfl
  have hothers : ∀ n, n ≤ w → (evenly (k + 3) (next &&& stripesTall k (k + 3) w) c n = true ↔ others (picked c) h s n % 2 = 0) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ n ih =>
      intro hn
      have e : evenly (k + 3) (next &&& stripesTall k (k + 3) w) c (n + 1) =
        Bool.rec (Bool.xor (evenly (k + 3) (next &&& stripesTall k (k + 3) w) c n)
          (some? ((next &&& stripesTall k (k + 3) w) &&& column (k + 3) (k + 3) n)))
          (evenly (k + 3) (next &&& stripesTall k (k + 3) w) c n) (picked c n) := rfl
      have h1 := ih (by omega)
      have h2 := hstripe n (by omega)
      rw [e, others]
      cases hg : picked c n with
      | true =>
        show evenly (k + 3) (next &&& stripesTall k (k + 3) w) c n = true ↔ _
        rw [h1, ite_eq_left rfl, Nat.add_zero]
      | false =>
        show Bool.xor _ _ = true ↔ _
        rw [ite_eq_right (by simp)]
        cases ho : evenly (k + 3) (next &&& stripesTall k (k + 3) w) c n <;>
          cases hc : some? ((next &&& stripesTall k (k + 3) w) &&& column (k + 3) (k + 3) n) <;>
          simp only [ho, hc, Bool.false_eq_true, false_iff, true_iff, Bool.xor_self, Bool.xor_true, Bool.xor_false, Bool.not_false] at h1 h2 ⊢ <;>
          omega
  refine Before.holds hst (fun b hf hb k4 => ?_) (fun _ b hf hm ha => ?_) _ s rfl
    (Before.start hst ht.fits ((hothers w (Nat.le_refl w)).1 heven)) h4
  · -- no line for the opponent
    refine ht.no_line hk hpar (by omega) hq hcalm (l := l) (A := among (k + 3) c w) (fun | .flat => l₁ | .up => l₂ | .down => l₃)
      (fun x r hr hi => ((testBit_among w x r hr).1 hi).2.2) (fun x r hi => ⟨hi.2.2.2.2.1, fun hlk hr => ?_⟩) hf hb k4
    exact hi.2.2.2.2.2 hlk r hi.2.2.1 (Nat.le_refl _) hi.2.2.2.2.1 hr
  · -- a line for `p`
    have hget : ∀ x r, x < w → picked c x = true → low.testBit (bit (k + 3) x r) = true → r < k + 3 → r + 1 < h → b.Has p x (r + 1) := by
      intro x r hx hG hi hr hrh
      obtain ⟨_, h1, h2⟩ := hin x r (by omega) hi
      exact ha x r ⟨hG, hx, h1, by omega, h2, fun _ r' h3 h5 h6 h7 => (hL _ _ (by omega)).2 ⟨hall x r (by omega) hi r' h3 h5 h6, hx, h7, hG⟩⟩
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
          obtain ⟨_, h1, h2⟩ := hin x r (by omega) hi
          have h3 := (hup x r (Nat.le_refl _) hx hi).resolve_left (by omega)
          have := ha x (h - 2) ⟨hG, hx, by omega, by omega, by omega, fun _ r' h5 h6 h7 h8 => (hL _ _ (by omega)).2
            ⟨hall x (r + 2) (by omega) h3 r' h5 (by omega) h7, hx, h8, hG⟩⟩
          rwa [show h - 2 + 1 = h - 1 by omega] at this
        · have hle := ht.fits.height x
          have hi : r = stand r h p s x := hi.resolve_left fun hi => hlk (hin x r (by omega) hi).1
          by_cases hlt : (s x).length < h
          · rw [stand_high (by omega) hlt] at hi
            have := ha x (h - 2) ⟨hG, hx, by omega, by omega, by omega, fun h => absurd h hlk⟩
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

end lines

/-! ## The checker -/

/-- Is this position, with the opponent to move, won for `p`? Of the kinds, `0` means that it's in the table, `1` that its mirror image is, and
from `2` on that `p` answers on top from here on, with the steady columns `kind - 2`. -/
noncomputable def settledWin (w k H : Nat) (t : Table) (kind mine opp next : Nat) : Bool :=
  let n := Nat.mul w (Nat.add H 1)
  Nat.rec (motive := fun _ => Bool) (t.find n (Nat.add mine next) mine opp next)
    (fun kind _ => Nat.rec (motive := fun _ => Bool)
      (let mm := mirror H w mine
       let mn := mirror H w next
       t.find n (Nat.add mm mn) mm (mirror H w opp) mn)
      (fun c _ => steadyTall w k H mine opp next c) kind) kind

/-- Is the reply `q` good? It's `p`'s turn. `q` has 5 bits for the column, and the rest is the kind of position it leads to. If the lowest `k`
cells of the column are taken, `p` drops a disc somewhere above them, which needs an odd number of empty cells there. -/
noncomputable def replyWin (w k H : Nat) (t : Table) (mine opp next q : Nat) : Bool :=
  let d := Nat.mod q 32
  let kind := Nat.div q 32
  let m := next &. column H k d
  pick (some? m) (settledWin w k H t kind (mine |. m) opp (move next m (m <<. 1))) <|
  let m := next &. cell H (Nat.add k 1) d
  both (some? m) (settledWin w k H t kind mine opp (move next m (m >>. 1)))

/-- Check one position of the table. In the replies, the first 16 bits say how many bits each of them takes. If the opponent moves into row
`k - 1`, `p` answers on top. -/
noncomputable def entryWin (w k H : Nat) (t : Table) (mine opp next replies : Nat) : Bool :=
  let wins := winning H mine &. rows H k w
  let size := Nat.mod replies 65536
  let replies := Nat.div replies 65536
  both (quietTall w k H mine opp) <|
  both (some? (next &. (rows H k w |. ((rows H (Nat.add k 1) w ^. rows H k w) <<. 1)))) <|
  columns (fun c =>
    let q := Nat.mod (replies >>. (Nat.mul size c)) (Nat.pow 2 size)
    let m := next &. column H k c
    pick (some? m)
      (let opp' := opp |. m
       both (quietTall w k H mine opp') <|
       pick (some? (m &. cell H (Nat.sub k 1) c))
         (pick (some? (wins &. (next ^. m))) true (settledWin w k H t q mine opp' (move next m (m <<. 2))))
         (let next' := move next m (m <<. 1)
          pick (some? (wins &. next')) true (replyWin w k H t mine opp' next' q)))
      (let m := next &. cell H (Nat.add k 1) c
       pick (some? m)
         (pick (some? (wins &. next)) true (replyWin w k H t mine opp (move next m (m <<. 1)) q)) true)) w

/-- Check one entry of the table `t`. `H` has to be `k + 3`. -/
noncomputable def Table.goodWin (w k H : Nat) (t : Table) (x : Nat) : Bool :=
  let n := Nat.mul w (Nat.add H 1)
  entryWin w k H t (field n x 0) (field n x 1) (field n x 2) (x >>. Nat.mul n 3)

/-! ## Moves -/

section moves

variable {w k h : Nat} {p : Player} {b : Board} {mine opp next c m : Nat}

/-- How the columns stand after a disc of `p`. -/
theorem stand_mine {c x : Nat} (hc : (b c).length < h) :
    stand k h p (b.drop p c) x = if x = c then
      (if (b c).length + 1 < k then (b c).length + 1 else if (b c).length + 1 < h then k + (h - (b c).length - 1) % 2 else k)
      else stand k h p b x := by
  by_cases e : x = c
  · subst e
    rw [ite_eq_left rfl]
    unfold stand
    rw [length_drop_same]
    by_cases h1 : (b x).length + 1 < k
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : (b x).length + 1 < h
      · rw [ite_eq_left h2, ite_eq_left h2, Nat.sub_sub]
      · have : ¬(b.drop p x).Has p.other x (h - 1) := fun hh => by
          rcases has_drop.1 hh with hh | ⟨h3, _⟩
          · have := hh.lt; omega
          · exact p.other_ne h3
        rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right this]
  · rw [ite_eq_right e]
    exact stand_congr (Board.drop_ne _ _ e)

/-- How the columns stand after a disc of the opponent. -/
theorem stand_theirs {c x : Nat} (hc : (b c).length < h) :
    stand k h p (b.drop p.other c) x = if x = c then
      (if (b c).length + 1 < k then (b c).length + 1 else if (b c).length + 1 < h then k + (h - (b c).length - 1) % 2 else k + 2)
      else stand k h p b x := by
  by_cases e : x = c
  · subst e
    rw [ite_eq_left rfl]
    unfold stand
    rw [length_drop_same]
    by_cases h1 : (b x).length + 1 < k
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : (b x).length + 1 < h
      · rw [ite_eq_left h2, ite_eq_left h2, Nat.sub_sub]
      · have : (b.drop p.other x).Has p.other x (h - 1) := has_drop.2 (.inr ⟨rfl, rfl, by omega⟩)
        rw [ite_eq_right h2, ite_eq_right h2, ite_eq_left this]
  · rw [ite_eq_right e]
    exact stand_congr (Board.drop_ne _ _ e)

theorem has_top_drop {q q' : Player} {c x : Nat} (hx : k ≤ (b x).length) (hk : 1 ≤ k) :
    (b.drop q c).Has q' x (k - 1) ↔ b.Has q' x (k - 1) := by
  rw [has_drop]
  refine ⟨fun h => h.resolve_right fun ⟨_, h1, h2⟩ => ?_, .inl⟩
  subst h1
  omega

/-- `p` drops a disc in the lowest `k` rows. -/
theorem Towers.mine_drops (ht : Towers w k h p b mine opp next) (hk : 1 ≤ k) (hkh : k + 2 ≤ h) (hpar : (h - k) % 2 = 0)
    (hc : c < w) (hl : (b c).length < k) (hm : ∀ i, m.testBit i = true ↔ i = bit (k + 3) c (b c).length) :
    Towers w k h p (b.drop p c) (mine ||| m) opp (move next m (m <<< 1)) where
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
    refine testBit_move (r := (b c).length + 1) (l := stand k h p b) ht.next (by rw [stand_low hl]; exact hm) (testBit_shl_one_bit hm) hc
      (by have := stand_le (k := k) (h := h) (p := p) (b := b) (c := c); omega) (by omega) (by rw [stand_low hl]; omega)
      (fun x hx => by rw [stand_mine (by omega), ite_eq_right hx]) ?_
    rw [stand_mine (by omega), ite_eq_left rfl]
    split
    · rfl
    · rw [ite_eq_left (by omega)]; omega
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
  even x h1 := by
    by_cases e : x = c
    · subst e
      have hlen := h1.lt
      rw [length_drop_same] at hlen ⊢
      refine ⟨by omega, fun h2 => ?_⟩
      have := h2.lt
      rw [length_drop_same] at this
      omega
    · rw [length_drop_ne _ _ e]
      have h1 := (has_drop.1 h1).resolve_right fun h => e h.2.1
      exact ⟨(ht.even x h1).1, fun h2 => (ht.even x h1).2 ((has_drop.1 h2).resolve_right fun h => e h.2.1)⟩

/-- The opponent drops a disc in the lowest `k` rows, and there is room for a disc on it below row `k`. -/
theorem Towers.opp_drops (ht : Towers w k h p b mine opp next) (hkh : k + 2 ≤ h) (hc : c < w) (hl : (b c).length + 1 < k)
    (hm : ∀ i, m.testBit i = true ↔ i = bit (k + 3) c (b c).length) :
    Towers w k h p (b.drop p.other c) mine (opp ||| m) (move next m (m <<< 1)) where
  fits := ht.fits.drop ⟨hc, by omega⟩
  mine x r hr := by
    rw [ht.mine x r hr, has_drop]
    simp [p.ne_other]
  opp x r hr := by
    rw [Nat.testBit_or, Bool.or_eq_true, ht.opp x r hr, hm, bit_inj hr (by omega), has_drop]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨rfl, rfl⟩)
      · exact ⟨h1, .inl h2⟩
      · exact ⟨by omega, .inr ⟨rfl, rfl, rfl⟩⟩
    · rintro ⟨h1, h2 | ⟨_, h2⟩⟩
      · exact .inl ⟨h1, h2⟩
      · exact .inr h2
  next := by
    refine testBit_move (r := (b c).length + 1) (l := stand k h p b) ht.next (by rw [stand_low (by omega)]; exact hm) (testBit_shl_one_bit hm) hc
      (by have := stand_le (k := k) (h := h) (p := p) (b := b) (c := c); omega) (by omega) (by rw [stand_low (by omega)]; omega)
      (fun x hx => by rw [stand_theirs (by omega), ite_eq_right hx]) ?_
    rw [stand_theirs (by omega), ite_eq_left rfl, ite_eq_left hl]
  above x r hr hx := by
    rcases has_drop.1 hx with hx | ⟨_, rfl, rfl⟩
    · obtain ⟨s, hs, hh⟩ := ht.above x r hr hx
      exact ⟨s, hs, has_drop.2 (.inl hh)⟩
    · omega
  top x h1 h2 := by
    by_cases e : x = c
    · subst e
      rw [length_drop_same] at h1
      omega
    · rw [length_drop_ne _ _ e] at h1 h2 ⊢
      obtain ⟨s, hs, hh⟩ := ht.top x h1 h2
      exact ⟨s, hs, has_drop.2 (.inl hh)⟩
  even x h1 := by
    have h1 := (has_drop.1 h1).resolve_right fun h => p.ne_other h.1
    have hne : x ≠ c := fun e => by have := h1.lt; rw [e] at this; omega
    rw [length_drop_ne _ _ hne]
    exact ⟨(ht.even x h1).1, fun h2 => (ht.even x h1).2 ((has_drop.1 h2).resolve_right fun h => p.ne_other h.1)⟩

/-- The opponent drops a disc into row `k - 1`, and `p` answers on top. -/
theorem Towers.opp_top (ht : Towers w k h p b mine opp next) (hkh : k + 2 ≤ h) (hpar : (h - k) % 2 = 0)
    (hc : c < w) (hl : (b c).length + 1 = k) (hm : ∀ i, m.testBit i = true ↔ i = bit (k + 3) c (b c).length) :
    Towers w k h p ((b.drop p.other c).drop p c) mine (opp ||| m) (move next m (m <<< 2)) where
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
    rw [Nat.testBit_or, Bool.or_eq_true, ht.opp x r hr, hm, bit_inj hr (by omega), has_theirs]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨rfl, rfl⟩)
      · exact ⟨h1, .inl h2⟩
      · exact ⟨by omega, .inr ⟨rfl, rfl⟩⟩
    · rintro ⟨h1, h2 | h2⟩
      · exact .inl ⟨h1, h2⟩
      · exact .inr h2
  next := by
    refine testBit_move (r := (b c).length + 2) (l := stand k h p b) ht.next (by rw [stand_low (by omega)]; exact hm) (testBit_shl_one_bit hm) hc
      (by have := stand_le (k := k) (h := h) (p := p) (b := b) (c := c); omega) (by omega) (by rw [stand_low (by omega)]; omega)
      (fun x hx => by rw [stand_mine (by rw [length_drop_same]; omega), ite_eq_right hx, stand_theirs (by omega), ite_eq_right hx]) ?_
    rw [stand_mine (by rw [length_drop_same]; omega), ite_eq_left rfl, length_drop_same, ite_eq_right (by omega), ite_eq_left (by omega)]
    omega
  above x r hr hx := by
    rcases has_theirs.1 hx with hx | ⟨rfl, rfl⟩
    · obtain ⟨s, hs, hh⟩ := ht.above x r hr hx
      exact ⟨s, hs, has_mine.2 (.inl hh)⟩
    · omega
  top x h1 h2 := by
    by_cases e : x = c
    · subst e
      exact ⟨_, length_drop_same _ _ _, has_drop.2 (.inr ⟨rfl, rfl, rfl⟩)⟩
    · rw [length_drop_ne _ _ e, length_drop_ne _ _ e] at h1 h2 ⊢
      obtain ⟨s, hs, hh⟩ := ht.top x h1 h2
      exact ⟨s, hs, has_mine.2 (.inl hh)⟩
  even x h1 := by
    have hne : x ≠ c := by
      rintro rfl
      rcases has_mine.1 h1 with h1 | ⟨_, h1⟩
      · have := h1.lt; omega
      · rw [length_drop_same] at h1; omega
    rw [length_drop_ne _ _ hne, length_drop_ne _ _ hne]
    have h1 := (has_mine.1 h1).resolve_right fun h => hne h.1
    exact ⟨(ht.even x h1).1, fun h2 => (ht.even x h1).2 ((has_mine.1 h2).resolve_right fun h => hne h.1)⟩

/-- The opponent drops a disc above row `k`, and `p` answers on top: nothing changes. -/
theorem Towers.opp_above (ht : Towers w k h p b mine opp next) (hk : 1 ≤ k) (hc : c < w)
    (hl : k ≤ (b c).length) (hh : (b c).length + 1 < h) :
    Towers w k h p ((b.drop p.other c).drop p c) mine opp next where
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
    rw [ht.opp x r hr, has_theirs]
    constructor
    · exact fun ⟨h1, h2⟩ => ⟨h1, .inl h2⟩
    · rintro ⟨h1, h2 | ⟨rfl, h2⟩⟩
      · exact ⟨h1, h2⟩
      · omega
  next x r hr := by
    rw [ht.next x r hr, stand_mine (by rw [length_drop_same]; omega)]
    by_cases e : x = c
    · subst e
      rw [ite_eq_left rfl, stand_high hl (by omega), length_drop_same, ite_eq_right (by omega)]
      split <;> omega
    · rw [ite_eq_right e, stand_theirs (by omega), ite_eq_right e]
  above x r hr hx := by
    rcases has_theirs.1 hx with hx | ⟨rfl, rfl⟩
    · obtain ⟨s, hs, hh⟩ := ht.above x r hr hx
      exact ⟨s, hs, has_mine.2 (.inl hh)⟩
    · obtain ⟨s, hs, hh⟩ := ht.top x hl (by omega)
      exact ⟨s, hs, has_mine.2 (.inl hh)⟩
  top x h1 h2 := by
    by_cases e : x = c
    · subst e
      exact ⟨_, length_drop_same _ _ _, has_drop.2 (.inr ⟨rfl, rfl, rfl⟩)⟩
    · rw [length_drop_ne _ _ e, length_drop_ne _ _ e] at h1 h2 ⊢
      obtain ⟨s, hs, hh⟩ := ht.top x h1 h2
      exact ⟨s, hs, has_mine.2 (.inl hh)⟩
  even x h1 := by
    have h1 : b.Has p x (k - 1) := (has_mine.1 h1).resolve_right fun ⟨_, h⟩ => by rw [length_drop_same] at h; omega
    have h2 := ht.even x h1
    by_cases e : x = c
    · subst e
      rw [length_drop_same, length_drop_same]
      exact ⟨by omega, fun h3 => h2.2 ((has_mine.1 h3).resolve_right fun ⟨_, h⟩ => by rw [length_drop_same] at h; omega)⟩
    · rw [length_drop_ne _ _ e, length_drop_ne _ _ e]
      exact ⟨h2.1, fun h3 => h2.2 ((has_mine.1 h3).resolve_right fun h => e h.1)⟩

/-- The opponent takes the last cell of a column. -/
theorem Towers.opp_last (ht : Towers w k h p b mine opp next) (hkh : k + 2 ≤ h) (hc : c < w) (hl : k ≤ (b c).length)
    (hh : (b c).length + 1 = h) (hm : ∀ i, m.testBit i = true ↔ i = bit (k + 3) c (k + 1)) :
    Towers w k h p (b.drop p.other c) mine opp (move next m (m <<< 1)) where
  fits := ht.fits.drop ⟨hc, by omega⟩
  mine x r hr := by
    rw [ht.mine x r hr, has_drop]
    simp [p.ne_other]
  opp x r hr := by
    rw [ht.opp x r hr, has_drop]
    constructor
    · exact fun ⟨h1, h2⟩ => ⟨h1, .inl h2⟩
    · rintro ⟨h1, h2 | ⟨_, rfl, h2⟩⟩
      · exact ⟨h1, h2⟩
      · omega
  next := by
    have e : stand k h p b c = k + 1 := by rw [stand_high hl (by omega)]; omega
    refine testBit_move (r := k + 2) (l := stand k h p b) ht.next (by rw [e]; exact hm) (testBit_shl_one_bit hm) hc
      (by omega) (by omega) (by rw [e]; omega) (fun x hx => by rw [stand_theirs (by omega), ite_eq_right hx]) ?_
    rw [stand_theirs (by omega), ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]
  above x r hr hx := by
    rcases has_drop.1 hx with hx | ⟨_, rfl, rfl⟩
    · obtain ⟨s, hs, hh⟩ := ht.above x r hr hx
      exact ⟨s, hs, has_drop.2 (.inl hh)⟩
    · obtain ⟨s, hs, hh⟩ := ht.top x hl (by omega)
      exact ⟨s, hs, has_drop.2 (.inl hh)⟩
  top x h1 h2 := by
    by_cases e : x = c
    · subst e
      rw [length_drop_same] at h2
      omega
    · rw [length_drop_ne _ _ e] at h1 h2 ⊢
      obtain ⟨s, hs, hh⟩ := ht.top x h1 h2
      exact ⟨s, hs, has_drop.2 (.inl hh)⟩
  even x h1 := by
    have h1 := (has_drop.1 h1).resolve_right fun h => p.ne_other h.1
    have h2 := ht.even x h1
    have hne : x ≠ c := by rintro rfl; omega
    rw [length_drop_ne _ _ hne]
    exact ⟨h2.1, fun h3 => h2.2 ((has_drop.1 h3).resolve_right fun h => p.ne_other h.1)⟩

/-- `p` drops a disc above row `k` in a column with an odd number of empty cells. -/
theorem Towers.mine_above (ht : Towers w k h p b mine opp next) (hk : 1 ≤ k) (hc : c < w)
    (hl : k ≤ (b c).length) (hh : (h - (b c).length) % 2 = 1) (hm : ∀ i, m.testBit i = true ↔ i = bit (k + 3) c (k + 1)) :
    Towers w k h p (b.drop p c) mine opp (move next m (m >>> 1)) where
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
    have e : stand k h p b c = k + 1 := by rw [stand_high hl (by omega)]; omega
    refine testBit_move (r := k) (l := stand k h p b) ht.next (by rw [e]; exact hm) (testBit_shr_one_bit hm) hc
      (by omega) (by omega) (by rw [e]; omega) (fun x hx => by rw [stand_mine (by omega), ite_eq_right hx]) ?_
    rw [stand_mine (by omega), ite_eq_left rfl, ite_eq_right (by omega)]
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
  even x h1 := by
    have h1 : b.Has p x (k - 1) := (has_drop.1 h1).resolve_right fun ⟨_, h, h'⟩ => by subst h; omega
    have h2 := ht.even x h1
    have hne : x ≠ c := by rintro rfl; omega
    rw [length_drop_ne _ _ hne]
    exact ⟨h2.1, fun h3 => h2.2 ((has_drop.1 h3).resolve_right fun h => hne h.2.1)⟩

/-- The mirror image. -/
theorem Towers.flip (ht : Towers w k h p b mine opp next) (hk : 1 ≤ k) :
    Towers w k h p (Connect4.flip w b) (mirror (k + 3) w mine) (mirror (k + 3) w opp) (mirror (k + 3) w next) where
  fits := fits_flip ht.fits
  mine x r hr := by
    rw [testBit_mirror hr, ht.mine _ _ hr, has_flip]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩⟩
  opp x r hr := by
    rw [testBit_mirror hr, ht.opp _ _ hr, has_flip]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩⟩
  next x r hr := by
    rw [testBit_mirror hr, ht.next _ _ hr]
    have key : ∀ x, x < w → stand k h p (Connect4.flip w b) x = stand k h p b (w - 1 - x) := fun x hx =>
      stand_congr (flip_lt b hx)
    constructor
    · rintro ⟨hc, _, e⟩
      exact ⟨hc, by rw [key x hc]; exact e⟩
    · rintro ⟨hc, e⟩
      exact ⟨hc, by omega, by rwa [key x hc] at e⟩
  above x r hr hx := by
    obtain ⟨h1, h2⟩ := has_flip.1 hx
    obtain ⟨s, hs, hh⟩ := ht.above _ _ hr h2
    exact ⟨s, hs, has_flip.2 ⟨h1, hh⟩⟩
  top x h1 h2 := by
    by_cases hx : x < w
    · rw [flip_lt _ hx] at h1 h2 ⊢
      obtain ⟨s, hs, hh⟩ := ht.top _ h1 h2
      exact ⟨s, hs, has_flip.2 ⟨hx, hh⟩⟩
    · rw [flip_ge b (by omega)] at h1
      simp only [List.length_nil] at h1
      omega
  even x h1 := by
    obtain ⟨hx, h1⟩ := has_flip.1 h1
    rw [flip_lt _ hx]
    exact ⟨(ht.even _ h1).1, fun h2 => (ht.even _ h1).2 (has_flip.1 h2).2⟩

end moves

/-! ## The checker is right -/

section sound

variable {w k h : Nat} {p : Player} {b : Board} {mine opp next c m : Nat}

/-- A free cell below row `k`. -/
theorem Towers.low_bit (ht : Towers w k h p b mine opp next) (hm : next &&& column (k + 3) k c ≠ 0) :
    c < w ∧ (b c).length < k ∧ ∀ i, (next &&& column (k + 3) k c).testBit i = true ↔ i = bit (k + 3) c (b c).length := by
  have key : ∀ x r, r ≤ k + 3 → ((next &&& column (k + 3) k c).testBit (bit (k + 3) x r) = true ↔
      x = c ∧ r = (b c).length ∧ c < w ∧ (b c).length < k) := by
    intro x r hr
    rw [Nat.testBit_and, Bool.and_eq_true, ht.next x r hr, testBit_column (by omega) hr]
    constructor
    · rintro ⟨⟨h1, h2⟩, rfl, h3⟩
      by_cases hl : (b x).length < k
      · exact ⟨rfl, by rwa [stand_low hl] at h2, h1, hl⟩
      · have := stand_ge (h := h) (p := p) (Nat.not_lt.1 hl)
        omega
    · rintro ⟨rfl, h1, h2, h3⟩
      exact ⟨⟨h2, by rw [stand_low h3]; exact h1⟩, rfl, by omega⟩
  obtain ⟨i, hi⟩ := ne_zero_iff.1 hm
  obtain ⟨x, r, hr, rfl⟩ := exists_bit (k + 3) i
  obtain ⟨_, _, h1, h2⟩ := (key x r hr).1 hi
  refine ⟨h1, h2, fun i => ?_⟩
  obtain ⟨x, r, hr, rfl⟩ := exists_bit (k + 3) i
  rw [key x r hr, bit_inj hr (by omega)]
  simp [h1, h2]

theorem Towers.low_ne_zero (ht : Towers w k h p b mine opp next) (hc : c < w) (hl : (b c).length < k) :
    next &&& column (k + 3) k c ≠ 0 := by
  rw [ne_zero_iff]
  refine ⟨bit (k + 3) c (b c).length, ?_⟩
  rw [Nat.testBit_and, Bool.and_eq_true, ht.next _ _ (by omega), testBit_column (by omega) (by omega), stand_low hl]
  exact ⟨⟨hc, rfl⟩, rfl, hl⟩

/-- A full column has row `k` or `k + 2`. -/
theorem stand_full (hl : k ≤ (b c).length) (hh : h ≤ (b c).length) : stand k h p b c = k ∨ stand k h p b c = k + 2 := by
  unfold stand
  rw [ite_eq_right (Nat.not_lt.2 hl), ite_eq_right (Nat.not_lt.2 hh)]
  split
  · exact .inr rfl
  · exact .inl rfl

/-- An odd number of empty cells above row `k`. -/
theorem Towers.high_bit (ht : Towers w k h p b mine opp next) (hm : next &&& cell (k + 3) (k + 1) c ≠ 0) :
    c < w ∧ k ≤ (b c).length ∧ (h - (b c).length) % 2 = 1 ∧
      ∀ i, (next &&& cell (k + 3) (k + 1) c).testBit i = true ↔ i = bit (k + 3) c (k + 1) := by
  obtain ⟨i, hi⟩ := ne_zero_iff.1 hm
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_cell] at hi
  obtain ⟨h1, rfl⟩ := hi
  have h2 := (ht.next c (k + 1) (by omega)).1 h1
  have h3 : k ≤ (b c).length := Nat.le_of_not_lt fun h => by rw [stand_low h] at h2; omega
  have h4 : (b c).length < h := Nat.lt_of_not_le fun h => by have := stand_full (p := p) h3 h; omega
  rw [stand_high h3 h4] at h2
  refine ⟨h2.1, h3, by omega, fun i => ?_⟩
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_cell]
  constructor
  · exact fun h => h.2
  · rintro rfl
    exact ⟨h1, rfl⟩

theorem Towers.high_ne_zero (ht : Towers w k h p b mine opp next) (hc : c < w) (hl : k ≤ (b c).length)
    (hh : (h - (b c).length) % 2 = 1) : next &&& cell (k + 3) (k + 1) c ≠ 0 := by
  rw [ne_zero_iff]
  refine ⟨bit (k + 3) c (k + 1), ?_⟩
  rw [Nat.testBit_and, Bool.and_eq_true, ht.next _ _ (by omega), testBit_cell, stand_high hl (by omega)]
  exact ⟨⟨hc, by omega⟩, rfl⟩

/-- The numbers for a board on which it's `p`'s turn. -/
theorem Towers.mine_bits (ht : Towers w k h p b mine opp next) (c : Nat) : ∀ x r, r ≤ k + 3 →
    (mine.testBit (bit (k + 3) x r) = true ↔ r < k ∧ (b.drop p.other c).Has p x r) := by
  intro x r hr
  rw [ht.mine x r hr, has_drop]
  simp [p.ne_other]

theorem Towers.opp_bits_low (ht : Towers w k h p b mine opp next) (hl : (b c).length < k)
    (hm : ∀ i, m.testBit i = true ↔ i = bit (k + 3) c (b c).length) : ∀ x r, r ≤ k + 3 →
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

theorem Towers.opp_bits_high (ht : Towers w k h p b mine opp next) (hl : k ≤ (b c).length) : ∀ x r, r ≤ k + 3 →
    (opp.testBit (bit (k + 3) x r) = true ↔ r < k ∧ (b.drop p.other c).Has p.other x r) := by
  intro x r hr
  rw [ht.opp x r hr, has_drop]
  constructor
  · exact fun ⟨h1, h2⟩ => ⟨h1, .inl h2⟩
  · rintro ⟨h1, h2 | ⟨_, rfl, h2⟩⟩
    · exact ⟨h1, h2⟩
    · omega

/-- The opponent's disc has completed no line, if `quietTall` says so for the new numbers. -/
theorem Towers.quiet (ht : Towers w k h p b mine opp next) (hk : 1 ≤ k) (hc : b.Legal w h c) {opp' : Nat}
    (hopp : ∀ x r, r ≤ k + 3 → (opp'.testBit (bit (k + 3) x r) = true ↔ r < k ∧ (b.drop p.other c).Has p.other x r))
    (hp : ¬(b.drop p.other c).Four w h p) (hq : quietTall w k (k + 3) mine opp' = true) : ¬(b.drop p.other c).Four w h p.other := by
  refine quietTall_sound hk (ht.fits.drop hc) (ht.mine_bits c) hopp (fun x r hr hx => ?_) (fun x h1 h2 => ?_) hp hq
  · rcases has_drop.1 hx with hx | ⟨_, rfl, rfl⟩
    · obtain ⟨s, hs, hh⟩ := ht.above x r hr hx
      exact ⟨s, hs, has_drop.2 (.inl hh)⟩
    · obtain ⟨s, hs, hh⟩ := ht.top x hr hc.2
      exact ⟨s, hs, has_drop.2 (.inl hh)⟩
  · exact (ht.even x ((has_drop.1 h1).resolve_right fun h => p.ne_other h.1)).2 ((has_drop.1 h2).resolve_right fun h => p.ne_other h.1)

/-- What `settledWin` says is true, if the table is good for boards with fewer empty cells. -/
theorem settledWin_sound {t : Table} {kind n : Nat} (hk : 1 ≤ k) (hpar : (h - k) % 2 = 0) (hkh : k + 2 ≤ h)
    (hrec : ∀ (b' : Board) (key m o x : Nat), empties h b' w < n → t.find (w * (k + 3 + 1)) key m o x = true →
      Towers w k h p b' m o x → ¬b'.Four w h p → ¬b'.Four w h p.other → Holds w h true p b')
    (hn : empties h b w < n) (ht : Towers w k h p b mine opp next) (hp : ¬b.Four w h p) (hq : ¬b.Four w h p.other)
    (hs : settledWin w k (k + 3) t kind mine opp next = true) : Holds w h true p b := by
  match kind with
  | 0 => exact hrec b _ _ _ _ hn hs ht hp hq
  | 1 =>
    refine (holds_flip ht.fits).1 (hrec _ _ _ _ _ (by rwa [empties_flip]) hs (ht.flip hk) ?_ ?_)
    · exact fun h4 => hp h4.flip
    · exact fun h4 => hq h4.flip
  | kind + 2 => exact steadyTall_holds hk hpar hkh ht hs hp hq

/-- A good reply is one after which `p` has won, or wins. -/
theorem replyWin_sound {t : Table} {q n : Nat} (hk : 1 ≤ k) (hpar : (h - k) % 2 = 0) (hkh : k + 2 ≤ h)
    (hrec : ∀ (b' : Board) (key m o x : Nat), empties h b' w < n → t.find (w * (k + 3 + 1)) key m o x = true →
      Towers w k h p b' m o x → ¬b'.Four w h p → ¬b'.Four w h p.other → Holds w h true p b')
    (hn : empties h b w ≤ n) (ht : Towers w k h p b mine opp next) (hq : ¬b.Four w h p.other)
    (hr : replyWin w k (k + 3) t mine opp next q = true) :
    ∃ d, b.Legal w h d ∧ ((b.drop p d).Four w h p ∨ Holds w h true p (b.drop p d)) := by
  have fin : ∀ d mine' next', b.Legal w h d → Towers w k h p (b.drop p d) mine' opp next' →
      settledWin w k (k + 3) t (Nat.div q 32) mine' opp next' = true →
      ∃ d, b.Legal w h d ∧ ((b.drop p d).Four w h p ∨ Holds w h true p (b.drop p d)) := by
    intro d mine' next' hd ht' hs
    refine ⟨d, hd, ?_⟩
    by_cases h4 : (b.drop p d).Four w h p
    · exact .inl h4
    · have := empties_drop (p := p) hd
      exact .inr (settledWin_sound hk hpar hkh hrec (by omega) ht' h4 (not_four_other hq) hs)
  simp only [replyWin, pick_iff, both_iff, some?_iff, land_eq, lor_eq, shl_eq, shr_eq, Nat.add_eq] at hr
  rcases hr with ⟨hm, hs⟩ | ⟨_, hm, hs⟩
  · obtain ⟨hd, hl, hbit⟩ := ht.low_bit hm
    exact fin _ _ _ ⟨hd, by omega⟩ (ht.mine_drops hk hkh hpar hd hl hbit) hs
  · obtain ⟨hd, hl, hodd, hbit⟩ := ht.high_bit hm
    exact fin _ _ _ ⟨hd, by omega⟩ (ht.mine_above hk hd hl hodd hbit) hs

/-- The cells that show that the opponent has a move. -/
theorem testBit_moves {c r : Nat} (hr : r ≤ k + 3)
    (hi : (rows (k + 3) k w ||| ((rows (k + 3) (k + 1) w ^^^ rows (k + 3) k w) <<< 1)).testBit (bit (k + 3) c r) = true) :
    r < k ∨ r = k + 1 := by
  rw [Nat.testBit_or, Bool.or_eq_true, testBit_rows (by omega) hr, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hi
  rcases hi with hi | ⟨h1, hi⟩
  · exact .inl hi.2
  · obtain ⟨c', r', hr', e⟩ := exists_bit (k + 3) (bit (k + 3) c r - 1)
    rw [e, testBit_between (by omega) (by omega) hr'] at hi
    have : bit (k + 3) c r = bit (k + 3) c' (r' + 1) := by rw [bit_up]; omega
    have := ((bit_inj hr (by omega)).1 this).2
    omega

/-- **The checker is right:** with a table that it accepts, `p` wins on every board that's higher than `k` by 2, 4, 6 rows and so on. -/
theorem towers_holds {t : Table} (hk : 1 ≤ k) (hpar : (h - k) % 2 = 0) (hkh : k + 2 ≤ h)
    (ht : t.all (t.goodWin w k (k + 3)) = true) : ∀ (n : Nat) (b : Board) (key mine opp next : Nat), empties h b w = n →
      t.find (w * (k + 3 + 1)) key mine opp next = true → Towers w k h p b mine opp next → ¬b.Four w h p → ¬b.Four w h p.other →
      Holds w h true p b := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro b key mine opp next hn hf hs hp hq
    obtain ⟨x, he, rfl, rfl, rfl⟩ := Table.find_all hf ht
    simp only [Table.goodWin, entryWin, both_iff, columns_iff, land_eq, lor_eq, xor_eq, shl_eq, shr_eq, Nat.mul_eq, Nat.add_eq,
      Nat.sub_eq, some?_iff] at he
    obtain ⟨hquiet, hmove, hcols⟩ := he
    have hrec : ∀ (b' : Board) (key m o x : Nat), empties h b' w < n → t.find (w * (k + 3 + 1)) key m o x = true →
        Towers w k h p b' m o x → ¬b'.Four w h p → ¬b'.Four w h p.other → Holds w h true p b' :=
      fun b' key m o x h1 h2 h3 h4 h5 => ih _ h1 b' key m o x rfl h2 h3 h4 h5
    refine Holds.step (fun _ => ?_) fun c hc => ?_
    · -- the opponent has a move
      obtain ⟨i, hi⟩ := ne_zero_iff.1 hmove
      obtain ⟨c, r, hr, rfl⟩ := exists_bit (k + 3) i
      rw [Nat.testBit_and, Bool.and_eq_true, hs.next c r hr] at hi
      obtain ⟨⟨hc, hr'⟩, hi⟩ := hi
      have h1 := testBit_moves hr hi
      refine ⟨c, hc, Nat.lt_of_not_le fun hfull => ?_⟩
      have := stand_full (k := k) (p := p) (by omega) hfull
      omega
    have hempty := empties_drop (p := p.other) hc
    have hp' : ¬(b.drop p.other c).Four w h p := by
      have := not_four_other (p := p.other) (d := c) (b := b) (w := w) (h := h)
      rw [Player.other_other] at this
      exact this hp
    have hb' := hs.fits.drop (p := p.other) hc
    have hcol := hcols c hc.1
    simp only [pick_iff, both_iff, some?_iff, some?_eq_false] at hcol
    -- `p` wins at once
    have atonce : ∀ (wins : Nat) (P : Nat → Nat → Prop), (∀ d r, r < k → P d r → d < w ∧ r = ((b.drop p.other c) d).length) →
        (∀ d r, r ≤ k + 3 → wins.testBit (bit (k + 3) d r) = true → r < k → P d r) →
        (winning (k + 3) (field (w * (k + 3 + 1)) x 0) &&& rows (k + 3) k w) &&& wins ≠ 0 →
        ∃ d, (b.drop p.other c).Legal w h d ∧ (((b.drop p.other c).drop p d).Four w h p ∨ Holds w h true p ((b.drop p.other c).drop p d)) := by
      intro wins P h1 h2 h3
      obtain ⟨i, hi⟩ := ne_zero_iff.1 h3
      obtain ⟨d, r, hr, rfl⟩ := exists_bit (k + 3) i
      rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true, testBit_rows (by omega) hr] at hi
      obtain ⟨⟨hw, hd, hrk⟩, hi⟩ := hi
      have hrd := (h1 d r hrk (h2 d r hr hi hrk)).2
      have hld : (b.drop p.other c).Legal w h d := ⟨hd, by omega⟩
      exact ⟨d, hld, .inl (win_low hb' (hs.mine_bits c) hld hrd hrk hw)⟩
    -- the free cells below row `k` in the other columns
    have others : ∀ d r, r < k → d ≠ c → r = stand k h p b d → r = ((b.drop p.other c) d).length := by
      intro d r hr hd e
      rw [length_drop_ne _ _ hd]
      by_cases hl : (b d).length < k
      · rwa [stand_low hl] at e
      · have := stand_ge (h := h) (p := p) (Nat.not_lt.1 hl)
        omega
    by_cases hl : (b c).length < k
    · -- a move below row `k`
      have hm := hs.low_ne_zero hc.1 hl
      obtain ⟨_, _, hbit⟩ := hs.low_bit hm
      simp only [hm, false_and, or_false, ne_eq, not_false_eq_true, true_and] at hcol
      obtain ⟨hquiet', hcol⟩ := hcol
      have hq' := hs.quiet hk hc (hs.opp_bits_low hl hbit) hp' hquiet'
      refine ⟨hq', .inr ?_⟩
      by_cases hlk : (b c).length + 1 = k
      · -- into row `k - 1`
        have hcell : (field (w * (k + 3 + 1)) x 2 &&& column (k + 3) k c) &&& cell (k + 3) (k - 1) c ≠ 0 := by
          rw [ne_zero_iff]
          refine ⟨bit (k + 3) c (b c).length, ?_⟩
          rw [Nat.testBit_and, (hbit _).2 rfl, testBit_cell.2 (by rw [show k - 1 = (b c).length by omega])]
          rfl
        simp only [hcell, false_and, or_false, not_false_eq_true, true_and] at hcol
        rcases hcol with ⟨hwin, _⟩ | ⟨_, hsettled⟩
        · refine atonce _ (fun d r => d < w ∧ r = ((b.drop p.other c) d).length) (fun d r _ h => h) (fun d r hr hi hrk => ?_) hwin
          have hx : ∀ x y : Bool, Bool.xor x y = true → (x = true ∧ y = false) ∨ (x = false ∧ y = true) := by decide
          rw [Nat.testBit_xor] at hi
          have hi := hx _ _ hi
          have h1 := hs.next d r hr
          have h2 := hbit (bit (k + 3) d r)
          rw [bit_inj hr (by omega)] at h2
          by_cases e : d = c
          · subst e
            rw [stand_low hl] at h1
            rcases hi with ⟨h3, h4⟩ | ⟨h3, h4⟩
            · exact absurd (h2.2 ⟨rfl, (h1.1 h3).2⟩) (by simp [h4])
            · exact absurd (h1.2 ⟨hc.1, (h2.1 h4).2⟩) (by simp [h3])
          · rcases hi with ⟨h3, _⟩ | ⟨_, h4⟩
            · exact ⟨(h1.1 h3).1, others d r hrk e (h1.1 h3).2⟩
            · exact absurd (h2.1 h4).1 e
        · have hleg : (b.drop p.other c).Legal w h c := ⟨hc.1, by rw [length_drop_same]; omega⟩
          refine ⟨c, hleg, ?_⟩
          by_cases h4 : ((b.drop p.other c).drop p c).Four w h p
          · exact .inl h4
          · have := empties_drop (p := p) hleg
            exact .inr (settledWin_sound hk hpar hkh hrec (by omega) (hs.opp_top hkh hpar hc.1 hlk hbit) h4 (not_four_other hq') hsettled)
      · -- lower
        have hcell : (field (w * (k + 3 + 1)) x 2 &&& column (k + 3) k c) &&& cell (k + 3) (k - 1) c = 0 := by
          apply Classical.byContradiction
          intro h0
          obtain ⟨i, hi⟩ := ne_zero_iff.1 h0
          rw [Nat.testBit_and, Bool.and_eq_true, hbit, testBit_cell] at hi
          have := ((bit_inj (h := k + 3) (by omega) (by omega)).1 (hi.1.symm.trans hi.2)).2
          omega
        simp only [hcell, not_true_eq_false, false_and, false_or, true_and] at hcol
        have ht' := hs.opp_drops hkh hc.1 (by omega) hbit
        rcases hcol with ⟨hwin, _⟩ | ⟨_, hreply⟩
        · refine atonce _ (fun d r => d < w ∧ r = ((b.drop p.other c) d).length) (fun d r _ h => h) (fun d r hr hi hrk => ?_) hwin
          have h1 := (ht'.next d r hr).1 hi
          refine ⟨h1.1, ?_⟩
          by_cases hl' : ((b.drop p.other c) d).length < k
          · rw [stand_low hl'] at h1; exact h1.2
          · have := stand_ge (h := h) (p := p) (Nat.not_lt.1 hl')
            omega
        · exact replyWin_sound hk hpar hkh hrec (by omega) ht' hq' hreply
    · -- a move above row `k`
      have hl : k ≤ (b c).length := by omega
      have hlt := hc.2
      have hq' := hs.quiet hk hc (hs.opp_bits_high hl) hp' hquiet
      refine ⟨hq', .inr ?_⟩
      by_cases hroom : (b c).length + 1 < h
      · -- `p` answers on top, and the position is the same
        have hleg : (b.drop p.other c).Legal w h c := ⟨hc.1, by rwa [length_drop_same]⟩
        refine ⟨c, hleg, ?_⟩
        by_cases h4 : ((b.drop p.other c).drop p c).Four w h p
        · exact .inl h4
        · have := empties_drop (p := p) hleg
          exact .inr (hrec _ _ _ _ _ (by omega) hf (hs.opp_above hk hc.1 hl hroom) h4 (not_four_other hq'))
      · -- the last cell of the column
        have hlow : field (w * (k + 3 + 1)) x 2 &&& column (k + 3) k c = 0 := by
          apply Classical.byContradiction
          intro h0
          have := (hs.low_bit h0).2.1
          omega
        have hm := hs.high_ne_zero hc.1 hl (by omega)
        obtain ⟨_, _, _, hbit⟩ := hs.high_bit hm
        simp only [hlow, not_true_eq_false, false_and, false_or, ne_eq, hm, not_false_eq_true, true_and, or_false] at hcol
        rcases hcol with ⟨hwin, _⟩ | ⟨_, hreply⟩
        · refine atonce _ (fun d r => d < w ∧ r = ((b.drop p.other c) d).length) (fun d r _ h => h) (fun d r hr hi hrk => ?_) hwin
          have h1 := (hs.next d r hr).1 hi
          refine ⟨h1.1, others d r hrk ?_ h1.2⟩
          rintro rfl
          have := stand_ge (h := h) (p := p) hl
          omega
        · exact replyWin_sound hk hpar hkh hrec (by omega) (hs.opp_last hkh hc.1 hl (by omega) hbit) hq' hreply

/-- The start of the game. -/
theorem towers_empty (hk : 1 ≤ k) : Towers w k h p .empty 0 0 (rows (k + 3) 1 w) where
  fits := fits_empty w h
  mine c r _ := by simp [Board.Has, Board.empty]
  opp c r _ := by simp [Board.Has, Board.empty]
  next c r hr := by
    have e : stand k h p .empty c = 0 := stand_low (b := .empty) (c := c) (by simp only [Board.empty, List.length_nil]; omega)
    rw [testBit_rows (by omega) hr, e]
    omega
  above c r _ hx := by simp [Board.Has, Board.empty] at hx
  top c h1 _ := by
    simp only [Board.empty, List.length_nil] at h1
    omega
  even c hx := by simp [Board.Has, Board.empty] at hx

end sound

/-- **For all heights:** the second player wins on a board with `K + 2 * j` rows, if a table says so for the lowest `k = K - 2` rows. -/
theorem secondWins_of_towers {w k K H : Nat} {t : Table} (hK : k + 2 = K) (hH : k + 3 = H) (hk : 1 ≤ k)
    (hf : t.secondTall w H = true) (ht : t.all (t.goodWin w k H) = true) (j : Nat) : SecondWins w (K + 2 * j) := by
  subst hH hK
  have hh := towers_holds (h := k + 2 + 2 * j) (p := .second) hk (by omega) (by omega) ht _ _ _ _ _ _ rfl hf
    (towers_empty hk) not_four_empty not_four_empty
  rw [secondWins_iff, ← empties_empty (k + 2 + 2 * j) w]
  exact hh

/-- **For all heights:** the first player wins on a board with `K + 2 * j` rows, if a table says so for the lowest `k = K - 2` rows. -/
theorem firstWins_of_towers {w k K H c : Nat} {t : Table} (hK : k + 2 = K) (hH : k + 3 = H) (hk : 1 ≤ k)
    (hf : t.firstTall w k H c = true) (ht : t.all (t.goodWin w k H) = true) (j : Nat) : FirstWins w (K + 2 * j) := by
  subst hH hK
  obtain ⟨hm, hf⟩ := both_iff.1 hf
  have hs := towers_empty (w := w) (h := k + 2 + 2 * j) (p := .first) hk
  obtain ⟨hc, hl, hbit⟩ := hs.low_bit (some?_iff.1 hm)
  have hleg : Board.empty.Legal w (k + 2 + 2 * j) c := ⟨hc, by simp only [Board.empty, List.length_nil]; omega⟩
  have hs' := hs.mine_drops hk (by omega) (by omega) hc hl hbit
  rw [Nat.zero_or] at hs'
  have h4 : ¬(Board.empty.drop .first c).Four w (k + 2 + 2 * j) .first := by
    rw [four_iff_line hs'.fits]
    rintro (⟨x, r, h4⟩ | ⟨s, x, r, h4⟩)
    · have h1 := (has_drop.1 (h4 1 (by omega))).resolve_left (by simp [Board.Has, Board.empty])
      have := h1.2.2
      simp [Board.empty] at this
    · have h0 := (has_drop.1 (h4 0 (by omega))).resolve_left (by simp [Board.Has, Board.empty])
      have h1 := (has_drop.1 (h4 1 (by omega))).resolve_left (by simp [Board.Has, Board.empty])
      omega
  have hh := towers_holds (h := k + 2 + 2 * j) (p := .first) hk (by omega) (by omega) ht _ _ _ _ _ _ rfl hf hs' h4
    (not_four_other not_four_empty)
  rw [firstWins_iff, ← empties_empty (k + 2 + 2 * j) w, ← empties_drop (p := .first) hleg, Forces, ite_eq_left rfl]
  exact ⟨c, hleg, .inr hh⟩

end Connect4
