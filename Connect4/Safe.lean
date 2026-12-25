import Connect4.Soundness

/-!
# Answer on top

The simplest way not to lose is to drop your disc on top of the opponent's, every time. Then each new disc
of theirs lands on one of yours, except for the first one in a column where they have the top disc, or that
is empty. A line of theirs in which every disc is on one of yours lies right on top of a line of yours, so
you'd have won before. That leaves the lines through the few cells that aren't on one of your discs. If you
have a disc in each of them, you can't lose any more (`safe_holds`), whatever the height of the board.
-/

namespace Connect4

/-! ## Lines -/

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

/-! ## Loose cells -/

/-- A cell where a disc of `q` is, or would land next, that isn't on top of a disc of the other player. -/
def Loose (w h : Nat) (b : Board) (q : Player) (c r : Nat) : Prop :=
  (b.Has q c r ∨ b.Legal w h c ∧ r = (b c).length) ∧ ∀ s, r = s + 1 → ¬b.Has q.other c s

/-- `p` can't lose any more: the opponent doesn't have three discs on top of each other with room for a
fourth, and `p` has a disc in every other line that goes through a loose cell. -/
structure Safe (w h : Nat) (p : Player) (b : Board) : Prop where
  fits : Fits w h b
  calm : ∀ c r, b.Legal w h c → (b c).length = r + 3 → ¬∀ i, i < 3 → b.Has p.other c (r + i)
  blocked : ∀ (s : Slope) (c r : Nat), (∀ i, i < 4 → c + i < w ∧ s.row r i < h) →
    (∃ i, i < 4 ∧ Loose w h b p.other (c + i) (s.row r i)) → ∃ i, i < 4 ∧ b.Has p (c + i) (s.row r i)

theorem not_has_both {b : Board} {p : Player} {c r : Nat} (h₁ : b.Has p c r) : ¬b.Has p.other c r := by
  intro h₂
  have := h₁.symm.trans h₂
  simp [p.ne_other] at this

/-- In a safe position, no move of the opponent wins. -/
theorem Safe.quiet {w h : Nat} {p : Player} {b : Board} {c : Nat} (hs : Safe w h p b)
    (hp : ¬b.Four w h p) (hq : ¬b.Four w h p.other) (hc : b.Legal w h c) :
    ¬(b.drop p.other c).Four w h p.other := by
  have hb := hs.fits
  have hb' := hb.drop (p := p.other) hc
  rw [four_iff_line hb']
  rintro (⟨x, r, h4⟩ | ⟨s, x, r, h4⟩)
  · -- on top of each other
    rcases has_drop.1 (h4 3 (by omega)) with h3 | ⟨_, rfl, h3⟩
    · refine hq ((four_iff_line hb).2 (.inl ⟨x, r, fun i hi => ?_⟩))
      rcases has_drop.1 (h4 i hi) with h | ⟨_, rfl, h⟩
      · exact h
      · have := h3.lt
        omega
    · refine hs.calm x r hc h3.symm fun i hi => ?_
      exact (has_drop.1 (h4 i (by omega))).resolve_right (by omega)
  · by_cases hl : ∃ i, i < 4 ∧ Loose w h b p.other (x + i) (s.row r i)
    · obtain ⟨i, hi, hh⟩ := hs.blocked s x r (fun i hi => hb'.has (h4 i hi)) hl
      exact not_has_both (has_drop.2 (.inl hh)) (h4 i hi)
    · -- every disc is on a disc of `p`
      obtain ⟨r', h'⟩ := line_below (b := b) (p := p) (s := s) (c := x) (r := r) fun i hi => by
        apply Classical.byContradiction
        intro hno
        refine hl ⟨i, hi, ?_, fun t ht hpt => hno ⟨t, ht, by rwa [Player.other_other] at hpt⟩⟩
        exact (has_drop.1 (h4 i hi)).imp id fun ⟨_, e, h⟩ => ⟨e ▸ hc, by rw [e]; exact h⟩
      exact hp ((four_iff_line hb).2 (.inr ⟨s, x, r', h'⟩))

/-- `p` may drop a disc anywhere, and the position stays safe. -/
theorem Safe.mine_moves {w h : Nat} {p : Player} {b : Board} {d : Nat} (hs : Safe w h p b)
    (hd : b.Legal w h d) : Safe w h p (b.drop p d) where
  fits := hs.fits.drop hd
  calm c r hc hr h4 := by
    have h3 : ∀ i, i < 3 → b.Has p.other c (r + i) := fun i hi =>
      (has_drop.1 (h4 i hi)).resolve_right fun h => p.other_ne h.1
    by_cases e : c = d
    · subst e
      rw [length_drop_same] at hr
      have := (h3 2 (by omega)).lt
      omega
    · rw [Board.Legal, length_drop_ne _ _ e] at hc
      rw [length_drop_ne _ _ e] at hr
      exact hs.calm c r hc hr h3
  blocked s x r hin := by
    rintro ⟨i, hi, hl, hno⟩
    suffices hl : b.Has p.other (x + i) (s.row r i) ∨
        b.Legal w h (x + i) ∧ s.row r i = (b (x + i)).length by
      obtain ⟨j, hj, hh⟩ := hs.blocked s x r hin ⟨i, hi, hl,
        fun t ht hpt => hno t ht (has_drop.2 (.inl hpt))⟩
      exact ⟨j, hj, has_drop.2 (.inl hh)⟩
    · rcases hl with h | ⟨h, e⟩
      · exact .inl ((has_drop.1 h).resolve_right fun h => p.other_ne h.1)
      · by_cases e' : x + i = d
        · -- on the new disc
          rw [e', length_drop_same] at e
          exact absurd (has_drop.2 (.inr ⟨p.other_other, e', rfl⟩)) (hno _ e)
        · rw [Board.Legal, length_drop_ne _ _ e'] at h
          rw [length_drop_ne _ _ e'] at e
          exact .inr ⟨h, e⟩

/-- The opponent drops a disc into column `c`. If `p` answers on top, or if the column is full now and
`p` drops a disc anywhere, the position is safe again. -/
theorem Safe.round {w h : Nat} {p : Player} {b : Board} {c d : Nat} (hs : Safe w h p b)
    (hc : b.Legal w h c) (hd : (b.drop p.other c).Legal w h d) (hcd : d = c ∨ (b c).length + 1 = h) :
    Safe w h p ((b.drop p.other c).drop p d) where
  fits := (hs.fits.drop hc).drop hd
  calm x r hx hr h4 := by
    have h3 : ∀ i, i < 3 → (b.drop p.other c).Has p.other x (r + i) := fun i hi =>
      (has_drop.1 (h4 i hi)).resolve_right fun h => p.other_ne h.1
    by_cases e : x = d
    · subst e
      rw [length_drop_same] at hr
      have := (h3 2 (by omega)).lt
      omega
    · rw [Board.Legal, length_drop_ne _ _ e] at hx
      rw [length_drop_ne _ _ e] at hr
      by_cases e' : x = c
      · subst e'
        rw [length_drop_same] at hx
        omega
      · rw [length_drop_ne _ _ e'] at hx hr
        exact hs.calm x r hx hr fun i hi => (has_drop.1 (h3 i hi)).resolve_right fun h => e' h.2.1
  blocked s x r hin := by
    rintro ⟨i, hi, hl, hno⟩
    suffices hl : b.Has p.other (x + i) (s.row r i) ∨
        b.Legal w h (x + i) ∧ s.row r i = (b (x + i)).length by
      obtain ⟨j, hj, hh⟩ := hs.blocked s x r hin ⟨i, hi, hl, fun t ht hpt => hno t ht (by
        rw [Player.other_other] at hpt ⊢
        exact has_mine.2 (.inl hpt))⟩
      exact ⟨j, hj, has_mine.2 (.inl hh)⟩
    · rcases hl with h | ⟨h, e⟩
      · exact (has_theirs.1 h).imp id fun ⟨e, h⟩ => ⟨e ▸ hc, by rw [e]; exact h⟩
      · by_cases e' : x + i = d
        · -- on the new disc
          rw [e', length_drop_same] at e
          exact absurd (has_drop.2 (.inr ⟨p.other_other, e', rfl⟩)) (hno _ e)
        · rw [Board.Legal, length_drop_ne _ _ e'] at h
          rw [length_drop_ne _ _ e'] at e
          by_cases e'' : x + i = c
          · rw [e'', length_drop_same] at h
            omega
          · rw [length_drop_ne _ _ e''] at h e
            exact .inr ⟨h, e⟩

/-- A move of `p` completes no line of the opponent. -/
theorem not_four_other {w h : Nat} {p : Player} {b : Board} {d : Nat} (hq : ¬b.Four w h p.other) :
    ¬(b.drop p d).Four w h p.other := by
  have key : ∀ c r, (b.drop p d).Has p.other c r → b.Has p.other c r :=
    fun c r h => (has_drop.1 h).resolve_right fun h => p.other_ne h.1
  rintro ⟨c, hc, r, hr, h4⟩
  exact hq ⟨c, hc, r, hr, h4.imp (fun h i hi => key _ _ (h i hi)) (Or.imp (fun h i hi => key _ _ (h i hi))
    (Or.imp (fun h i hi => key _ _ (h i hi)) (fun h i hi => key _ _ (h i hi))))⟩

/-- In a safe position the opponent can't force a win. -/
theorem safe_holds {w h : Nat} {p : Player} : ∀ (n : Nat) (b : Board), empties h b w = n →
    Safe w h p b → ¬b.Four w h p → ¬b.Four w h p.other → Holds w h false p b := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro b hn hs hp hq
    refine Holds.step (by simp) fun c hc => ?_
    have hq' := hs.quiet hp hq hc
    refine ⟨hq', ?_⟩
    have next : ∀ d, (b.drop p.other c).Legal w h d → (d = c ∨ (b c).length + 1 = h) →
        ∃ d, (b.drop p.other c).Legal w h d ∧ (((b.drop p.other c).drop p d).Four w h p ∨
          Holds w h false p ((b.drop p.other c).drop p d)) := by
      intro d hd hcd
      refine ⟨d, hd, ?_⟩
      by_cases k4 : ((b.drop p.other c).drop p d).Four w h p
      · exact .inl k4
      · refine .inr (ih _ ?_ _ rfl (hs.round hc hd hcd) k4 (not_four_other hq'))
        have := empties_drop (p := p.other) hc
        have := empties_drop (p := p) hd
        omega
    by_cases hroom : (b c).length + 1 < h
    · exact .inr (next c ⟨hc.1, by rwa [length_drop_same]⟩ (.inl rfl))
    · by_cases hno : ∃ d, (b.drop p.other c).Legal w h d
      · obtain ⟨d, hd⟩ := hno
        exact .inr (next d hd (.inr (by have := hc.2; omega)))
      · exact .inl ⟨rfl, fun d hd => hno ⟨d, hd⟩⟩

/-! ## Up to three columns -/

/-- On a board with at most three columns, the start of the game is safe for both players. -/
theorem safe_narrow {w h : Nat} (hw : w ≤ 3) (p : Player) : Safe w h p .empty where
  fits := fits_empty w h
  calm c r _ hr := by simp [Board.empty] at hr
  blocked s c r hin := by
    have := (hin 3 (by omega)).1
    omega

/-- **On boards with at most three columns nobody can force a win**, whatever their height. -/
theorem draw_up_to_three_columns {w h : Nat} (hw : w ≤ 3) : Draw w h := by
  rw [draw_iff, firstWins_iff, secondWins_iff, ← empties_empty h w]
  constructor
  · exact safe_holds (p := .second) _ _ rfl (safe_narrow hw _) not_four_empty not_four_empty
  · cases hn : empties h .empty w with
    | zero => exact fun h => h
    | succ n =>
      rw [Forces, ite_eq_right (by simp)]
      intro H
      -- the first player starts anywhere
      have hroom : ∃ c, Board.empty.Legal w h c := by
        apply Classical.byContradiction
        intro hno
        have := empties_eq_zero (w := w) (h := h) (b := .empty) fun c hc => hno ⟨c, hc⟩
        omega
      obtain ⟨c, hc⟩ := hroom
      have hs := (safe_narrow (h := h) hw .first).mine_moves hc
      have he := empties_drop (p := .first) hc
      have h4 : ¬(Board.empty.drop .first c).Four w h .first := by
        rw [four_iff_line hs.fits]
        rintro (⟨x, r, h4⟩ | ⟨s, x, r, h4⟩)
        · have := (has_drop.1 (h4 1 (by omega))).resolve_left (by simp [Board.Has, Board.empty])
          have := this.2.2
          simp [Board.empty] at this
        · have := (hs.fits.has (h4 3 (by omega))).1
          omega
      have := safe_holds _ _ rfl hs h4 (not_four_other not_four_empty)
      rw [Holds, ite_eq_right (by simp), show empties h (Board.empty.drop .first c) w = n by omega] at this
      exact this (H c hc).2

/-- No rows, no lines. -/
theorem draw_no_rows (w : Nat) : Draw w 0 := by
  rw [draw_iff, firstWins_iff, secondWins_iff]
  exact ⟨fun h => h, fun h => h⟩

end Connect4
