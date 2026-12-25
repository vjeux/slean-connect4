import Connect4.Safe

/-!
# One row

With a single row nothing ever lies on top of anything, and an extra disc does no harm. So both players can
make sure not to lose, whatever the width: the columns `0` and `1` are partners, `2` and `3`, and so on, and
whenever the opponent takes one cell of a pair, take the other one. Four neighbours always have a pair among
them.
-/

namespace Connect4

/-- The partner of a column. -/
def beside (c : Nat) : Nat := if c % 2 = 1 then c - 1 else c + 1

theorem beside_beside (c : Nat) : beside (beside c) = c := by
  unfold beside
  repeat' split
  all_goals omega

theorem beside_ne (c : Nat) : beside c ≠ c := by
  unfold beside
  split <;> omega

/-- Where the opponent has one cell of a pair, `p` has the other one. -/
structure Shared (w : Nat) (p : Player) (b : Board) : Prop where
  fits : Fits w 1 b
  other : ∀ c, beside c < w → b.Has p.other c 0 → b.Has p (beside c) 0

theorem Shared.quiet {w : Nat} {p : Player} {b : Board} {c : Nat} (hs : Shared w p b) (hc : b.Legal w 1 c) :
    ¬(b.drop p.other c).Four w 1 p.other := by
  have hb := hs.fits.drop (p := p.other) hc
  have he : b c = [] := List.length_eq_zero_iff.1 (by have := hc.2; omega)
  have key : ∀ x, beside x < w → (b.drop p.other c).Has p.other x 0 →
      ¬(b.drop p.other c).Has p.other (beside x) 0 := by
    intro x hx h1 h2
    rcases has_drop.1 h1 with h1 | ⟨_, rfl, _⟩
    · have hp := hs.other x hx h1
      rcases has_drop.1 h2 with h2 | ⟨_, e, _⟩
      · exact not_has_both hp h2
      · rw [← e] at he
        simp [Board.Has, he] at hp
    · rcases has_drop.1 h2 with h2 | ⟨_, e, _⟩
      · have hp := hs.other _ (by rw [beside_beside]; exact hc.1) h2
        rw [beside_beside] at hp
        simp [Board.Has, he] at hp
      · exact beside_ne _ e
  rw [four_iff_line hb]
  rintro (⟨x, r, h4⟩ | ⟨s, x, r, h4⟩)
  · have := (hb.has (h4 1 (by omega))).2
    omega
  · have h0 := hb.has (h4 0 (by omega))
    have h1 := h4 1 (by omega)
    have h2 := h4 2 (by omega)
    have h3 := hb.has (h4 3 (by omega))
    have h1' := hb.has h1
    have h2' := hb.has h2
    cases s with
    | up => simp only [Slope.row] at h3 h2'; omega
    | down => simp only [Slope.row] at h0 h1'; omega
    | flat =>
      simp only [Slope.row] at *
      have hr : r = 0 := by omega
      subst hr
      rcases Nat.mod_two_eq_zero_or_one x with e | e
      · refine key x (by unfold beside; rw [ite_eq_right (by omega)]; omega) (h4 0 (by omega)) ?_
        rw [beside, ite_eq_right (by omega)]
        exact h1
      · refine key (x + 1) (by unfold beside; rw [ite_eq_right (by omega)]; omega) h1 ?_
        rw [beside, ite_eq_right (by omega)]
        exact h2

/-- `p` may take any cell. -/
theorem Shared.mine_moves {w : Nat} {p : Player} {b : Board} {d : Nat} (hs : Shared w p b)
    (hd : b.Legal w 1 d) : Shared w p (b.drop p d) where
  fits := hs.fits.drop hd
  other x hx hh := has_drop.2 (.inl (hs.other x hx
    ((has_drop.1 hh).resolve_right fun h => p.other_ne h.1)))

/-- With shared pairs, the opponent can't force a win. -/
theorem shared_holds {w : Nat} {p : Player} : ∀ (n : Nat) (b : Board), empties 1 b w = n →
    Shared w p b → Holds w 1 false p b := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro b hn hs
    refine Holds.step (by simp) fun c hc => ⟨hs.quiet hc, ?_⟩
    have he : b c = [] := List.length_eq_zero_iff.1 (by have := hc.2; omega)
    have hb := hs.fits.drop (p := p.other) hc
    -- if `d` is a good answer, the rest is by induction
    have go : ∀ d, (b.drop p.other c).Legal w 1 d → Shared w p ((b.drop p.other c).drop p d) →
        ∃ d, (b.drop p.other c).Legal w 1 d ∧ (((b.drop p.other c).drop p d).Four w 1 p ∨
          Holds w 1 false p ((b.drop p.other c).drop p d)) := by
      intro d hd hs'
      refine ⟨d, hd, .inr (ih _ ?_ _ rfl hs')⟩
      have := empties_drop (p := p.other) hc
      have := empties_drop (p := p) hd
      omega
    by_cases hbc : beside c < w ∧ b (beside c) = []
    · -- the partner is free
      have hd : (b.drop p.other c).Legal w 1 (beside c) :=
        ⟨hbc.1, by rw [length_drop_ne _ _ (beside_ne c), hbc.2]; simp⟩
      refine .inr (go _ hd ⟨hb.drop hd, fun x hx hh => ?_⟩)
      rcases has_theirs.1 hh with hh | ⟨rfl, _⟩
      · exact has_mine.2 (.inl (hs.other x hx hh))
      · exact has_mine.2 (.inr ⟨rfl, by rw [length_drop_ne _ _ (beside_ne x), hbc.2]; rfl⟩)
    · -- there's no partner, or `p` has it already: any answer will do
      have hs' : Shared w p (b.drop p.other c) := by
        refine ⟨hb, fun x hx hh => ?_⟩
        rcases has_drop.1 hh with hh | ⟨_, rfl, _⟩
        · exact has_drop.2 (.inl (hs.other x hx hh))
        · have hne : b (beside x) ≠ [] := fun k => hbc ⟨hx, k⟩
          obtain ⟨q, l, hl⟩ := List.exists_cons_of_ne_nil hne
          have hq : b.Has q (beside x) 0 := by simp [Board.Has, hl]
          rcases Player.eq_or_eq_other p q with rfl | rfl
          · exact has_drop.2 (.inl hq)
          · have := hs.other _ (by rw [beside_beside]; exact hc.1) hq
            rw [beside_beside] at this
            simp [Board.Has, he] at this
      by_cases hfull : ∃ d, (b.drop p.other c).Legal w 1 d
      · obtain ⟨d, hd⟩ := hfull
        exact .inr (go d hd (hs'.mine_moves hd))
      · exact .inl ⟨rfl, fun d hd => hfull ⟨d, hd⟩⟩

/-- **With one row, nobody can force a win,** however wide the board is. -/
theorem draw_one_row (w : Nat) : Draw w 1 := by
  have start : ∀ p, Shared w p .empty := fun p =>
    ⟨fits_empty w 1, fun c _ hh => by simp [Board.Has, Board.empty] at hh⟩
  rw [draw_iff, firstWins_iff, secondWins_iff, ← empties_empty 1 w]
  refine ⟨shared_holds (p := .second) _ _ rfl (start _), ?_⟩
  cases w with
  | zero => exact fun h => h
  | succ w =>
    have hl : Board.empty.Legal (w + 1) 1 0 := ⟨by omega, by simp [Board.empty]⟩
    have he := empties_drop (p := .first) hl
    rw [← he, Forces, ite_eq_right (by simp)]
    exact fun H => shared_holds (p := .first) _ _ rfl ((start _).mine_moves hl) (H 0 hl).2

end Connect4
