import Connect4.Switch

/-!
# Six columns and an even number of rows

The second player never loses there, and doesn't need a table for it. The rules are from Victor Allis's thesis of 1988,
where they were found by a program:

- In the two outer columns on each side, answer on top.
- When the first disc falls into one of the two middle columns, answer in the other one.
- After that, answer on top in the middle columns too, until one of them is full. Then answer in the other one.

So in the outer columns the opponent only gets the rows `0`, `2`, `4` and so on. A diagonal line has cells of two outer
columns, and one of them is in another row. A line of four cells side by side has cells of both middle columns, and the
opponent never has both of them in such a row.
-/

namespace Connect4

/-- Both middle columns have one disc. -/
def middleStart : Board := fun _ => [.first]

/-- What holds before each move of the opponent. -/
structure SixColumns (h : Nat) (p : Player) (b : Board) : Prop where
  fits : Fits 6 h b
  outer : ∀ c, c < 6 → c ≠ 2 → c ≠ 3 → (b c).length % 2 = 0 ∧ ∀ r, b.Has p.other c r → r % 2 = 0
  middle : (b 2 = [] ∧ b 3 = []) ∨ ((b.Has p 2 0 ∨ b.Has p 3 0) ∧ State h p middleStart 2 3 b)

variable {h : Nat} {p : Player} {b : Board}

/-- What the opponent can have is no line. -/
theorem no_line_in_six (hb : Fits 6 h b)
    (ho : ∀ c, c < 6 → c ≠ 2 → c ≠ 3 → ∀ r, b.Has p.other c r → r % 2 = 0)
    (h0 : ¬(b.Has p.other 2 0 ∧ b.Has p.other 3 0))
    (hm : ∀ r, 0 < r → r % 2 = 0 → ¬(b.Has p.other 2 r ∧ b.Has p.other 3 r))
    (ha : ∀ c, c = 2 ∨ c = 3 → ∀ r, 0 < r → b.Has p.other c r → ¬b.Has p.other c (r + 1)) :
    ¬b.Four 6 h p.other := by
  rintro ⟨c, hc, r, hr, k | k | k | k⟩
  · -- side by side
    have k0 := k 0 (by omega)
    have k1 := k 1 (by omega)
    have k2 := k 2 (by omega)
    have k3 := k 3 (by omega)
    have h3 := (hb.has k3).1
    have : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    rcases this with rfl | rfl | rfl
    · have := ho 0 (by omega) (by omega) (by omega) r k0
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · exact h0 ⟨k2, k3⟩
      · exact hm r hr this ⟨k2, k3⟩
    · have := ho 1 (by omega) (by omega) (by omega) r k0
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · exact h0 ⟨k1, k2⟩
      · exact hm r hr this ⟨k1, k2⟩
    · have := ho 5 (by omega) (by omega) (by omega) r k3
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · exact h0 ⟨k0, k1⟩
      · exact hm r hr this ⟨k0, k1⟩
  · -- on top of each other
    have k1 := k 1 (by omega)
    have k2 := k 2 (by omega)
    by_cases hx : c = 2 ∨ c = 3
    · exact ha c hx (r + 1) (by omega) k1 k2
    · have := ho c hc (by omega) (by omega) _ k1
      have := ho c hc (by omega) (by omega) _ k2
      omega
  · -- diagonally, going up
    have k0 := k 0 (by omega)
    have k1 := k 1 (by omega)
    have k2 := k 2 (by omega)
    have k3 := k 3 (by omega)
    have h3 := (hb.has k3).1
    have : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    rcases this with rfl | rfl | rfl
    · have := ho 0 (by omega) (by omega) (by omega) _ k0
      have := ho 1 (by omega) (by omega) (by omega) _ k1
      omega
    · have := ho 1 (by omega) (by omega) (by omega) _ k0
      have := ho 4 (by omega) (by omega) (by omega) _ k3
      omega
    · have := ho 4 (by omega) (by omega) (by omega) _ k2
      have := ho 5 (by omega) (by omega) (by omega) _ k3
      omega
  · -- diagonally, going down
    have k0 := k 0 (by omega)
    have k1 := k 1 (by omega)
    have k2 := k 2 (by omega)
    have k3 := k 3 (by omega)
    have h3 := (hb.has k3).1
    have : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    rcases this with rfl | rfl | rfl
    · have := ho 0 (by omega) (by omega) (by omega) _ k0
      have := ho 1 (by omega) (by omega) (by omega) _ k1
      omega
    · have := ho 1 (by omega) (by omega) (by omega) _ k0
      have := ho 4 (by omega) (by omega) (by omega) _ k3
      omega
    · have := ho 4 (by omega) (by omega) (by omega) _ k2
      have := ho 5 (by omega) (by omega) (by omega) _ k3
      omega

/-- The rules for two columns say what the opponent can have in the middle. -/
theorem middle_of_rules (hb : Fits 6 h b) (he : h % 2 = 0) (h1 : Rules h p middleStart 2 3 b)
    (h2 : Rules h p middleStart 3 2 b) :
    (∀ r, 0 < r → r % 2 = 0 → ¬(b.Has p.other 2 r ∧ b.Has p.other 3 r)) ∧
    ∀ c, c = 2 ∨ c = 3 → ∀ r, 0 < r → b.Has p.other c r → ¬b.Has p.other c (r + 1) := by
  refine ⟨fun r h0 hr ⟨k1, k2⟩ => ?_, fun c hc r h0 k1 k2 => ?_⟩
  · have hlt := (hb.has k1).2
    have odd : ¬Odd h r := by unfold Odd; omega
    exact not_has_both (h1.full r r h0 hlt odd k1 h0 hlt odd) k2
  · have hlt := (hb.has k2).2
    rcases hc with rfl | rfl
    · exact h1.apart r h0 hlt k1 k2
    · exact h2.apart r h0 hlt k1 k2

/-- `p` never loses from here. -/
theorem SixColumns.holds (he : h % 2 = 0) : ∀ n b, empties h b 6 = n → SixColumns h p b → Holds 6 h false p b := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro b hn hs
  refine Holds.step (by simp) fun c hc => ?_
  have hb := hs.fits
  have hb' := hb.drop (p := p.other) hc
  -- an answer that restores what has to hold is enough
  have go : ∀ d, (b.drop p.other c).Legal 6 h d → SixColumns h p ((b.drop p.other c).drop p d) →
      ∃ d, (b.drop p.other c).Legal 6 h d ∧ (((b.drop p.other c).drop p d).Four 6 h p ∨
        Holds 6 h false p ((b.drop p.other c).drop p d)) := by
    intro d hd hs'
    have e₁ := empties_drop (p := p.other) hc
    have e₂ := empties_drop (p := p) hd
    exact ⟨d, hd, .inr (ih _ (by omega) _ rfl hs')⟩
  -- the opponent's discs in the outer columns
  have outer : ∀ x, x < 6 → x ≠ 2 → x ≠ 3 → ∀ r, (b.drop p.other c).Has p.other x r → r % 2 = 0 := by
    intro x h1 h2 h3 r hh
    rcases has_drop.1 hh with hh | ⟨_, rfl, hh⟩
    · exact (hs.outer x h1 h2 h3).2 r hh
    · have := (hs.outer x h1 h2 h3).1; omega
  -- and after the answer
  have outer' : ∀ d, (d = c ∨ (d = 2 ∨ d = 3) ∧ (c = 2 ∨ c = 3)) →
      ∀ x, x < 6 → x ≠ 2 → x ≠ 3 → (((b.drop p.other c).drop p d) x).length % 2 = 0 ∧
        ∀ r, ((b.drop p.other c).drop p d).Has p.other x r → r % 2 = 0 := by
    intro d hd x h1 h2 h3
    refine ⟨?_, fun r hh => ?_⟩
    · have := (hs.outer x h1 h2 h3).1
      rw [length_drop, length_drop, length_drop]
      by_cases e : x = c
      · have : x = d := by omega
        subst this; subst e
        simp; omega
      · have : x ≠ d := by omega
        simp [e, this]; omega
    · rcases has_drop.1 hh with hh | ⟨hh, _⟩
      · exact outer x h1 h2 h3 r hh
      · exact (p.other_ne hh).elim
  by_cases hx : c = 2 ∨ c = 3
  · -- a move in one of the middle columns
    rcases hs.middle with ⟨e2, e3⟩ | ⟨h0, hst⟩
    · -- the first one
      have h2 : 1 < h := by have := hc.2; have : (b c).length = 0 := by rcases hx with rfl | rfl <;> simp [e2, e3]
                            omega
      have only : ∀ x, x = 2 ∨ x = 3 → ∀ r, (b.drop p.other c).Has p.other x r → x = c ∧ r = 0 := by
        intro x hx r hh
        rcases has_drop.1 hh with hh | ⟨_, h1, hh⟩
        · rcases hx with rfl | rfl <;> simp [Board.Has, e2, e3] at hh
        · subst h1
          rcases hx with rfl | rfl <;> simp [e2, e3] at hh <;> exact ⟨rfl, hh⟩
      refine ⟨no_line_in_six hb' outer ?_ ?_ ?_, .inr ?_⟩
      · rintro ⟨k1, k2⟩
        have := (only 2 (.inl rfl) 0 k1).1; have := (only 3 (.inr rfl) 0 k2).1; omega
      · rintro r hr _ ⟨k1, _⟩
        have := (only 2 (.inl rfl) r k1).2; omega
      · intro x hx r hr k1
        have := (only x hx r k1).2; omega
      · -- the answer goes into the other one
        have wait : ∀ b' : Board, (b' 2).length = 1 → (b' 3).length = 1 → State h p middleStart 2 3 b' := by
          intro b' l2 l3
          refine .inl ⟨⟨fun r h1 h2 => ?_, ?_⟩, ⟨fun r h1 h2 => ?_, ?_⟩⟩
          · simp only [middleStart, List.length_cons, List.length_nil] at h1; omega
          · simp only [middleStart, List.length_cons, List.length_nil, Odd]; omega
          · simp only [middleStart, List.length_cons, List.length_nil] at h1; omega
          · simp only [middleStart, List.length_cons, List.length_nil, Odd]; omega
        rcases hx with rfl | rfl
        · have hd : (b.drop p.other 2).Legal 6 h 3 := ⟨by omega, by rw [length_drop_ne _ _ (by omega), e3]; simp; omega⟩
          refine go 3 hd ⟨hb'.drop hd, outer' 3 (by omega), .inr ⟨.inr ?_, wait _ ?_ ?_⟩⟩
          · exact has_drop.2 (.inr ⟨rfl, rfl, by rw [length_drop_ne _ _ (by omega), e3]; rfl⟩)
          · rw [length_drop_ne _ _ (by omega), length_drop_same, e2]; rfl
          · rw [length_drop_same, length_drop_ne _ _ (by omega), e3]; rfl
        · have hd : (b.drop p.other 3).Legal 6 h 2 := ⟨by omega, by rw [length_drop_ne _ _ (by omega), e2]; simp; omega⟩
          refine go 2 hd ⟨hb'.drop hd, outer' 2 (by omega), .inr ⟨.inl ?_, wait _ ?_ ?_⟩⟩
          · exact has_drop.2 (.inr ⟨rfl, rfl, by rw [length_drop_ne _ _ (by omega), e2]; rfl⟩)
          · rw [length_drop_same, length_drop_ne _ _ (by omega), e2]; rfl
          · rw [length_drop_ne _ _ (by omega), length_drop_same, e3]; rfl
    · -- later
      obtain ⟨⟨r1, r2⟩, d, hd, hl, hst'⟩ := State.move (w := 6) (by omega) hst (by omega) (by omega) hc hx
      obtain ⟨m1, m2⟩ := middle_of_rules hb' he r1 r2
      have keep : (b.drop p.other c).Has p 2 0 ∨ (b.drop p.other c).Has p 3 0 :=
        h0.imp (fun k => has_drop.2 (.inl k)) fun k => has_drop.2 (.inl k)
      refine ⟨no_line_in_six hb' outer ?_ m1 m2, .inr (go d hl ⟨hb'.drop hl, outer' d (.inr ⟨hd, hx⟩), .inr
        ⟨keep.imp (fun k => has_drop.2 (.inl k)) fun k => has_drop.2 (.inl k), hst'⟩⟩)⟩
      rintro ⟨k1, k2⟩
      exact keep.elim (fun k => not_has_both k k1) fun k => not_has_both k k2
  · -- a move in an outer column: the answer goes on top
    have hlen := (hs.outer c hc.1 (by omega) (by omega)).1
    have hd : (b.drop p.other c).Legal 6 h c := ⟨hc.1, by rw [length_drop_same]; have := hc.2; omega⟩
    have s2 : (b.drop p.other c) 2 = b 2 := Board.drop_ne _ _ (by omega)
    have s3 : (b.drop p.other c) 3 = b 3 := Board.drop_ne _ _ (by omega)
    have t2 : ((b.drop p.other c).drop p c) 2 = b 2 := by rw [Board.drop_ne _ _ (by omega), s2]
    have t3 : ((b.drop p.other c).drop p c) 3 = b 3 := by rw [Board.drop_ne _ _ (by omega), s3]
    refine ⟨?_, .inr (go c hd ⟨hb'.drop hd, outer' c (.inl rfl), ?_⟩)⟩
    · rcases hs.middle with ⟨e2, e3⟩ | ⟨h0, hst⟩
      · refine no_line_in_six hb' outer ?_ ?_ ?_
        · rintro ⟨k, _⟩; simp [Board.Has, s2, e2] at k
        · rintro r _ _ ⟨k, _⟩; simp [Board.Has, s2, e2] at k
        · rintro x (rfl | rfl) r _ k
          · simp [Board.Has, s2, e2] at k
          · simp [Board.Has, s3, e3] at k
      · have hst' := hst.congr (b' := b.drop p.other c) s2 s3
        obtain ⟨m1, m2⟩ := middle_of_rules hb' he hst'.rules.1 hst'.rules.2
        refine no_line_in_six hb' outer ?_ m1 m2
        rintro ⟨k1, k2⟩
        rcases h0 with k | k
        · exact not_has_both (has_drop.2 (.inl k)) k1
        · exact not_has_both (has_drop.2 (.inl k)) k2
    · rcases hs.middle with ⟨e2, e3⟩ | ⟨h0, hst⟩
      · exact .inl ⟨by rw [t2, e2], by rw [t3, e3]⟩
      · exact .inr ⟨h0.imp (fun k => has_drop.2 (.inl (has_drop.2 (.inl k)))) fun k =>
          has_drop.2 (.inl (has_drop.2 (.inl k))), hst.congr t2 t3⟩

/-- **With six columns and an even number of rows, the first player can't force a win,** however high the board is. -/
theorem not_firstWins_six_columns {h : Nat} (he : h % 2 = 0) : ¬FirstWins 6 h := by
  rw [firstWins_iff, ← empties_empty h 6]
  refine SixColumns.holds (p := .second) he _ _ rfl ⟨fits_empty 6 h, fun c _ _ _ => ⟨rfl, fun r hh => ?_⟩, .inl ⟨rfl, rfl⟩⟩
  simp [Board.Has, Board.empty] at hh

end Connect4
