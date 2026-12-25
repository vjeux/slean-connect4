import Connect4.Wide

/-!
# Low boards: one player never loses

With at most three rows, answering in the neighbouring column is safe on every board, as long as there's
always an answer left. That's so for the second player if the number of cells is even. If it's odd, it's so for
the first player: they start in the last column, and what's left of it is answered on top.

So with two rows the first player can't force a win, however wide the board is. With three rows, only the second
player can possibly win if the number of columns is even, and only the first player if it's odd.
-/

namespace Connect4

/-- If there's neither a window nor a spare column, the partners are the neighbours. -/
theorem partner_all {w c : Nat} (hc : c < w) : partner w 0 w c = mate w c := by
  have hm := mate_lt hc
  rw [partner, outsiders, ite_eq_right (by omega), rank, ite_eq_left hc, place, Nat.sub_zero, Nat.sub_zero,
    Nat.zero_add, ite_eq_left hm]

/-- Only the last column can be without a partner. -/
theorem partner_self {w c : Nat} (hc : c < w) (h : partner w 0 w c = c) : c + 1 = w ∧ w % 2 = 1 := by
  rw [partner_all hc] at h
  rcases Nat.mod_two_eq_zero_or_one c with e | e
  · by_cases h' : c + 1 < w
    · rw [mate_even e h'] at h; omega
    · omega
  · rw [mate_odd e] at h; omega

/-- The small board for an empty window: there's no room left. -/
def nothing (h : Nat) (p : Player) : Board := fun c =>
  if c = 0 then List.replicate h p.other else if c < 3 then List.replicate h p else []

/-- If the opponent has no disc yet, and partners are equally high, `p` won't lose. -/
theorem low_holds {w h : Nat} {p : Player} {b : Board} (h3 : h ≤ 3) (hw : 2 ≤ w) (hb : Fits w h b)
    (hno : ∀ c r, ¬b.Has p.other c r)
    (hlevel : ∀ c, c < w → (b (partner w 0 w c)).length = (b c).length)
    (heven : ∀ c, c < w → partner w 0 w c = c → (h - (b c).length) % 2 = 0) : Holds w h false p b := by
  have hlen : ∀ c, c < 3 → (nothing h p c).length = h := by
    intro c hc
    unfold nothing
    rw [ite_eq_left hc]
    split <;> simp
  have hsmall : Fits (0 + 3) h (nothing h p) := by
    refine ⟨fun c hc => ?_, fun c => ?_⟩
    · unfold nothing
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · rcases Nat.lt_or_ge c 3 with hc | hc
      · exact Nat.le_of_eq (hlen c hc)
      · unfold nothing
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        exact Nat.zero_le _
  have hzero : empties h (nothing h p) (0 + 3) = 0 := by
    simp [empties, hlen 0 (by omega), hlen 1 (by omega), hlen 2 (by omega)]
  refine around_holds (m := 0) (x := w) h3 (pairs_partner (by omega) (by omega)) _ (nothing h p) b rfl
    { fits := hb, small := hsmall, inside := fun c hc => absurd hc (Nat.not_lt_zero c),
      edge := fun r hr => ?_, wall := fun r hr => ?_,
      apart := fun c r _ _ _ _ hh => absurd hh (hno c r),
      level := fun c _ hc _ => hlevel c hc, even := fun c _ hc _ hs => heven c hc hs,
      spare := fun hc => absurd hc (Nat.lt_irrefl w), used := fun _ => hlen 2 (by omega) }
    (fun _ => by rw [hzero]) ?_ ?_
  · simp [Board.Has, nothing, hr]
  · simp [Board.Has, nothing, hr]
  · rw [four_flat h3 hsmall]
    rintro ⟨c, r, h4⟩
    have := (hsmall.has (h4 3 (by omega))).1
    omega
  · rw [Holds, ite_eq_right (by simp), hzero]
    exact fun k => k

/-- **With at most three rows and an even number of cells, the first player can't force a win.** -/
theorem not_firstWins_low {w h : Nat} (h3 : h ≤ 3) (he : w * h % 2 = 0) : ¬FirstWins w h := by
  rcases Nat.lt_or_ge w 4 with hw | hw
  · exact (draw_iff.1 (draw_up_to_three_columns (by omega))).1
  · rw [firstWins_iff, ← empties_empty h w]
    refine low_holds (p := .second) h3 (by omega) (fits_empty w h) (fun c r => ?_) (fun c _ => rfl)
      fun c hc hs => ?_
    · simp [Board.Has, Board.empty]
    · have hodd := (partner_self hc hs).2
      rw [Nat.mul_mod, hodd, Nat.one_mul, Nat.mod_mod] at he
      simpa [Board.empty] using he

/-- **With at most three rows and an odd number of cells, the second player can't force a win.** -/
theorem not_secondWins_low {w h : Nat} (h3 : h ≤ 3) (ho : w * h % 2 = 1) : ¬SecondWins w h := by
  rcases Nat.lt_or_ge w 4 with hw | hw
  · exact (draw_iff.1 (draw_up_to_three_columns (by omega))).2
  · have hw2 : w % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one w with e | e
      · rw [Nat.mul_mod, e] at ho; simp at ho
      · exact e
    have hh2 : h % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one h with e | e
      · rw [Nat.mul_mod, e] at ho; simp at ho
      · exact e
    have hl : Board.empty.Legal w h (w - 1) := ⟨by omega, by simp only [Board.empty, List.length_nil]; omega⟩
    have hself : partner w 0 w (w - 1) = w - 1 := by
      rw [partner_all (by omega), mate_last (by omega) (by omega)]
    have hp := pairs_partner (w := w) (m := 0) (x := w) (by omega) (by omega)
    rw [secondWins_iff, ← empties_empty h w, ← empties_drop (p := .first) hl, Forces, ite_eq_right (by simp)]
    refine fun H => low_holds (p := .first) h3 (by omega) ((fits_empty w h).drop hl) (fun c r => ?_)
      (fun c hc => ?_) (fun c hc hs => ?_) (H _ hl).2
    · intro hh
      rcases has_drop.1 hh with hh | ⟨hh, _⟩
      · simp [Board.Has, Board.empty] at hh
      · simp [Player.other] at hh
    · have e : partner w 0 w c = w - 1 ↔ c = w - 1 := by
        constructor
        · intro e
          have := (hp.partner c (by omega) hc (by omega)).2.2.2
          rw [e, hself] at this
          exact this.symm
        · rintro rfl
          exact hself
      simp only [length_drop, e]
      rfl
    · obtain ⟨h1, _⟩ := partner_self hc hs
      rw [length_drop, ite_eq_left (by omega)]
      simp only [Board.empty, List.length_nil]
      omega

/-- **With two rows, the first player can't force a win,** however wide the board is. -/
theorem not_firstWins_two_rows (w : Nat) : ¬FirstWins w 2 :=
  not_firstWins_low (by omega) (Nat.mul_mod_left w 2)

end Connect4
