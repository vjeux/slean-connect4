import Boards.FourFive
import Boards.Small

/-!
# Up to five columns

Nobody can force a win on a board with at most five columns, **whatever its height** (`draw_up_to_five_columns`).

With up to three columns, there's a strategy for all heights at once in `Connect4/Safe.lean`. With four and
five columns, a strategy covers the heights `k`, `k + 2`, `k + 4` and so on for some `k`: it says what to do
in the lowest `k` rows, and above them the answer goes on top. That leaves a few low boards.
-/

namespace Connect4

/-! ## Four columns -/

theorem no_first_win_4_even (j : Nat) : ¬FirstWins 4 (2 + 2 * j) := by connect4
theorem no_first_win_4_odd (j : Nat) : ¬FirstWins 4 (3 + 2 * j) := by connect4
theorem no_second_win_4_even (j : Nat) : ¬SecondWins 4 (4 + 2 * j) := by connect4
theorem no_second_win_4_odd (j : Nat) : ¬SecondWins 4 (3 + 2 * j) := by connect4

/-- **Boards with four columns: a draw at every height.** -/
theorem draw_four_columns : ∀ h, Draw 4 h
  | 0 => draw_no_rows 4
  | 1 => board_4x1
  | 2 => board_4x2
  | h + 3 => draw_iff.2 <| by
    rcases Nat.mod_two_eq_zero_or_one h with e | e
    · rw [show h + 3 = 3 + 2 * (h / 2) by omega]
      exact ⟨no_first_win_4_odd _, no_second_win_4_odd _⟩
    · refine ⟨?_, ?_⟩
      · rw [show h + 3 = 2 + 2 * ((h + 1) / 2) by omega]
        exact no_first_win_4_even _
      · rw [show h + 3 = 4 + 2 * (h / 2) by omega]
        exact no_second_win_4_even _

/-! ## Five columns -/

theorem no_first_win_5_even (j : Nat) : ¬FirstWins 5 (4 + 2 * j) := by connect4
theorem no_first_win_5_odd (j : Nat) : ¬FirstWins 5 (9 + 2 * j) := by
  connect4 "../strategies/5x9up-second-draws.txt"
theorem no_second_win_5_odd (j : Nat) : ¬SecondWins 5 (5 + 2 * j) := by connect4
theorem no_second_win_5_even (j : Nat) : ¬SecondWins 5 (8 + 2 * j) := by
  connect4 "../strategies/5x8up-first-draws.txt"

/-- **Boards with five columns: a draw at every height.** -/
theorem draw_five_columns : ∀ h, Draw 5 h
  | 0 => draw_no_rows 5
  | 1 => board_5x1
  | 2 => board_5x2
  | 3 => board_5x3
  | 4 => board_5x4
  | 5 => board_5x5
  | 6 => board_5x6
  | 7 => board_5x7
  | h + 8 => draw_iff.2 <| by
    rcases Nat.mod_two_eq_zero_or_one h with e | e
    · refine ⟨?_, ?_⟩
      · rw [show h + 8 = 4 + 2 * (h / 2 + 2) by omega]
        exact no_first_win_5_even _
      · rw [show h + 8 = 8 + 2 * (h / 2) by omega]
        exact no_second_win_5_even _
    · refine ⟨?_, ?_⟩
      · rw [show h + 8 = 9 + 2 * (h / 2) by omega]
        exact no_first_win_5_odd _
      · rw [show h + 8 = 5 + 2 * (h / 2 + 2) by omega]
        exact no_second_win_5_odd _

/-- **On a board with at most five columns nobody can force a win, whatever its height.** -/
theorem draw_up_to_five_columns {w h : Nat} (hw : w ≤ 5) : Draw w h := by
  match w, hw with
  | 0, _ | 1, _ | 2, _ | 3, _ => exact draw_up_to_three_columns (by omega)
  | 4, _ => exact draw_four_columns h
  | 5, _ => exact draw_five_columns h

end Connect4
