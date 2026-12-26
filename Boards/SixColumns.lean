import Boards.Small
import Boards.B6x5
import Boards.B6x6
import Boards.B6x7
import Boards.B6x8
import Boards.B6x9
import Boards.B6x11
import Connect4.OneRow

/-!
# Six columns

Who wins on a board with six columns, **whatever its height** (`six_columns`): the second player if the number of rows is even, and the first
player if it's odd. Only boards with 1, 2, 3 and 5 rows are a draw.

One strategy covers 10, 12, 14 rows and so on, and another one 13, 15, 17 and so on. They say what to do in the lowest eight or eleven rows,
and above them the answer goes on top. The checker for that is `Connect4/TallWins.lean`. The lower boards have a strategy each.

[wugang6812](https://github.com/wugang6812/six-column-connect-four) proved this first. The strategies here come from a different search, and
the rules that they use above the lowest rows are different, too.
-/

namespace Connect4

theorem second_wins_6_even (j : Nat) : SecondWins 6 (10 + 2 * j) := by connect4 "../strategies/6x8up-second-wins.txt"
theorem first_wins_6_odd (j : Nat) : FirstWins 6 (13 + 2 * j) := by connect4 "../strategies/6x11up-first-wins.txt"

/-- **Six columns and an even number of rows, at least four: the second player wins.** -/
theorem secondWins_six_columns {h : Nat} (h4 : 4 ≤ h) (he : h % 2 = 0) : SecondWins 6 h := by
  match h, h4, he with
  | 4, _, _ => exact board_6x4
  | 6, _, _ => exact board_6x6
  | 8, _, _ => exact board_6x8
  | h + 10, _, he =>
    rw [show h + 10 = 10 + 2 * (h / 2) by omega]
    exact second_wins_6_even _

/-- **Six columns and an odd number of rows, at least seven: the first player wins.** -/
theorem firstWins_six_columns {h : Nat} (h7 : 7 ≤ h) (ho : h % 2 = 1) : FirstWins 6 h := by
  match h, h7, ho with
  | 7, _, _ => exact board_6x7
  | 9, _, _ => exact board_6x9
  | 11, _, _ => exact board_6x11
  | h + 13, _, ho =>
    rw [show h + 13 = 13 + 2 * (h / 2) by omega]
    exact first_wins_6_odd _

/-- **All boards with six columns.** -/
theorem six_columns (h : Nat) :
    ((h ≤ 3 ∨ h = 5) ∧ Draw 6 h) ∨ (4 ≤ h ∧ h % 2 = 0 ∧ SecondWins 6 h) ∨ (7 ≤ h ∧ h % 2 = 1 ∧ FirstWins 6 h) := by
  match h with
  | 0 => exact .inl ⟨.inl (by omega), draw_no_rows 6⟩
  | 1 => exact .inl ⟨.inl (by omega), board_6x1⟩
  | 2 => exact .inl ⟨.inl (by omega), board_6x2⟩
  | 3 => exact .inl ⟨.inl (by omega), board_6x3⟩
  | 5 => exact .inl ⟨.inr rfl, board_6x5⟩
  | 4 => exact .inr (.inl ⟨by omega, rfl, secondWins_six_columns (by omega) rfl⟩)
  | h + 6 =>
    rcases Nat.mod_two_eq_zero_or_one h with e | e
    · exact .inr (.inl ⟨by omega, by omega, secondWins_six_columns (by omega) (by omega)⟩)
    · exact .inr (.inr ⟨by omega, by omega, firstWins_six_columns (by omega) (by omega)⟩)

end Connect4
