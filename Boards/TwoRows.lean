import Boards.B11x2
import Boards.B12x2
import Boards.B13x2
import Boards.Narrow
import Boards.Window11
import Boards.Window12
import Boards.Window13
import Connect4.Low

/-!
# Two rows, and any number of columns

The first player can't win with two rows (`not_firstWins_two_rows`). It takes the second player a lot of room
to win, but then they do: **on every board with two rows and at least 22 columns** (`second_wins_two_rows`).
Three fights for a few neighbouring columns decide all these boards, and `Connect4/Wide.lean` proves why that's
enough. Up to 13 columns it's a draw (`draw_two_rows`).
-/

namespace Connect4

/-- **On every board with two rows and at least 22 columns, the second player wins.** -/
theorem second_wins_two_rows {w : Nat} (hw : 22 ≤ w) : SecondWins w 2 :=
  second_wins_of_fights hw (by omega) (by omega) (by omega) fight_11 fight_12 fight_13

theorem board_11x2 : Draw 11 2 := draw_iff.2 ⟨not_firstWins_two_rows 11, no_second_win_11x2⟩
theorem board_12x2 : Draw 12 2 := draw_iff.2 ⟨not_firstWins_two_rows 12, no_second_win_12x2⟩
theorem board_13x2 : Draw 13 2 := draw_iff.2 ⟨not_firstWins_two_rows 13, no_second_win_13x2⟩

/-- **Two rows are a draw with up to 13 columns.** -/
theorem draw_two_rows : ∀ {w : Nat}, w ≤ 13 → Draw w 2
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => draw_up_to_five_columns (by omega)
  | 6, _ => board_6x2
  | 7, _ => board_7x2
  | 8, _ => board_8x2
  | 9, _ => board_9x2
  | 10, _ => board_10x2
  | 11, _ => board_11x2
  | 12, _ => board_12x2
  | 13, _ => board_13x2

end Connect4
