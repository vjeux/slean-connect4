import Boards.Small
import Connect4.OneRow

/-!
# Six and seven columns, an odd number of rows

The second player can't win on these boards, **whatever the height**. As in `Boards/Narrow.lean`, one strategy covers 5, 7, 9 rows and
so on: it says what to do in the lowest five rows, and above them the answer goes on top.
-/

namespace Connect4

theorem no_second_win_6_odd (j : Nat) : ¬SecondWins 6 (5 + 2 * j) := by connect4 "../strategies/6x5up-first-draws.txt"
theorem no_second_win_7_odd (j : Nat) : ¬SecondWins 7 (5 + 2 * j) := by connect4 "../strategies/7x5up-first-draws.txt"

/-- **Six or seven columns and an odd number of rows: the second player can't win.** -/
theorem not_secondWins_odd {w h : Nat} (hw : w = 6 ∨ w = 7) (ho : h % 2 = 1) : ¬SecondWins w h := by
  match h, ho with
  | 1, _ => exact (draw_iff.1 (draw_one_row w)).2
  | 3, _ => rcases hw with rfl | rfl
            · exact (draw_iff.1 board_6x3).2
            · exact (draw_iff.1 board_7x3).2
  | h + 5, ho =>
    rw [show h + 5 = 5 + 2 * (h / 2) by omega]
    rcases hw with rfl | rfl
    · exact no_second_win_6_odd _
    · exact no_second_win_7_odd _

end Connect4
