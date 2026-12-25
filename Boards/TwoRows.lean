import Boards.B11x2
import Boards.B12x2
import Boards.B13x2
import Boards.B14x2
import Boards.B15x2
import Boards.B16x2
import Boards.B17x2
import Boards.Narrow
import Boards.Windows
import Connect4.Low

/-!
# Two rows: who wins, for every number of columns

Up to 16 columns it's a draw, and from 17 columns on the second player wins (`two_rows`). Five fights for a few
neighbouring columns decide all boards with 18 columns or more, and `Connect4/Wide.lean` proves why that's enough.
-/

namespace Connect4

/-- **With two rows and at least 17 columns the second player wins.** -/
theorem second_wins_two_rows {w : Nat} (hw : 17 ≤ w) : SecondWins w 2 := by
  rcases Nat.lt_or_eq_of_le hw with hw | rfl
  · refine second_wins_of_answers (by omega) fun a ha hhalf => ?_
    have h : a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ 13 ≤ a := by omega
    rcases h with rfl | rfl | rfl | rfl | h
    · exact ⟨4, by omega, fight_holds fight_15_9 (by omega) ha (by omega) (.inr ⟨rfl, by omega⟩)⟩
    · exact ⟨5, by omega, fight_holds fight_15_10 (by omega) ha (by omega) (.inr ⟨rfl, by omega⟩)⟩
    · exact ⟨4, by omega, fight_holds fight_12 (by omega) ha (by omega) (.inr ⟨rfl, by omega⟩)⟩
    · exact ⟨10, by omega, fight_holds fight_13 (by omega) ha (by omega) (.inr ⟨rfl, by omega⟩)⟩
    · exact ⟨5, by omega, fight_holds fight_11 (by omega) ha (by omega) (.inl ⟨rfl, h⟩)⟩
  · exact board_17x2

/-- **With two rows and up to 16 columns it's a draw.** -/
theorem draw_two_rows {w : Nat} (hw : w ≤ 16) : Draw w 2 := by
  by_cases h5 : w ≤ 5
  · exact draw_up_to_five_columns h5
  · have small : ∀ w, ¬SecondWins w 2 → Draw w 2 := fun w h => draw_iff.2 ⟨not_firstWins_two_rows w, h⟩
    obtain ⟨i, rfl⟩ : ∃ i, w = 6 + i := ⟨w - 6, by omega⟩
    match i, (show i ≤ 10 by omega) with
    | 0, _ => exact board_6x2
    | 1, _ => exact board_7x2
    | 2, _ => exact board_8x2
    | 3, _ => exact board_9x2
    | 4, _ => exact board_10x2
    | 5, _ => exact small _ no_second_win_11x2
    | 6, _ => exact small _ no_second_win_12x2
    | 7, _ => exact small _ no_second_win_13x2
    | 8, _ => exact small _ no_second_win_14x2
    | 9, _ => exact small _ no_second_win_15x2
    | 10, _ => exact small _ no_second_win_16x2

/-- **Two rows, all widths:** a draw up to 16 columns, and a win for the second player from 17 columns on. -/
theorem two_rows (w : Nat) : (w ≤ 16 ∧ Draw w 2) ∨ (17 ≤ w ∧ SecondWins w 2) := by
  rcases Nat.lt_or_ge 16 w with h | h
  · exact .inr ⟨h, second_wins_two_rows h⟩
  · exact .inl ⟨h, draw_two_rows h⟩

end Connect4
