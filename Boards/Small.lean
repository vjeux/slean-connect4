import Connect4.Tactic

/-!
# Small boards

These take a moment, so there's no strategy file for them: `by connect4` looks for the strategies when
Lean gets here, and the kernel checks what it finds. The boards with four and five columns are the ones that
`Boards/Narrow.lean` needs for its theorem about all heights.
-/

namespace Connect4

theorem board_4x1 : Draw 4 1 := by connect4
theorem board_4x2 : Draw 4 2 := by connect4

theorem board_5x1 : Draw 5 1 := by connect4
theorem board_5x2 : Draw 5 2 := by connect4
theorem board_5x3 : Draw 5 3 := by connect4
theorem board_5x4 : Draw 5 4 := by connect4
theorem board_5x5 : Draw 5 5 := by connect4
theorem board_5x6 : Draw 5 6 := by connect4
theorem board_5x7 : Draw 5 7 := by connect4

theorem board_6x1 : Draw 6 1 := by connect4
theorem board_6x2 : Draw 6 2 := by connect4
theorem board_6x3 : Draw 6 3 := by connect4
theorem board_6x4 : SecondWins 6 4 := by connect4

theorem board_7x1 : Draw 7 1 := by connect4
theorem board_7x2 : Draw 7 2 := by connect4
theorem board_7x3 : Draw 7 3 := by connect4

theorem board_8x1 : Draw 8 1 := by connect4
theorem board_8x2 : Draw 8 2 := by connect4
theorem board_8x3 : Draw 8 3 := by connect4

theorem board_9x1 : Draw 9 1 := by connect4
theorem board_9x2 : Draw 9 2 := by connect4

theorem board_10x1 : Draw 10 1 := by connect4
theorem board_10x2 : Draw 10 2 := by connect4

end Connect4
