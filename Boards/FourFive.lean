import Connect4.Tactic

/-!
# Boards with four and five columns, one by one

Nobody can force a win on them: [Boards/Narrow.lean](Narrow.lean) has that for all heights at once. These are the smallest strategies
that we've found for the boards with up to 13 rows, one for each player.
-/

namespace Connect4

theorem board_4x4 : Draw 4 4 := by connect4 "../strategies/4x4-first-draws.txt" "../strategies/4x4-second-draws.txt"
theorem board_4x5 : Draw 4 5 := by connect4 "../strategies/4x5-first-draws.txt" "../strategies/4x5-second-draws.txt"
theorem board_4x6 : Draw 4 6 := by connect4 "../strategies/4x6-first-draws.txt" "../strategies/4x6-second-draws.txt"
theorem board_4x7 : Draw 4 7 := by connect4 "../strategies/4x7-first-draws.txt" "../strategies/4x7-second-draws.txt"
theorem board_4x8 : Draw 4 8 := by connect4 "../strategies/4x8-first-draws.txt" "../strategies/4x8-second-draws.txt"
theorem board_4x9 : Draw 4 9 := by connect4 "../strategies/4x9-first-draws.txt" "../strategies/4x9-second-draws.txt"
theorem board_4x10 : Draw 4 10 := by connect4 "../strategies/4x10-first-draws.txt" "../strategies/4x10-second-draws.txt"
theorem board_4x11 : Draw 4 11 := by connect4 "../strategies/4x11-first-draws.txt" "../strategies/4x11-second-draws.txt"
theorem board_4x12 : Draw 4 12 := by connect4 "../strategies/4x12-first-draws.txt" "../strategies/4x12-second-draws.txt"
theorem board_4x13 : Draw 4 13 := by connect4 "../strategies/4x13-first-draws.txt" "../strategies/4x13-second-draws.txt"

theorem board_5x4 : Draw 5 4 := by connect4 "../strategies/5x4-first-draws.txt" "../strategies/5x4-second-draws.txt"
theorem board_5x5 : Draw 5 5 := by connect4 "../strategies/5x5-first-draws.txt" "../strategies/5x5-second-draws.txt"
theorem board_5x6 : Draw 5 6 := by connect4 "../strategies/5x6-first-draws.txt" "../strategies/5x6-second-draws.txt"
theorem board_5x7 : Draw 5 7 := by connect4 "../strategies/5x7-first-draws.txt" "../strategies/5x7-second-draws.txt"
theorem board_5x8 : Draw 5 8 := by connect4 "../strategies/5x8-first-draws.txt" "../strategies/5x8-second-draws.txt"
theorem board_5x9 : Draw 5 9 := by connect4 "../strategies/5x9-first-draws.txt" "../strategies/5x9-second-draws.txt"
theorem board_5x10 : Draw 5 10 := by connect4 "../strategies/5x10-first-draws.txt" "../strategies/5x10-second-draws.txt"
theorem board_5x11 : Draw 5 11 := by connect4 "../strategies/5x11-first-draws.txt" "../strategies/5x11-second-draws.txt"
theorem board_5x12 : Draw 5 12 := by connect4 "../strategies/5x12-first-draws.txt" "../strategies/5x12-second-draws.txt"
theorem board_5x13 : Draw 5 13 := by connect4 "../strategies/5x13-first-draws.txt" "../strategies/5x13-second-draws.txt"

end Connect4
