import Connect4.Tactic

namespace Connect4

/-! Fights on a board with two rows: see `Connect4/Wide.lean`. The first player starts outside of the window
(`none`) or in one of its columns, and the second player answers and wins. -/

theorem fight_11 : Fight 11 none 5 := by connect4 "../strategies/window-11.txt"
theorem fight_12 : Fight 12 (some 11) 4 := by connect4 "../strategies/window-12.txt"
theorem fight_13 : Fight 13 (some 12) 10 := by connect4 "../strategies/window-13.txt"
theorem fight_15_9 : Fight 15 (some 9) 4 := by connect4 "../strategies/window-15-9.txt"
theorem fight_15_10 : Fight 15 (some 10) 5 := by connect4 "../strategies/window-15-10.txt"

end Connect4
