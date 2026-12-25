import Connect4.Tactic

namespace Connect4

/-- Two rows and a window of 12 columns. The first disc of the game is in the last one of them. -/
theorem fight_12 : Fight 12 (some 11) 4 := by connect4 "../strategies/window-12.txt"

end Connect4
