import Connect4.Tactic

namespace Connect4

/-- Two rows and a window of 13 columns. The first disc of the game is in the last one of them. -/
theorem fight_13 : Fight 13 (some 12) 10 := by connect4 "../strategies/window-13.txt"

end Connect4
