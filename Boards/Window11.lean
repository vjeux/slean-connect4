import Connect4.Tactic

namespace Connect4

/-- Two rows and a window of 11 columns. The first disc of the game is somewhere else, and the second player
starts in column 5. -/
theorem fight_11 : Fight 11 none 5 := by connect4 "../strategies/window-11.txt"

end Connect4
