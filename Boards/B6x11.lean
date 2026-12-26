import Connect4.Tactic

namespace Connect4

theorem board_6x11 : FirstWins 6 11 := by
  connect4 "../strategies/6x11-first-wins.txt"

end Connect4
