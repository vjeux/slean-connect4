import Connect4.Tactic

namespace Connect4

theorem board_8x7 : FirstWins 8 7 := by
  connect4 "../strategies/8x7-first-wins.txt"

end Connect4
