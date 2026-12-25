import Connect4.Tactic

namespace Connect4

theorem board_8x5 : FirstWins 8 5 := by
  connect4 "../strategies/8x5-first-wins.txt"

end Connect4
