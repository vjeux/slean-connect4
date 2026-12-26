import Connect4.Tactic

namespace Connect4

theorem board_8x9 : FirstWins 8 9 := by
  connect4 "../strategies/8x9-first-wins.txt"

end Connect4
