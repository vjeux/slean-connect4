import Connect4.Tactic

namespace Connect4

theorem board_7x12 : FirstWins 7 12 := by
  connect4 "../strategies/7x12-first-wins.txt"

end Connect4
