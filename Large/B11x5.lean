import Connect4.Tactic

namespace Connect4

theorem board_11x5 : FirstWins 11 5 := by
  connect4 "../strategies/11x5-first-wins.txt"

end Connect4
