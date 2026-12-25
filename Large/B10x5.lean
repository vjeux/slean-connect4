import Connect4.Tactic

namespace Connect4

theorem board_10x5 : FirstWins 10 5 := by
  connect4 "../strategies/10x5-first-wins.txt"

end Connect4
