import Connect4.Tactic

namespace Connect4

theorem board_9x5 : FirstWins 9 5 := by
  connect4 "../strategies/9x5-first-wins.txt"

end Connect4
