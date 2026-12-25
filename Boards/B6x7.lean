import Connect4.Tactic

namespace Connect4

theorem board_6x7 : FirstWins 6 7 := by
  connect4 "../strategies/6x7-first-wins.txt"

end Connect4
