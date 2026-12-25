import Connect4.Tactic

namespace Connect4

theorem board_6x9 : FirstWins 6 9 := by
  connect4 "../strategies/6x9-first-wins.txt"

end Connect4
