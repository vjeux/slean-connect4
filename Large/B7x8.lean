import Connect4.Tactic

namespace Connect4

theorem board_7x8 : FirstWins 7 8 := by
  connect4 "../strategies/7x8-first-wins.txt"

end Connect4
