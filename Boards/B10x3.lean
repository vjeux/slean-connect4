import Connect4.Tactic

namespace Connect4

theorem board_10x3 : Draw 10 3 := by
  connect4 "../strategies/10x3-first-draws.txt" "../strategies/10x3-second-draws.txt"

end Connect4
