import Connect4.Tactic

namespace Connect4

theorem board_7x7 : Draw 7 7 := by
  connect4 "../strategies/7x7-first-draws.txt" "../strategies/7x7-second-draws.txt"

end Connect4
